// Multicast launcher for the multimem tests (scripts/multimem_gpu.py, MD-30).
// Usage: mc_runner MODULE KERNEL SPECFILE
// SPECFILE lines, in kernel-parameter order (after the first):
//   grid N                          (first line; tile grid N x 1 x 1, launched on device 0)
//   buf BYTES COUNT v0 v1 ...       (device-0 buffer of COUNT elements of BYTES bytes each)
//   mc BYTES COUNT R v...           (multicast buffer over devices 0..R-1: R replicas of COUNT
//                                    elements each, R*COUNT initial values, replica 0 first; the
//                                    kernel parameter is the multicast address)
// Output: "buf v..." for every buffer and "replica r v..." for every replica, after the run,
// as unsigned bit patterns.
#include <cuda.h>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

#define CK(call)                                                             \
  do {                                                                       \
    CUresult e = (call);                                                     \
    if (e != CUDA_SUCCESS) {                                                 \
      const char *s;                                                         \
      cuGetErrorString(e, &s);                                               \
      fprintf(stderr, "CUDA error %s line %d: %s\n", #call, __LINE__, s);    \
      return 2;                                                              \
    }                                                                        \
  } while (0)

struct Arg {
  bool mc;
  size_t bytes, count;
  unsigned reps;
  std::vector<uint64_t> init;            // count values (buf) or reps*count values (mc)
  CUdeviceptr ptr = 0;                   // kernel parameter
  std::vector<CUdeviceptr> uni;          // unicast mapping of each replica (mc)
};

static void pack(std::vector<uint8_t> &out, const std::vector<uint64_t> &v, size_t from, size_t n, size_t bytes) {
  out.assign(n * bytes, 0);
  for (size_t i = 0; i < n; ++i)
    for (size_t b = 0; b < bytes; ++b) out[i * bytes + b] = (v[from + i] >> (8 * b)) & 0xFF;
}

static void dump(const char *tag, const std::vector<uint8_t> &d, size_t n, size_t bytes) {
  printf("%s", tag);
  for (size_t i = 0; i < n; ++i) {
    uint64_t x = 0;
    for (size_t b = 0; b < bytes; ++b) x |= (uint64_t)d[i * bytes + b] << (8 * b);
    printf(" %llu", (unsigned long long)x);
  }
  printf("\n");
}

int main(int argc, char **argv) {
  if (argc != 4) { fprintf(stderr, "usage: %s MODULE KERNEL SPECFILE\n", argv[0]); return 1; }
  std::ifstream spec(argv[3]);
  std::string line;
  unsigned grid = 1;
  std::vector<Arg> args;
  while (std::getline(spec, line)) {
    std::istringstream ss(line);
    std::string k;
    ss >> k;
    if (k == "grid") ss >> grid;
    else if (k == "buf" || k == "mc") {
      Arg a; a.mc = (k == "mc"); a.reps = 1;
      ss >> a.bytes >> a.count;
      if (a.mc) ss >> a.reps;
      uint64_t x;
      while (ss >> x) a.init.push_back(x);
      a.init.resize(a.count * a.reps, 0);
      args.push_back(a);
    }
  }
  CK(cuInit(0));
  int ndev = 0;
  CK(cuDeviceGetCount(&ndev));
  std::vector<CUcontext> ctx(ndev);
  for (int i = 0; i < ndev; ++i) {
    CUdevice d;
    CK(cuDeviceGet(&d, i));
    CK(cuDevicePrimaryCtxRetain(&ctx[i], d));
  }
  CK(cuCtxSetCurrent(ctx[0]));
  std::vector<uint8_t> host;
  for (auto &a : args) {
    size_t n = a.count * a.bytes;
    if (!a.mc) {
      CK(cuMemAlloc(&a.ptr, n ? n : 1));
      pack(host, a.init, 0, a.count, a.bytes);
      if (n) CK(cuMemcpyHtoD(a.ptr, host.data(), n));
      continue;
    }
    if ((int)a.reps > ndev) { fprintf(stderr, "need %u devices, have %d\n", a.reps, ndev); return 1; }
    CUmulticastObjectProp p = {};
    p.numDevices = a.reps;
    p.handleTypes = CU_MEM_HANDLE_TYPE_NONE;
    size_t g = 0;
    CK(cuMulticastGetGranularity(&g, &p, CU_MULTICAST_GRANULARITY_RECOMMENDED));
    size_t sz = (n + g - 1) / g * g;
    if (!sz) sz = g;
    p.size = sz;
    CUmemGenericAllocationHandle mh;
    CK(cuMulticastCreate(&mh, &p));
    for (unsigned r = 0; r < a.reps; ++r) CK(cuMulticastAddDevice(mh, r));
    for (unsigned r = 0; r < a.reps; ++r) {
      CK(cuCtxSetCurrent(ctx[r]));
      CUmemAllocationProp ap = {};
      ap.type = CU_MEM_ALLOCATION_TYPE_PINNED;
      ap.location.type = CU_MEM_LOCATION_TYPE_DEVICE;
      ap.location.id = r;
      CUmemGenericAllocationHandle ph;
      CK(cuMemCreate(&ph, sz, &ap, 0));
      CK(cuMulticastBindMem(mh, 0, ph, 0, sz, 0));
      CUdeviceptr u;
      CK(cuMemAddressReserve(&u, sz, g, 0, 0));
      CK(cuMemMap(u, sz, 0, ph, 0));
      CUmemAccessDesc ad = {};
      ad.location = ap.location;
      ad.flags = CU_MEM_ACCESS_FLAGS_PROT_READWRITE;
      CK(cuMemSetAccess(u, sz, &ad, 1));
      pack(host, a.init, r * a.count, a.count, a.bytes);
      if (n) CK(cuMemcpyHtoD(u, host.data(), n));
      CK(cuCtxSynchronize());
      a.uni.push_back(u);
    }
    CK(cuCtxSetCurrent(ctx[0]));
    CK(cuMemAddressReserve(&a.ptr, sz, g, 0, 0));
    CK(cuMemMap(a.ptr, sz, 0, mh, 0));
    CUmemAccessDesc ad = {};
    ad.location.type = CU_MEM_LOCATION_TYPE_DEVICE;
    ad.location.id = 0;
    ad.flags = CU_MEM_ACCESS_FLAGS_PROT_READWRITE;
    CK(cuMemSetAccess(a.ptr, sz, &ad, 1));
  }
  CK(cuCtxSetCurrent(ctx[0]));
  CUmodule mod;
  CK(cuModuleLoad(&mod, argv[1]));
  CUfunction f;
  CK(cuModuleGetFunction(&f, mod, argv[2]));
  std::vector<void *> params;
  for (auto &a : args) params.push_back(&a.ptr);
  CK(cuLaunchKernel(f, grid, 1, 1, 1, 1, 1, 0, 0, params.data(), nullptr));
  CK(cuCtxSynchronize());
  for (auto &a : args) {
    size_t n = a.count * a.bytes;
    host.assign(n, 0);
    if (!a.mc) {
      if (n) CK(cuMemcpyDtoH(host.data(), a.ptr, n));
      dump("buf", host, a.count, a.bytes);
      continue;
    }
    for (unsigned r = 0; r < a.reps; ++r) {
      CK(cuCtxSetCurrent(ctx[r]));
      if (n) CK(cuMemcpyDtoH(host.data(), a.uni[r], n));
      char tag[32];
      snprintf(tag, sizeof tag, "replica %u", r);
      dump(tag, host, a.count, a.bytes);
    }
  }
  return 0;
}
