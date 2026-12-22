// CUDA driver-API stress launcher for the full-model litmus suite (experiments/memory_model/litmus_full).
// Usage: tile_runner4 MODULE KERNEL SPECFILE
// As tile_runner3, plus two spec lines:
//   repeat K    launch K times, restoring every buffer's initial contents before each launch
//   outw W      split the LAST buffer into consecutive W-element tuples after each launch
// Output: "hist v0 ... vW-1 COUNT" for every tuple seen, then "params ...".
// SPECFILE lines, in kernel-parameter order (after the first):
//   grid N                          (first line; tile grid N x 1 x 1)
//   buf BYTES COUNT v0 v1 ...       (device buffer of COUNT elements of BYTES bytes each, given as
//                                    unsigned bit patterns; printed after the run)
//   int V                           (scalar argument; marshalled to the parameter size the driver
//                                    reports for that position, cuFuncGetParamInfo)
// Output: one line per buffer with its final contents as unsigned bit patterns, then a line
// "params s0 s1 ..." with the parameter sizes used. Block dims are (1,1,1), shared memory 0.
#include <cuda.h>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>
#include <algorithm>
#include <map>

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

struct Buf { size_t bytes; std::vector<uint8_t> data; size_t count; };

int main(int argc, char **argv) {
  if (argc != 4) { fprintf(stderr, "usage: %s MODULE KERNEL SPECFILE\n", argv[0]); return 1; }
  std::ifstream spec(argv[3]);
  std::string line;
  unsigned grid = 1, repeat = 1, outw = 1;
  std::vector<Buf> bufs;
  std::vector<int> kind;          // 0 buffer, 1 scalar
  std::vector<uint64_t> val;      // buffer index or scalar bits
  while (std::getline(spec, line)) {
    std::istringstream ss(line);
    std::string k;
    ss >> k;
    if (k == "grid") {
      ss >> grid;
    } else if (k == "repeat") {
      ss >> repeat;
    } else if (k == "outw") {
      ss >> outw;
    } else if (k == "buf") {
      Buf b; ss >> b.bytes >> b.count;
      b.data.assign(std::max<size_t>(b.count, 1) * b.bytes, 0);
      for (size_t i = 0; i < b.count; ++i) {
        unsigned long long x; ss >> x;
        memcpy(&b.data[i * b.bytes], &x, b.bytes);  // little endian
      }
      bufs.push_back(b);
      kind.push_back(0); val.push_back(bufs.size() - 1);
    } else if (k == "int") {
      long long x; ss >> x;
      kind.push_back(1); val.push_back((uint64_t)x);
    }
  }
  CUdevice dev; CUcontext ctx; CUmodule mod; CUfunction fn;
  CK(cuInit(0));
  CK(cuDeviceGet(&dev, 0));
  CK(cuCtxCreate(&ctx, NULL, 0, dev));
  CK(cuModuleLoad(&mod, argv[1]));
  CK(cuModuleGetFunction(&fn, mod, argv[2]));
  std::vector<CUdeviceptr> dptr(bufs.size());
  for (size_t i = 0; i < bufs.size(); ++i) {
    CK(cuMemAlloc(&dptr[i], bufs[i].data.size()));
    CK(cuMemcpyHtoD(dptr[i], bufs[i].data.data(), bufs[i].data.size()));
  }
  std::vector<std::vector<uint8_t>> store(kind.size());
  std::vector<void *> params;
  std::vector<size_t> sizes;
  for (size_t i = 0; i < kind.size(); ++i) {
    size_t off = 0, sz = 0;
    CK(cuFuncGetParamInfo(fn, i, &off, &sz));
    sizes.push_back(sz);
    store[i].assign(std::max<size_t>(sz, 8), 0);
    if (kind[i] == 0) memcpy(store[i].data(), &dptr[val[i]], sizeof(CUdeviceptr));
    else memcpy(store[i].data(), &val[i], std::min<size_t>(sz, 8));
    params.push_back(store[i].data());
  }
  std::map<std::vector<unsigned long long>, unsigned long long> hist;
  Buf &out = bufs.back();
  std::vector<uint8_t> got(out.data.size());
  for (unsigned r = 0; r < repeat; ++r) {
    if (r)
      for (size_t i = 0; i < bufs.size(); ++i)
        CK(cuMemcpyHtoD(dptr[i], bufs[i].data.data(), bufs[i].data.size()));
    CK(cuLaunchKernel(fn, grid, 1, 1, 1, 1, 1, 0, NULL, params.data(), NULL));
    CK(cuCtxSynchronize());
    CK(cuMemcpyDtoH(got.data(), dptr.back(), got.size()));
    for (size_t j = 0; j + outw <= out.count; j += outw) {
      std::vector<unsigned long long> t(outw, 0);
      for (size_t q = 0; q < outw; ++q) memcpy(&t[q], &got[(j + q) * out.bytes], out.bytes);
      hist[t]++;
    }
  }
  for (auto &kv : hist) {
    printf("hist");
    for (auto x : kv.first) printf(" %llu", x);
    printf(" %llu\n", kv.second);
  }
  printf("params");
  for (size_t s : sizes) printf(" %zu", s);
  printf("\n");
  CK(cuModuleUnload(mod));
  CK(cuCtxDestroy(ctx));
  return 0;
}
