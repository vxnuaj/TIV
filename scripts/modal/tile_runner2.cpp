// CUDA driver-API launcher for fuzzed Tile IR kernels.
// Usage: tile_runner2 MODULE KERNEL SPECFILE
// SPECFILE lines, in kernel-parameter order:
//   grid N                      (first line; tile grid N x 1 x 1)
//   buf i32 COUNT v0 v1 ...     (device buffer, initialized, printed after the run)
//   int i32 V | int i64 V       (scalar argument)
// Output: one line per buffer with its final int32 contents. Block dims are (1,1,1) and shared
// memory 0, as required for Tile IR kernels (NVIDIA/cuda-tile README host example).
#include <cuda.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <cstring>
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

int main(int argc, char **argv) {
  if (argc != 4) {
    fprintf(stderr, "usage: %s MODULE KERNEL SPECFILE\n", argv[0]);
    return 1;
  }
  std::ifstream spec(argv[3]);
  std::string line;
  unsigned grid = 1;
  std::vector<std::vector<int32_t>> host;
  std::vector<int> kinds;  // 0 buf, 1 i32, 2 i64
  std::vector<int64_t> scal;
  while (std::getline(spec, line)) {
    std::istringstream ss(line);
    std::string k, ty;
    ss >> k;
    if (k == "grid") {
      ss >> grid;
    } else if (k == "buf") {
      size_t n;
      ss >> ty >> n;
      std::vector<int32_t> v(n);
      for (size_t i = 0; i < n; ++i) { long long x; ss >> x; v[i] = (int32_t)x; }
      host.push_back(v);
      kinds.push_back(0);
      scal.push_back((int64_t)host.size() - 1);
    } else if (k == "int") {
      long long x;
      ss >> ty >> x;
      kinds.push_back(ty == "i64" ? 2 : 1);
      scal.push_back(x);
    }
  }
  CUdevice dev; CUcontext ctx; CUmodule mod; CUfunction fn;
  CK(cuInit(0));
  CK(cuDeviceGet(&dev, 0));
  CK(cuCtxCreate(&ctx, NULL, 0, dev));
  CK(cuModuleLoad(&mod, argv[1]));
  CK(cuModuleGetFunction(&fn, mod, argv[2]));
  std::vector<CUdeviceptr> dptr(host.size());
  for (size_t i = 0; i < host.size(); ++i) {
    CK(cuMemAlloc(&dptr[i], std::max<size_t>(host[i].size(), 1) * 4));
    CK(cuMemcpyHtoD(dptr[i], host[i].data(), host[i].size() * 4));
  }
  std::vector<int32_t> s32(kinds.size());
  std::vector<int64_t> s64(kinds.size());
  std::vector<void *> params;
  for (size_t i = 0; i < kinds.size(); ++i) {
    if (kinds[i] == 0) params.push_back(&dptr[scal[i]]);
    else if (kinds[i] == 1) { s32[i] = (int32_t)scal[i]; params.push_back(&s32[i]); }
    else { s64[i] = scal[i]; params.push_back(&s64[i]); }
  }
  CK(cuLaunchKernel(fn, grid, 1, 1, 1, 1, 1, 0, NULL, params.data(), NULL));
  CK(cuCtxSynchronize());
  for (size_t i = 0; i < host.size(); ++i) {
    CK(cuMemcpyDtoH(host[i].data(), dptr[i], host[i].size() * 4));
    for (size_t j = 0; j < host[i].size(); ++j) printf("%s%d", j ? " " : "", host[i][j]);
    printf("\n");
  }
  CK(cuModuleUnload(mod));
  CK(cuCtxDestroy(ctx));
  return 0;
}
