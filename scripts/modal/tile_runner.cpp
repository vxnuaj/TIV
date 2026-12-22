// Minimal CUDA driver-API launcher for Tile IR kernels (cubin or tilebc).
// Follows the host example in NVIDIA/cuda-tile README (v13.5.0): grid dims set the tile grid,
// block dims must be (1,1,1), shared memory must be 0.
//
// Usage: tile_runner MODULE KERNEL OUT_WORDS ARG...
//   ARG is "out" (device buffer of OUT_WORDS int32, zero-initialized), "i32:V" or "i64:V".
// Prints the output buffer as space-separated int32 values.
#include <cuda.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

#define CK(call)                                                               \
  do {                                                                         \
    CUresult e = (call);                                                       \
    if (e != CUDA_SUCCESS) {                                                   \
      const char *s;                                                           \
      cuGetErrorString(e, &s);                                                 \
      fprintf(stderr, "CUDA error %s at line %d: %s\n", #call, __LINE__, s);   \
      return 2;                                                                \
    }                                                                          \
  } while (0)

int main(int argc, char **argv) {
  if (argc < 4) {
    fprintf(stderr, "usage: %s MODULE KERNEL OUT_WORDS ARG...\n", argv[0]);
    return 1;
  }
  const char *modPath = argv[1], *kernel = argv[2];
  size_t outWords = strtoull(argv[3], nullptr, 10);
  CUdevice dev;
  CUcontext ctx;
  CUmodule mod;
  CUfunction fn;
  CK(cuInit(0));
  CK(cuDeviceGet(&dev, 0));
  CK(cuCtxCreate(&ctx, NULL, 0, dev));
  CK(cuModuleLoad(&mod, modPath));
  CK(cuModuleGetFunction(&fn, mod, kernel));

  CUdeviceptr out = 0;
  CK(cuMemAlloc(&out, outWords * 4));
  CK(cuMemsetD32(out, 0, outWords));

  std::vector<int32_t> i32s;
  std::vector<int64_t> i64s;
  i32s.reserve(argc);
  i64s.reserve(argc);
  std::vector<void *> params;
  for (int i = 4; i < argc; ++i) {
    if (!strcmp(argv[i], "out")) {
      params.push_back(&out);
    } else if (!strncmp(argv[i], "i32:", 4)) {
      i32s.push_back((int32_t)strtoll(argv[i] + 4, nullptr, 10));
      params.push_back(&i32s.back());
    } else if (!strncmp(argv[i], "i64:", 4)) {
      i64s.push_back((int64_t)strtoll(argv[i] + 4, nullptr, 10));
      params.push_back(&i64s.back());
    } else {
      fprintf(stderr, "bad arg %s\n", argv[i]);
      return 1;
    }
  }
  CK(cuLaunchKernel(fn, 1, 1, 1, 1, 1, 1, 0, NULL, params.data(), NULL));
  CK(cuCtxSynchronize());
  std::vector<int32_t> host(outWords);
  CK(cuMemcpyDtoH(host.data(), out, outWords * 4));
  for (size_t i = 0; i < outWords; ++i) printf("%s%d", i ? " " : "", host[i]);
  printf("\n");
  CK(cuMemFree(out));
  CK(cuModuleUnload(mod));
  CK(cuCtxDestroy(ctx));
  return 0;
}
