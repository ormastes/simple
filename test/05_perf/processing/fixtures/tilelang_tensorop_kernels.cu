#define gemm_tile_kernel tilelang_tensorop_0_plain
#include "tilelang_tensorop_0_plain.cu"
#undef gemm_tile_kernel
#define gemm_tile_kernel tilelang_tensorop_0_relu
#include "tilelang_tensorop_0_relu.cu"
#undef gemm_tile_kernel
#define gemm_tile_kernel tilelang_tensorop_128_plain
#include "tilelang_tensorop_128_plain.cu"
#undef gemm_tile_kernel
#define gemm_tile_kernel tilelang_tensorop_128_relu
#include "tilelang_tensorop_128_relu.cu"
#undef gemm_tile_kernel
#define gemm_tile_kernel tilelang_tensorop_256_plain
#include "tilelang_tensorop_256_plain.cu"
#undef gemm_tile_kernel
#define gemm_tile_kernel tilelang_tensorop_256_relu
#include "tilelang_tensorop_256_relu.cu"
#undef gemm_tile_kernel
#define gemm_tile_kernel tilelang_tensorop_512_plain
#include "tilelang_tensorop_512_plain.cu"
#undef gemm_tile_kernel
#define gemm_tile_kernel tilelang_tensorop_512_relu
#include "tilelang_tensorop_512_relu.cu"
#undef gemm_tile_kernel
#define gemm_tile_kernel tilelang_tensorop_1024_plain
#include "tilelang_tensorop_1024_plain.cu"
#undef gemm_tile_kernel
#define gemm_tile_kernel tilelang_tensorop_1024_relu
#include "tilelang_tensorop_1024_relu.cu"
#undef gemm_tile_kernel
