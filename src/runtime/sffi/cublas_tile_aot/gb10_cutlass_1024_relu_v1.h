#pragma once

#include <cuda.h>
#include <cstdint>

CUresult simple_cutlass_1024_relu_load(CUmodule &image, CUfunction &kernel) noexcept;
CUresult issue_fused_1024(CUfunction function, CUstream stream,
    uint64_t a, uint64_t b, uint64_t output) noexcept;
