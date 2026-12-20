#pragma once

#include <cuda.h>
#include <cstdint>

inline constexpr unsigned simple_cutlass_1024_alignment = 16;

CUresult simple_cutlass_1024_load(CUmodule &image, CUfunction &kernel) noexcept;
CUresult simple_cutlass_1024_issue(CUfunction kernel, CUstream stream,
    uint64_t a, uint64_t b, uint64_t out) noexcept;
