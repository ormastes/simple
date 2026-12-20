#pragma once
#include "cutlass/gemm/device/gemm.h"

namespace gb10_relu1024 {
CUTLASS_HOST_DEVICE float ordered_relu(float value) {
#if defined(__CUDA_ARCH__)
    const unsigned bits = __float_as_uint(value);
    unsigned result;
    asm("{ .reg .pred negative; setp.lt.f32 negative, %2, 0f00000000; "
        "selp.b32 %0, 0, %1, negative; }"
        : "=r"(result) : "r"(bits), "f"(value));
    return __uint_as_float(result);
#else
    return value < 0.0f ? 0.0f : value;
#endif
}

// Fixed standalone GEMM D=ReLU(AB): no source, scale or split K.
struct OrderedRelu : cutlass::epilogue::thread::LinearCombination<float, 4, float, float,
                     cutlass::epilogue::thread::ScaleType::Nothing> {
    using Base = cutlass::epilogue::thread::LinearCombination<float, 4, float, float,
                 cutlass::epilogue::thread::ScaleType::Nothing>;
    using Base::Base;

    CUTLASS_HOST_DEVICE FragmentOutput operator()(FragmentAccumulator const &input) const {
        FragmentOutput result;
        CUTLASS_PRAGMA_UNROLL
        for (int i = 0; i < kCount; ++i) result[i] = ordered_relu(input[i]);
        return result;
    }

    CUTLASS_HOST_DEVICE FragmentOutput operator()(FragmentAccumulator const &input, FragmentSource const &) const {
        return (*this)(input);
    }
};

using Half = cutlass::half_t;
using Row = cutlass::layout::RowMajor;
using Swizzle = cutlass::gemm::threadblock::GemmIdentityThreadblockSwizzle<>;
using Operator = cutlass::gemm::device::Gemm<
    Half, Row, Half, Row, float, Row, float,
    cutlass::arch::OpClassTensorOp, cutlass::arch::Sm80,
    cutlass::gemm::GemmShape<64, 128, 32>,
    cutlass::gemm::GemmShape<32, 64, 32>, cutlass::gemm::GemmShape<16, 8, 16>,
    OrderedRelu, Swizzle, 2, 8, 8, false>;
using Kernel = Operator::GemmKernel;
using Params = Kernel::Params;
inline constexpr unsigned extent = 1024;
inline constexpr unsigned lanes = 128;
inline constexpr unsigned shared = sizeof(Kernel::SharedStorage);
static_assert(sizeof(Params) == 368 && shared == 24576 && Kernel::kThreadCount == lanes);
} // namespace gb10_relu1024
