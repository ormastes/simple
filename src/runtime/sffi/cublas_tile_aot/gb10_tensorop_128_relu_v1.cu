#include <cuda_runtime.h>
#include <stdint.h>

namespace {
constexpr unsigned side = 128;
constexpr unsigned slab_depth = 32;
constexpr unsigned left_slab = 16 * slab_depth;
constexpr unsigned right_slab = slab_depth * 32;

__device__ __forceinline__ unsigned smem(const void* p) {
    return static_cast<unsigned>(__cvta_generic_to_shared(p));
}

__device__ __forceinline__ unsigned swizzled(unsigned row, unsigned chunk) {
    return row * 32 + (chunk ^ ((row >> 1) & 3)) * 8;
}

__device__ __forceinline__ void copy16(uint16_t* dst, const uint16_t* src) {
    asm volatile("cp.async.cg.shared.global [%0], [%1], 16;"
        :: "r"(smem(dst)), "l"(src) : "memory");
}

template <unsigned Slab>
__device__ __forceinline__ void issue(uint16_t* left, uint16_t* right, const uint16_t* a, const uint16_t* b) {
    constexpr unsigned slot = Slab % 3;
    constexpr unsigned k = Slab * slab_depth;
    const unsigned lane = threadIdx.x;
    const unsigned row = lane / 4;
    const unsigned chunk = lane % 4;
    if (lane < 64)
        copy16(left + slot * left_slab + swizzled(row, chunk), a + row * side + k + chunk * 8);
    copy16(right + slot * right_slab + swizzled(row, chunk), b + (row + k) * side + chunk * 8);
    asm volatile("cp.async.commit_group;" ::: "memory");
}

template <unsigned Slab, unsigned Remaining>
__device__ __forceinline__ void consume(const uint16_t* left, const uint16_t* right, float (&out)[4]) {
    constexpr unsigned slot = Slab % 3;
    const unsigned lane = threadIdx.x % 32;
    const unsigned warp = threadIdx.x / 32;
    asm volatile("cp.async.wait_group %0;" :: "n"(Remaining) : "memory");
    __syncthreads();
    #pragma unroll
    for (unsigned half = 0; half < 2; ++half) {
        unsigned a[4], b[2];
        const auto addr_a = smem(left + slot * left_slab + swizzled(lane % 16, half * 2 + lane / 16));
        const auto addr_b = smem(right + slot * right_slab + swizzled(half * 16 + lane % 16, warp));
        asm volatile("ldmatrix.sync.aligned.m8n8.x4.shared.b16 {%0,%1,%2,%3}, [%4];"
            : "=r"(a[0]), "=r"(a[1]), "=r"(a[2]), "=r"(a[3]) : "r"(addr_a));
        asm volatile("ldmatrix.sync.aligned.m8n8.x2.trans.shared.b16 {%0,%1}, [%2];"
            : "=r"(b[0]), "=r"(b[1]) : "r"(addr_b));
        asm volatile("mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32"
            " {%0,%1,%2,%3}, {%4,%5,%6,%7}, {%8,%9}, {%0,%1,%2,%3};"
            : "+f"(out[0]), "+f"(out[1]), "+f"(out[2]), "+f"(out[3])
            : "r"(a[0]), "r"(a[1]), "r"(a[2]), "r"(a[3]), "r"(b[0]), "r"(b[1]));
    }
}

__device__ __forceinline__ float ordered_relu(float input) {
    // Ordered comparison leaves both signs of zero and unordered NaNs
    // untouched. Select the literal positive zero only for x < 0.
    float result;
    asm volatile("{ .reg .pred negative; setp.lt.f32 negative, %1, 0f00000000; "
        "selp.f32 %0, 0f00000000, %1, negative; }" : "=f"(result) : "f"(input));
    return result;
}
}

extern "C" __global__ __launch_bounds__(128)
void simple_f16_128_ordered_relu_16x32(const uint16_t* __restrict__ a,
        const uint16_t* __restrict__ b, float* __restrict__ out) {
    __shared__ __align__(128) uint16_t left[3 * left_slab];
    __shared__ __align__(128) uint16_t right[3 * right_slab];
    const unsigned row_origin = blockIdx.x % 8 * 16;
    const unsigned col_origin = blockIdx.x / 8 * 32;
    a += row_origin * side;
    b += col_origin;
    float acc[4]{};
    issue<0>(left, right, a, b);
    issue<1>(left, right, a, b);
    issue<2>(left, right, a, b);
    consume<0, 2>(left, right, acc);
    __syncthreads(); // slot zero can be reused only after CTA readers finish
    issue<3>(left, right, a, b);
    consume<1, 2>(left, right, acc);
    consume<2, 1>(left, right, acc);
    consume<3, 0>(left, right, acc);

    const unsigned lane = threadIdx.x % 32;
    const unsigned warp = threadIdx.x / 32;
    const unsigned row = row_origin + lane / 4;
    const unsigned col = col_origin + warp * 8 + (lane % 4) * 2;
    auto* d = out + row * side + col;
    *reinterpret_cast<float2*>(d) = make_float2(ordered_relu(acc[0]), ordered_relu(acc[1]));
    *reinterpret_cast<float2*>(d + 8 * side) = make_float2(ordered_relu(acc[2]), ordered_relu(acc[3]));
}

// Separately test the exact epilogue from the timed entry on bit patterns
// that cannot be entangled with floating-point accumulation order.
extern "C" __global__ void simple_f16_128_ordered_relu_probe(const uint32_t* a, uint32_t* out) {
    const auto lane = threadIdx.x;
    if (lane < 10) out[lane] = __float_as_uint(ordered_relu(__uint_as_float(a[lane])));
}
