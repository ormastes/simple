#include <cuda_runtime.h>
#include <stdint.h>

namespace {
constexpr unsigned side = 256;
constexpr unsigned tile_rows = 32;
constexpr unsigned tile_cols = 64;
constexpr unsigned tile_depth = 32;
constexpr unsigned threads = 128;
constexpr unsigned left_slab = tile_rows * tile_depth;
constexpr unsigned right_slab = tile_depth * tile_cols;

__device__ __forceinline__ unsigned shared_address(const void* data) {
    return static_cast<unsigned>(__cvta_generic_to_shared(data));
}

__device__ __forceinline__ unsigned left_index(unsigned row, unsigned chunk) {
    // A row spans four 16-byte bank groups. Alternate physical row halves
    // in the address low bits, and XOR the next two row bits into the group.
    return row * tile_depth + ((chunk ^ ((row >> 1) & 3)) * 8);
}

__device__ __forceinline__ unsigned right_index(unsigned row, unsigned chunk) {
    return row * tile_cols + ((chunk ^ (row & 7)) * 8);
}

__device__ __forceinline__ void stage_vector(uint16_t* to, const uint16_t* from) {
    asm volatile("cp.async.cg.shared.global [%0], [%1], 16;"
        :: "r"(shared_address(to)), "l"(from) : "memory");
}

template <unsigned Slab>
__device__ __forceinline__ void issue(uint16_t* left, uint16_t* right, const uint16_t* a, const uint16_t* b) {
    constexpr unsigned slot = Slab % 3;
    constexpr unsigned k = Slab * tile_depth;
    const unsigned lane = threadIdx.x;
    const unsigned a_row = lane / 4;
    const unsigned a_chunk = lane % 4;
    stage_vector(left + slot * left_slab + left_index(a_row, a_chunk), a + a_row * side + k + a_chunk * 8);
    const unsigned b_row = lane / 8;
    const unsigned b_chunk = lane % 8;
    stage_vector(right + slot * right_slab + right_index(b_row, b_chunk), b + (b_row + k) * side + b_chunk * 8);
    stage_vector(right + slot * right_slab + right_index(b_row + 16, b_chunk),
        b + (b_row + k + 16) * side + b_chunk * 8);
    asm volatile("cp.async.commit_group;" ::: "memory");
}

template <unsigned Groups>
__device__ __forceinline__ void wait() {
    asm volatile("cp.async.wait_group %0;" :: "n"(Groups) : "memory");
    __syncthreads();
}

__device__ __forceinline__ void mma(float (&c)[4], const unsigned (&a)[4], const unsigned* b) {
    asm volatile("mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32"
        " {%0,%1,%2,%3}, {%4,%5,%6,%7}, {%8,%9}, {%0,%1,%2,%3};"
        : "+f"(c[0]), "+f"(c[1]), "+f"(c[2]), "+f"(c[3])
        : "r"(a[0]), "r"(a[1]), "r"(a[2]), "r"(a[3]), "r"(b[0]), "r"(b[1]));
}

template <unsigned Slab, unsigned Outstanding>
__device__ __forceinline__ void consume(const uint16_t* left, const uint16_t* right, float (&acc)[4][4]) {
    constexpr unsigned slot = Slab % 3;
    const unsigned lane = threadIdx.x & 31;
    const unsigned warp_row = (threadIdx.x >> 5) & 1;
    const unsigned warp_col = threadIdx.x >> 6;
    wait<Outstanding>();
    #pragma unroll
    for (unsigned inner = 0; inner < 2; ++inner) {
        const auto addr = shared_address(left + slot * left_slab +
            left_index(warp_row * 16 + lane % 16, inner * 2 + lane / 16));
        unsigned a[4];
        asm volatile("ldmatrix.sync.aligned.m8n8.x4.shared.b16 {%0,%1,%2,%3}, [%4];"
            : "=r"(a[0]), "=r"(a[1]), "=r"(a[2]), "=r"(a[3]) : "r"(addr));
        #pragma unroll
        for (unsigned pair = 0; pair < 2; ++pair) {
            // Four B matrices are K[0:8] / K[8:16] for each of the
            // adjacent N=8 segments, consumed by two distinct MMA ops.
            const auto baddr = shared_address(right + slot * right_slab +
                right_index(inner * 16 + lane % 16, warp_col * 4 + pair * 2 + lane / 16));
            unsigned b[4];
            asm volatile("ldmatrix.sync.aligned.m8n8.x4.trans.shared.b16 {%0,%1,%2,%3}, [%4];"
                : "=r"(b[0]), "=r"(b[1]), "=r"(b[2]), "=r"(b[3]) : "r"(baddr));
            mma(acc[pair * 2], a, b);
            mma(acc[pair * 2 + 1], a, b + 2);
        }
    }
}

template <unsigned Slab>
__device__ __forceinline__ void advance(uint16_t* left, uint16_t* right, const uint16_t* a,
        const uint16_t* b, float (&acc)[4][4]) {
    issue<Slab + 2>(left, right, a, b);
    consume<Slab, 2>(left, right, acc);
    // The next iteration overwrites this slot. Finish all CTA reads first.
    if constexpr (Slab < 5) __syncthreads();
}
}

// The accumulator is already FP32. Ordered less-than leaves NaNs and -0
// alone, while negative finite values and negative infinity become +0.
__device__ __forceinline__ float ordered_relu(float value) {
    float out;
    asm volatile("{ .reg .pred is_negative; "
                 "setp.lt.f32 is_negative, %1, 0f00000000; "
                 "selp.f32 %0, 0f00000000, %1, is_negative; }"
                 : "=f"(out) : "f"(value));
    return out;
}

extern "C" __global__ __launch_bounds__(128)
void simple_f16_256_triple32x64_relu(const uint16_t* __restrict__ a,
        const uint16_t* __restrict__ b, float* __restrict__ out) {
    __shared__ __align__(128) uint16_t left[3 * left_slab];
    __shared__ __align__(128) uint16_t right[3 * right_slab];
    const unsigned tile_m = blockIdx.x / 4 * tile_rows;
    const unsigned tile_n = blockIdx.x % 4 * tile_cols;
    a += tile_m * side;
    b += tile_n;
    float acc[4][4]{};
    issue<0>(left, right, a, b);
    issue<1>(left, right, a, b);
    advance<0>(left, right, a, b, acc);
    advance<1>(left, right, a, b, acc);
    advance<2>(left, right, a, b, acc);
    advance<3>(left, right, a, b, acc);
    advance<4>(left, right, a, b, acc);
    advance<5>(left, right, a, b, acc);
    consume<6, 1>(left, right, acc);
    consume<7, 0>(left, right, acc);

    const unsigned lane = threadIdx.x & 31;
    const unsigned warp_row = (threadIdx.x >> 5) & 1;
    const unsigned warp_col = threadIdx.x >> 6;
    const unsigned row = tile_m + warp_row * 16 + lane / 4;
    const unsigned col = tile_n + warp_col * 32 + (lane % 4) * 2;
    #pragma unroll
    for (unsigned j = 0; j < 4; ++j) {
        auto* to = out + row * side + col + j * 8;
        *reinterpret_cast<float2*>(to) = make_float2(ordered_relu(acc[j][0]), ordered_relu(acc[j][1]));
        *reinterpret_cast<float2*>(to + 8 * side) = make_float2(ordered_relu(acc[j][2]), ordered_relu(acc[j][3]));
    }
}

// Untimed fixture observes the shared epilogue directly, independent of the
// Tensor Core arithmetic's own propagation and signed-zero behavior.
extern "C" __global__ void simple_f16_256_relu_epilogue_control(
        const float* input, float* output, unsigned size) {
    const unsigned lane = threadIdx.x;
    if (lane < size) output[lane] = ordered_relu(input[lane]);
}
