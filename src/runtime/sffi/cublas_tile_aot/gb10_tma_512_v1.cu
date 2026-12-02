#include <stdint.h>
#include <cuda.h>
#include <cuda_runtime.h>

namespace {
constexpr int matrix_extent = 512;
constexpr unsigned tile_depth = 64;
constexpr unsigned slab_elements = tile_depth * tile_depth;
constexpr unsigned edge_elements = tile_depth * 32;
constexpr unsigned threads = 128;

__device__ __forceinline__ unsigned shared_addr(const void* value) {
    return static_cast<unsigned>(__cvta_generic_to_shared(value));
}

// With 1024-byte plane alignment, the tensor map's SWIZZLE_128B uses
// physical chunk x ^ (y % 8) on a 128-byte row.
__device__ __forceinline__ unsigned swizzled(unsigned row, unsigned chunk) {
    return row * tile_depth + ((chunk ^ (row & 7)) * 8);
}

__device__ __forceinline__ bool elect_producer() {
    if (threadIdx.x >= 32) return false;
    unsigned elected;
    asm volatile("{ .reg .b32 leader; .reg .pred chosen; "
        "elect.sync leader|chosen, %1; selp.u32 %0, 1, 0, chosen; }"
        : "=r"(elected) : "r"(0xffffffffU));
    return elected != 0;
}

__device__ __forceinline__ void bulk_load(uint16_t* destination, const CUtensorMap* map,
        unsigned x, unsigned y, unsigned barrier) {
    asm volatile("cp.async.bulk.tensor.2d.shared::cta.global.mbarrier::complete_tx::bytes"
        " [%0], [%1, {%2, %3}], [%4];"
        :: "r"(shared_addr(destination)), "l"(reinterpret_cast<uint64_t>(map)), "r"(x), "r"(y),
           "r"(barrier) : "memory");
}

template <unsigned Width>
__device__ __forceinline__ void issue(uint16_t* sa, uint16_t* sb, uint16_t* se, uint64_t* completed,
        const CUtensorMap* a, const CUtensorMap* b, const CUtensorMap* edge,
        unsigned row, unsigned col, unsigned base_k) {
    constexpr unsigned expected_bytes = tile_depth * (tile_depth + Width) * sizeof(uint16_t);
    const auto barrier = shared_addr(completed);
    asm volatile("mbarrier.arrive.expect_tx.shared::cta.b64 _, [%0], %1;"
        :: "r"(barrier), "r"(expected_bytes) : "memory");
    bulk_load(sa, a, base_k, row, barrier);
    bulk_load(sb, b, col, base_k, barrier);
    bulk_load(se, edge, col + 64, base_k, barrier);
}

__device__ __forceinline__ void await_stage(const uint64_t* barrier, unsigned phase) {
    asm volatile("{ .reg .pred ready; WAIT_STAGE: "
        "mbarrier.try_wait.parity.shared::cta.b64 ready, [%0], %1; "
        "@!ready bra WAIT_STAGE; }"
        :: "r"(shared_addr(barrier)), "r"(phase) : "memory");
}

__device__ __forceinline__ void load_a(const uint16_t* sa, unsigned row, unsigned chunk,
        unsigned (&fragments)[4]) {
    const auto shared = shared_addr(sa + swizzled(row, chunk));
    asm volatile("ldmatrix.sync.aligned.m8n8.x4.shared.b16 {%0,%1,%2,%3}, [%4];"
        : "=r"(fragments[0]), "=r"(fragments[1]), "=r"(fragments[2]), "=r"(fragments[3]) : "r"(shared));
}

template <unsigned Width>
__device__ __forceinline__ void load_b(const uint16_t* sb, const uint16_t* se,
        unsigned row, unsigned chunk, unsigned (&fragments)[2]) {
    const auto source = chunk < 8 ? sb + swizzled(row, chunk) : se + row * (Width - 64) + (chunk - 8) * 8;
    const auto shared = shared_addr(source);
    asm volatile("ldmatrix.sync.aligned.m8n8.x2.trans.shared.b16 {%0,%1}, [%2];"
        : "=r"(fragments[0]), "=r"(fragments[1]) : "r"(shared));
}

__device__ __forceinline__ void mma(float (&c)[4], const unsigned (&a)[4], const unsigned (&b)[2]) {
    asm volatile("mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%0,%1,%2,%3}, {%4,%5,%6,%7}, {%8,%9}, {%0,%1,%2,%3};"
        : "+f"(c[0]), "+f"(c[1]), "+f"(c[2]), "+f"(c[3])
        : "r"(a[0]), "r"(a[1]), "r"(a[2]), "r"(a[3]), "r"(b[0]), "r"(b[1]));
}

#if defined(SIMPLE_GB10_TMA512_RELU) || defined(SIMPLE_GB10_TMA512_RELU_PROBE)
__device__ __forceinline__ float relu_preserving_unordered_and_zero(float value) {
    // Same ordered < 0 comparison as the existing Simple CUDA epilogue.
    // Select raw bits to preserve either signed zero and unordered values.
    const unsigned bits = __float_as_uint(value);
    unsigned result;
    asm("{ .reg .pred negative; setp.lt.f32 negative, %2, 0f00000000; "
        "selp.b32 %0, 0, %1, negative; }"
        : "=r"(result) : "r"(bits), "f"(value));
    return __uint_as_float(result);
}
#endif

#ifndef SIMPLE_GB10_TMA512_RELU_PROBE
template <unsigned Width>
__device__ __forceinline__ void tile512(const CUtensorMap* a, const CUtensorMap* b, const CUtensorMap* edge,
        float* out, uint16_t* sa, uint16_t* sb, uint16_t* se, uint64_t* completed,
        unsigned row, unsigned col, bool producer) {
    constexpr unsigned WarpCols = 2;
    constexpr unsigned local_mmas_m = 2;
    constexpr unsigned local_mmas_n = Width / WarpCols / 8;
    const unsigned lane = threadIdx.x % 32;
    const unsigned warp = threadIdx.x / 32;
    const unsigned offset_m = (warp / WarpCols) * local_mmas_m * 16;
    const unsigned offset_n = (warp % WarpCols) * local_mmas_n * 8;
    float accum[local_mmas_m][local_mmas_n][4]{};

    if (producer) {
        issue<Width>(sa, sb, se, completed, a, b, edge, row, col, 0);
    }
    #pragma unroll 1
    for (unsigned slab = 0; slab < matrix_extent / tile_depth; ++slab) {
        const unsigned current = slab & 1;
        const unsigned next = current ^ 1;
        if (producer && slab + 1 < matrix_extent / tile_depth)
            issue<Width>(sa + next * slab_elements, sb + next * slab_elements, se + next * edge_elements,
                completed + next, a, b, edge, row, col, (slab + 1) * tile_depth);
        await_stage(completed + current, (slab >> 1) & 1);
        const auto* ash = sa + current * slab_elements;
        const auto* bsh = sb + current * slab_elements;
        const auto* esh = se + current * edge_elements;
        #pragma unroll
        for (unsigned inner = 0; inner < tile_depth / 16; ++inner) {
            unsigned a_regs[local_mmas_m][4];
            unsigned b_regs[local_mmas_n][2];
            #pragma unroll
            for (unsigned im = 0; im < local_mmas_m; ++im)
                load_a(ash, offset_m + im * 16 + lane % 16, inner * 2 + lane / 16, a_regs[im]);
            #pragma unroll
            for (unsigned in = 0; in < local_mmas_n; ++in)
                load_b<Width>(bsh, esh, inner * 16 + lane % 16, offset_n / 8 + in, b_regs[in]);
            #pragma unroll
            for (unsigned im = 0; im < local_mmas_m; ++im)
                #pragma unroll
                for (unsigned in = 0; in < local_mmas_n; ++in)
                    mma(accum[im][in], a_regs[im], b_regs[in]);
        }
        // All readers of this stage must finish before the producer may
        // reuse the stage in the next loop iteration.
        if (slab + 2 < matrix_extent / tile_depth) __syncthreads();
    }
    #pragma unroll
    for (unsigned im = 0; im < local_mmas_m; ++im) {
        const auto top = (row + offset_m + im * 16 + lane / 4) * matrix_extent;
        #pragma unroll
        for (unsigned in = 0; in < local_mmas_n; ++in) {
            const auto dst = top + col + offset_n + in * 8 + (lane % 4) * 2;
#ifdef SIMPLE_GB10_TMA512_RELU
            #pragma unroll
            for (unsigned item = 0; item < 4; ++item)
                accum[im][in][item] = relu_preserving_unordered_and_zero(accum[im][in][item]);
#endif
            *reinterpret_cast<float2*>(out + dst) = make_float2(accum[im][in][0], accum[im][in][1]);
            *reinterpret_cast<float2*>(out + dst + 8 * matrix_extent) =
                make_float2(accum[im][in][2], accum[im][in][3]);
        }
    }
}
}

extern "C" __global__ __launch_bounds__(128)
#ifdef SIMPLE_GB10_TMA512_RELU
void gb10_f16_512_tma_six_column_tiles_relu(
#else
void gb10_f16_512_tma_six_column_tiles(
#endif
    const __grid_constant__ CUtensorMap a,
    const __grid_constant__ CUtensorMap b, const __grid_constant__ CUtensorMap b16,
    const __grid_constant__ CUtensorMap b32, float* out) {
    __shared__ __align__(1024) uint16_t sa[2 * slab_elements];
    __shared__ __align__(1024) uint16_t sb[2 * slab_elements];
    __shared__ __align__(128) uint16_t se[2 * edge_elements];
    __shared__ __align__(8) uint64_t completed[2];
    const bool producer = elect_producer();
    if (producer) {
        asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(shared_addr(completed)) : "memory");
        asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(shared_addr(completed + 1)) : "memory");
        asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
    }
    __syncthreads();

    const unsigned row = blockIdx.x / 6 * 64;
    const unsigned tile_col = blockIdx.x % 6;
    if (tile_col < 4) {
        tile512<80>(&a, &b, &b16, out, sa, sb, se, completed, row, tile_col * 80, producer);
    } else {
        tile512<96>(&a, &b, &b32, out, sa, sb, se, completed, row, 320 + (tile_col - 4) * 96, producer);
    }
}
#else
}

extern "C" __global__ void gb10_tma512_relu_epilogue_probe(const unsigned* values, unsigned* output, unsigned count) {
    const unsigned index = blockIdx.x * blockDim.x + threadIdx.x;
    if (index < count)
        output[index] = __float_as_uint(relu_preserving_unordered_and_zero(__uint_as_float(values[index])));
}
#endif
