// Device-only matched benchmark of the exact public-route scalar GEMM PTX.
#include <cuda.h>
#include <cublas_v2.h>
#include <cublasLt.h>
#include <dlfcn.h>

#include "simple_cutlass_aot_v1.h"
#include "simple_cublas_tile_aot_v1.h"
#include "fixtures/cute_tensorop_driver.hpp"

#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

// CUDA 13's unsuffixed macro denotes v4. The existing Simple Processing
// provider explicitly uses v2 and default scheduling flags.
extern "C" CUresult CUDAAPI cuCtxCreate_v2(CUcontext*, unsigned int, CUdevice);

namespace {

void cuda(CUresult status, const char* operation) {
    if (status != CUDA_SUCCESS) {
        const char* description = nullptr;
        cuGetErrorString(status, &description);
        throw std::runtime_error(std::string(operation) + ": " +
                                 (description ? description : std::to_string(status)));
    }
}

void blas(cublasStatus_t status, const char* operation) {
    if (status != CUBLAS_STATUS_SUCCESS) {
        throw std::runtime_error(std::string(operation) + ": " + cublasGetStatusString(status));
    }
}

struct Shape {
    int m, n, k, launches;
};

// Precommitted for every shape and route. CUDA documents approximately
// 0.5 us event resolution; 256 GEMMs reduce that to about 0.001953 us each.
constexpr int gemms_per_graph = 256;
constexpr int parity_samples = 24;
constexpr double nominal_event_resolution_us = 0.5;
constexpr std::array shapes{
    Shape{33, 47, 29, gemms_per_graph}, Shape{128, 128, 128, gemms_per_graph},
    Shape{256, 256, 256, gemms_per_graph}, Shape{512, 512, 512, gemms_per_graph},
    Shape{257, 769, 511, gemms_per_graph}, Shape{1024, 1024, 1024, gemms_per_graph},
};
constexpr Shape cute_fixed_shape{5, 3, 1, gemms_per_graph};
constexpr std::array labels{
    "simple_ptx", "cublas_32f_pedantic", "cublas_32f", "cutlass_aot", "tilelang_aot", "cute_aot", "simple_cublas_aot", "simple_ptx_retained", "cute_tensorop",
};
constexpr std::array relu_labels{
    "simple_ptx_relu", "unused", "cublaslt_relu", "cutlass_relu_aot", "tilelang_relu_aot",
    "cute_relu_aot", "simple_cublas_relu_aot", "simple_ptx_retained_relu", "cute_tensorop_relu",
};
constexpr std::size_t builtin_routes = 3;
constexpr std::array artifact_flags{"--cutlass-aot", "--tilelang-aot", "--cute-aot", "--simple-cublas-aot"};
constexpr std::size_t cute_slot = 2;
constexpr std::size_t simple_cublas_slot = 3;
constexpr std::size_t direct_cublas_route = 2;
constexpr std::size_t backed_cublas_route = builtin_routes + simple_cublas_slot;
constexpr std::size_t retained_route = builtin_routes + artifact_flags.size();
constexpr std::size_t cute_tensorop_route = retained_route + 1;
static_assert(labels.size() == cute_tensorop_route + 1);
static_assert(relu_labels.size() == labels.size());
constexpr char retained_entry[] = "processing_tile_outer_product_fixed_5x3_plain";
constexpr char retained_relu_entry[] = "processing_tile_outer_product_fixed_5x3_relu";

bool is_cute_fixed_shape(Shape s) {
    return s.m == cute_fixed_shape.m && s.n == cute_fixed_shape.n && s.k == cute_fixed_shape.k;
}
constexpr std::array<std::uint16_t, 8> quarters{
    0, 0x3400, 0x3800, 0x3a00, 0x3c00, 0x3d00, 0x3e00, 0x3f00,
};

constexpr std::array<std::uint16_t, 8> positive_integers{
    0, 0x3c00, 0x4000, 0x4200, 0x4400, 0x4500, 0x4600, 0x4700,
};

enum class InputContract { PositiveQuarters, PositiveIntegers };

struct Operand {
    std::vector<std::int16_t> exact;
    std::vector<std::uint16_t> packed;

    Operand(std::size_t size, std::mt19937& rng, InputContract contract)
        : exact(size), packed(size + size % 2) {
        const auto& values = contract == InputContract::PositiveIntegers ? positive_integers : quarters;
        for (std::size_t i = 0; i != size; ++i) {
            exact[i] = static_cast<std::int16_t>(rng() % 7) + 1;
            packed[i] = values.at(static_cast<std::size_t>(exact[i]));
        }
    }
};

void make_relu_signed_operands(Shape s, InputContract contract, Operand& left) {
    for (int row = 1; row < s.m; row += 2)
        for (int k = 0; k < s.k; ++k) {
            const auto lane = row * s.k + k;
            left.exact[lane] = -left.exact[lane];
            left.packed[lane] |= 0x8000u;
        }

    // For K >= 3 the first output row has a negative prefix and a positive
    // final sum for every column. |A| and B are at most 7, so the positive
    // suffix outweighs the prefix even for the weakest possible B values.
    if (s.k < 3) return;
    const auto& magnitudes = contract == InputContract::PositiveIntegers ? positive_integers : quarters;
    const int prefix = std::max(1, s.k / 3);
    for (int k = 0; k < s.k; ++k) {
        const bool negative = k < prefix;
        const int magnitude = negative ? 1 : 7;
        left.exact[k] = negative ? -magnitude : magnitude;
        left.packed[k] = magnitudes[magnitude] | (negative ? 0x8000u : 0);
    }
}

std::vector<float> host_oracle(Shape s, const Operand& left, const Operand& right,
                               InputContract contract, bool relu = false) {
    std::vector<std::int16_t> right_t(right.exact.size());
    for (int k = 0; k < s.k; ++k)
        for (int n = 0; n < s.n; ++n)
            right_t[n * s.k + k] = right.exact[k * s.n + n];

    // Products and all possible partial sums use the same exact power-of-two
    // scale. Bound the absolute sum, including terms that later cancel.
    constexpr std::int64_t f32_integer_limit = std::int64_t{1} << 24;
    constexpr std::int64_t max_term = 7 * 7;
    if (s.k <= 0 || s.k > f32_integer_limit / max_term)
        throw std::runtime_error("oracle absolute partial-sum bound exceeded");
    const float scale = contract == InputContract::PositiveIntegers ? 1.0f : 0.0625f;
    std::vector<float> result(s.m * s.n);
    for (int m = 0; m < s.m; ++m) {
        for (int n = 0; n < s.n; ++n) {
            std::int32_t sum = 0;
            for (int k = 0; k < s.k; ++k)
                sum += left.exact[m * s.k + k] * right_t[n * s.k + k];
            result[m * s.n + n] = static_cast<float>(relu ? std::max(0, sum) : sum) * scale;
        }
    }
    return result;
}

std::vector<std::size_t> measurement_order(const std::vector<std::size_t>& routes, std::size_t sample) {
    auto groups = routes;
    const auto backed = std::find(groups.begin(), groups.end(), backed_cublas_route);
    const bool paired = backed != groups.end();
    if (paired) groups.erase(backed);
    // Keep the surrounding peer order identical within each AB/BA block.
    const auto rotation = paired ? sample / 2 : sample;
    std::vector<std::size_t> order;
    order.reserve(routes.size());
    for (std::size_t offset = 0; offset < groups.size(); ++offset) {
        const auto route = groups[(rotation + offset) % groups.size()];
        if (paired && route == direct_cublas_route && sample % 2 != 0)
            order.push_back(backed_cublas_route);
        order.push_back(route);
        if (paired && route == direct_cublas_route && sample % 2 == 0)
            order.push_back(backed_cublas_route);
    }
    return order;
}

double sorted_median(const std::vector<double>& values) {
    const auto middle = values.size() / 2;
    if (values.size() % 2 == 0) return (values[middle - 1] + values[middle]) * 0.5;
    return values[middle];
}

void check_measurement_schedule() {
    for (std::size_t optional = 0; optional < (1u << artifact_flags.size()); ++optional) {
        std::vector<std::size_t> routes{0, 1, direct_cublas_route};
        for (std::size_t index = 0; index < artifact_flags.size(); ++index)
            if (optional & (1u << index)) routes.push_back(builtin_routes + index);
        for (std::size_t sample = 0; sample < parity_samples; ++sample) {
            const auto order = measurement_order(routes, sample);
            auto ordered_routes = order;
            std::sort(ordered_routes.begin(), ordered_routes.end());
            if (ordered_routes != routes) throw std::runtime_error("measurement order omitted or repeated a route");
            const auto backed = std::find(order.begin(), order.end(), backed_cublas_route);
            if (backed == order.end()) continue;
            const auto standard = std::find(order.begin(), order.end(), direct_cublas_route);
            if (backed - standard != (sample % 2 == 0 ? 1 : -1))
                throw std::runtime_error("measurement pair order is not balanced and adjacent");
            if (sample % 2 == 0) {
                auto reverse_pair = order;
                std::swap(reverse_pair[standard - order.begin()], reverse_pair[backed - order.begin()]);
                if (reverse_pair != measurement_order(routes, sample + 1))
                    throw std::runtime_error("peer order changed within the paired AB/BA block");
            }
        }
    }
    if (sorted_median({1.0, 2.0, 3.0, 4.0}) != 2.5 || sorted_median({1.0, 2.0, 3.0}) != 2.0)
        throw std::runtime_error("median calculation failed");
}

bool fixed_graph_arguments_match(const CUDA_KERNEL_NODE_PARAMS& node, const std::array<CUdeviceptr, 3>& expected) {
    static_assert(sizeof(CUdeviceptr) == 8);
    std::array<CUdeviceptr, 3> actual{};
    if (node.kernelParams && !node.extra) {
        for (std::size_t index = 0; index < actual.size(); ++index) {
            if (!node.kernelParams[index]) return false;
            std::memcpy(&actual[index], node.kernelParams[index], sizeof(CUdeviceptr));
        }
    } else if (node.extra && !node.kernelParams) {
        const void* buffer = nullptr;
        const void* size = nullptr;
        for (std::size_t index = 0; index < 4; index += 2) {
            if (node.extra[index] == CU_LAUNCH_PARAM_BUFFER_POINTER && !buffer)
                buffer = node.extra[index + 1];
            else if (node.extra[index] == CU_LAUNCH_PARAM_BUFFER_SIZE && !size)
                size = node.extra[index + 1];
            else return false;
        }
        if (node.extra[4] != CU_LAUNCH_PARAM_END || !buffer || !size) return false;
        std::size_t bytes{};
        std::memcpy(&bytes, size, sizeof(bytes));
        if (bytes != sizeof(actual)) return false;
        std::memcpy(actual.data(), buffer, sizeof(actual));
    } else return false;
    return actual == expected;
}

void host_check() {
    std::array<CUdeviceptr, 3> args{0x1000, 0x2000, 0x3000};
    auto wrong = args;
    std::swap(wrong[1], wrong[2]);
    void* parameters[]{&args[0], &args[1], &args[2]};
    CUDA_KERNEL_NODE_PARAMS graph_node{};
    graph_node.kernelParams = parameters;
    if (!fixed_graph_arguments_match(graph_node, args) || fixed_graph_arguments_match(graph_node, wrong))
        throw std::runtime_error("ordered ragged graph argument array check failed");
    std::size_t bytes = sizeof(args);
    void* extra[]{CU_LAUNCH_PARAM_BUFFER_POINTER, args.data(), CU_LAUNCH_PARAM_BUFFER_SIZE, &bytes, CU_LAUNCH_PARAM_END};
    graph_node.kernelParams = nullptr;
    graph_node.extra = extra;
    if (!fixed_graph_arguments_match(graph_node, args) || fixed_graph_arguments_match(graph_node, wrong))
        throw std::runtime_error("ordered ragged graph argument packet check failed");
    --bytes;
    if (fixed_graph_arguments_match(graph_node, args))
        throw std::runtime_error("ordered ragged graph argument check accepted truncated packet");

    const Shape s{3, 5, 7, 1};
    // Decode the packed binary16 operands independently for the host check.
    auto decode = [](std::uint16_t bits) {
        const auto value = static_cast<float>(1024 + (bits & 1023)) / 1024.0f;
        const int exponent = ((bits >> 10) & 31) - 15;
        const auto magnitude = (bits & 0x7fff) == 0 ? 0.0f : std::ldexp(value, exponent);
        return (bits & 0x8000) ? -magnitude : magnitude;
    };
    for (auto contract : {InputContract::PositiveQuarters, InputContract::PositiveIntegers}) {
        std::mt19937 rng(1729);
        Operand left(s.m * s.k, rng, contract), right(s.k * s.n, rng, contract);
        const auto exact = host_oracle(s, left, right, contract);
        for (int m = 0; m < s.m; ++m) {
            for (int n = 0; n < s.n; ++n) {
                double sum = 0;
                for (int k = 0; k < s.k; ++k)
                    sum += static_cast<double>(decode(left.packed[m*s.k + k])) *
                           decode(right.packed[k*s.n + n]);
                if (sum != exact[m*s.n + n]) throw std::runtime_error("host oracle failed");
            }
        }
        if (left.packed.back() != 0 || right.packed.back() != 0)
            throw std::runtime_error("odd half-word padding failed");
        make_relu_signed_operands(s, contract, left);
        const auto fused = host_oracle(s, left, right, contract, true);
        for (int row = 0; row < s.m; ++row)
            for (int col = 0; col < s.n; ++col) {
                double sum = 0, prefix_sum = 0, suffix_sum = 0;
                for (int k = 0; k < s.k; ++k) {
                    const double product = static_cast<double>(decode(left.packed[row*s.k + k])) *
                        decode(right.packed[k*s.n + col]);
                    sum += product;
                    if (k < s.k / 3) prefix_sum += product;
                    else suffix_sum += product;
                }
                const auto late_relu = std::max(0.0, sum);
                if (fused[row*s.n + col] != late_relu || (row % 2 == 0 ? sum <= 0 : sum >= 0))
                    throw std::runtime_error("signed fused host oracle failed");
                if (row == 0 && (prefix_sum >= 0 || suffix_sum <= 0 ||
                        late_relu == std::max(0.0, std::max(0.0, prefix_sum) + suffix_sum)))
                    throw std::runtime_error("fused host fixture did not detect ReLU at a partial sum");
            }
    }
    check_measurement_schedule();
    std::puts("PASS independent packed-half host oracle, odd packet padding and balanced measurement schedule");
}

struct Timing { double device_ms, host_graph_us; };

struct SimpleTileLaunch {
    CUfunction function;
    unsigned blocks;
    unsigned lanes_x;
    unsigned lanes_y;
    const char* entry;
    unsigned shared = 0;
};

struct EventPair {
    CUevent begin{}, end{};

    EventPair() {
        cuda(cuEventCreate(&begin, CU_EVENT_DEFAULT), "create graph start event");
        cuda(cuEventCreate(&end, CU_EVENT_DEFAULT), "create graph stop event");
    }

    void record_start(CUstream stream) const {
        cuda(cuEventRecordWithFlags(begin, stream, CU_EVENT_RECORD_EXTERNAL), "capture graph start event");
    }

    void record_stop(CUstream stream) const {
        cuda(cuEventRecordWithFlags(end, stream, CU_EVENT_RECORD_EXTERNAL), "capture graph stop event");
    }

    void verify_nodes(CUgraph graph, int launches, const char* route, const SimpleTileLaunch* expected,
            std::string* realization = nullptr, const cute_tensorop::Operands* cute_operands = nullptr,
            const std::array<CUdeviceptr, 3>* prepared_operands = nullptr, bool relu = false) const {
        std::size_t count = 0;
        cuda(cuGraphGetNodes(graph, nullptr, &count), "count captured graph nodes");
        if (count < static_cast<std::size_t>(launches) + 2 ||
            (expected && count != static_cast<std::size_t>(launches) + 2))
            throw std::runtime_error(std::string(route) + " capture omitted workload or timing nodes");
        std::vector<CUgraphNode> nodes(count);
        cuda(cuGraphGetNodes(graph, nodes.data(), &count), "enumerate captured graph nodes");
        int starts = 0, stops = 0, kernels = 0;
        for (std::size_t i = 0; i < count; ++i) {
            CUgraphNodeType kind{};
            cuda(cuGraphNodeGetType(nodes[i], &kind), "identify graph node kind");
            if (!expected && realization && kind == CU_GRAPH_NODE_TYPE_KERNEL) {
                CUDA_KERNEL_NODE_PARAMS params{};
                cuda(cuGraphKernelNodeGetParams(nodes[i], &params), "read prepared graph kernel");
                const char* name = nullptr;
                cuda(cuFuncGetName(&name, params.func), "identify prepared graph kernel");
                if (!name || !*name || std::strpbrk(name, " \t\r\n"))
                    throw std::runtime_error("invalid prepared graph kernel name");
                char geometry[128]{};
                std::snprintf(geometry, sizeof(geometry), " grid=%ux%ux%u block=%ux%ux%u shared=%u",
                    params.gridDimX, params.gridDimY, params.gridDimZ, params.blockDimX, params.blockDimY,
                    params.blockDimZ, params.sharedMemBytes);
                const auto literal = std::string(name);
                const bool ragged = literal == "processing_exact_33x47x29_ordered_f16_f32" ||
                                    literal == "processing_exact_33x47x29_ordered_relu_f16_f32";
                const bool fused_cube = literal == "simple_f16_128_ordered_relu_16x32" ||
                                        literal == "simple_f16_256_triple32x64_relu";
                if (ragged || fused_cube) {
                    const char* required = relu ? "processing_exact_33x47x29_ordered_relu_f16_f32"
                                                : "processing_exact_33x47x29_ordered_f16_f32";
                    const auto expected_geometry = ragged ? " grid=33x1x1 block=64x1x1 shared=0"
                                                         : " grid=32x1x1 block=128x1x1 shared=0";
                    if ((ragged ? literal != required : !relu) || std::strcmp(geometry, expected_geometry) ||
                        count != static_cast<std::size_t>(launches) + 2 ||
                        !prepared_operands || !fixed_graph_arguments_match(params, *prepared_operands))
                        throw std::runtime_error("prepared three-pointer graph changed entry, geometry, or matched arguments");
                }
                auto entry = literal + geometry;
                if (kernels++ && *realization != entry)
                    throw std::runtime_error("prepared graph contains different kernel realizations");
                *realization = std::move(entry);
            }
            if (kind != CU_GRAPH_NODE_TYPE_EVENT_RECORD) {
                if (!expected) continue;
                if (kind != CU_GRAPH_NODE_TYPE_KERNEL)
                    throw std::runtime_error(std::string(route) + " capture has an unexpected non-kernel node");
                CUDA_KERNEL_NODE_PARAMS params{};
                cuda(cuGraphKernelNodeGetParams(nodes[i], &params), "verify Simple graph kernel");
                if (params.func != expected->function || params.gridDimX != expected->blocks ||
                    params.gridDimY != 1 || params.gridDimZ != 1 || params.blockDimX != expected->lanes_x ||
                    params.blockDimY != expected->lanes_y || params.blockDimZ != 1 || params.sharedMemBytes != expected->shared)
                    throw std::runtime_error(std::string(route) + " capture changed the Simple entry or launch geometry");
                if (cute_operands && !cute_tensorop::graph_arguments_match(params, *cute_operands))
                    throw std::runtime_error(std::string(route) + " capture changed the matched operands or raster factor");
                ++kernels;
                continue;
            }
            CUevent recorded{};
            cuda(cuGraphEventRecordNodeGetEvent(nodes[i], &recorded), "identify graph event");
            if (recorded == begin) ++starts;
            if (recorded == end) ++stops;
        }
        if (starts != 1 || stops != 1 || (expected && kernels != launches))
            throw std::runtime_error(std::string(route) + " capture requires two exact external timing nodes");
        if (realization && kernels != launches)
            throw std::runtime_error("prepared graph requires one identified kernel per GEMM");
        if (realization && (realization->rfind("gb10_f16_512_tma_six_column_tiles ", 0) == 0 ||
                realization->rfind("gb10_f16_512_tma_six_column_tiles_relu ", 0) == 0 ||
                realization->find("gb10_relu102411OrderedRelu") != std::string::npos) &&
                count != static_cast<std::size_t>(launches) + 2)
            throw std::runtime_error("prepared native graph contains work outside the GEMM and timing nodes");
    }

    Timing measure(CUstream stream, CUgraphExec graph, int launches) const {
        const auto host_begin = std::chrono::steady_clock::now();
        const auto launched = cuGraphLaunch(graph, stream);
        const auto host_end = std::chrono::steady_clock::now();
        cuda(launched, "launch measured graph");
        // Retire this replay before reading its events. Event synchronization
        // alone could see the previous replay's already-completed recording.
        cuda(cuStreamSynchronize(stream), "retire measured graph");
        float ms = 0;
        cuda(cuEventElapsedTime(&ms, begin, end), "read device time within the graph");
        if (!(ms > 0)) throw std::runtime_error("non-positive device event interval");
        return {static_cast<double>(ms) / launches,
                std::chrono::duration<double, std::micro>(host_end - host_begin).count()};
    }

    void destroy_after_drain() const {
        cuda(cuEventDestroy(begin), "destroy graph start event");
        cuda(cuEventDestroy(end), "destroy graph stop event");
    }
};

const void* device_ptr(CUdeviceptr pointer) {
    return reinterpret_cast<const void*>(static_cast<std::uintptr_t>(pointer));
}

struct SimpleTileKernels {
    CUfunction generic{};
    CUfunction outer_product{};
    CUfunction retained{};
};

// Match processing_cuda_tile_outer_product_eligible with the executor's
// default 64-by-64 tile and clamped extents.
bool uses_simple_outer_product(Shape s) {
    return s.k == 1 && s.m > 0 && s.m <= 32 && s.n > 0 && s.n <= 32 / s.m;
}

SimpleTileLaunch guarded_launch(const SimpleTileKernels& kernels, Shape s) {
    if (uses_simple_outer_product(s))
        return {kernels.outer_product, 1, static_cast<unsigned>(s.n), static_cast<unsigned>(s.m),
                "processing_tile_gemm_outer_product_f16"};
    const auto tile_rows = std::min(64, s.m);
    const auto tile_cols = std::min(64, s.n);
    const auto grid = ((s.m + tile_rows - 1) / tile_rows) * ((s.n + tile_cols - 1) / tile_cols);
    return {kernels.generic, static_cast<unsigned>(grid), 128, 1, "processing_tile_gemm"};
}

void launch_simple(const SimpleTileLaunch& launch, bool retained, CUstream stream, Shape s,
                   CUdeviceptr a, CUdeviceptr b, CUdeviceptr output, bool relu = false) {
    const auto tile_rows = static_cast<std::uint64_t>(std::min(64, s.m));
    const auto tile_cols = static_cast<std::uint64_t>(std::min(64, s.n));
    std::array<std::uint64_t, 10> values{
        output, a, b, static_cast<std::uint64_t>(s.m), static_cast<std::uint64_t>(s.n),
        static_cast<std::uint64_t>(s.k), tile_rows, tile_cols, 32, static_cast<std::uint64_t>(relu),
    };
    std::array<void*, values.size()> parameters{};
    const std::size_t count = retained ? 3 : values.size();
    for (std::size_t i = 0; i < count; ++i) parameters[i] = &values[i];
    cuda(cuLaunchKernel(launch.function, launch.blocks, 1, 1, launch.lanes_x, launch.lanes_y, 1,
                        0, stream, parameters.data(), nullptr), launch.entry);
}

void verify_simple_entry(CUfunction function, const char* entry, std::size_t count) {
    const char* name{};
    cuda(cuFuncGetName(&name, function), "resolve loaded Simple function name");
    if (!name || std::strcmp(name, entry) != 0)
        throw std::runtime_error("loaded Simple kernel name did not match the release entry");
    for (std::size_t index = 0; index < count; ++index) {
        std::size_t offset{}, size{};
        cuda(cuFuncGetParamInfo(function, index, &offset, &size), "query loaded Simple kernel parameter");
        if (offset != index * 8 || size != 8)
            throw std::runtime_error("loaded Simple kernel parameter does not have the release word layout");
    }
    std::size_t offset{}, size{};
    if (cuFuncGetParamInfo(function, count, &offset, &size) != CUDA_ERROR_INVALID_VALUE)
        throw std::runtime_error("loaded Simple kernel argument count did not match the release packet");
}

void report_simple_entry(const char* route, Shape s, const SimpleTileLaunch& launch, unsigned argument_count) {
    std::printf("# %s_entry m=%d n=%d k=%d entry=%s grid=%ux1x1 block=%ux%ux1 args=%u\n",
                route, s.m, s.n, s.k, launch.entry, launch.blocks, launch.lanes_x, launch.lanes_y,
                argument_count);
}

void launch_blas(cublasHandle_t handle, Shape s, CUdeviceptr a, CUdeviceptr b, CUdeviceptr output,
                 cublasComputeType_t compute) {
    const float alpha = 1.0f, beta = 0.0f;
    // Column-major C^T = B^T A^T, using the identical dense row-major buffers.
    blas(cublasGemmEx(handle, CUBLAS_OP_N, CUBLAS_OP_N, s.n, s.m, s.k,
                      &alpha, device_ptr(b), CUDA_R_16F, s.n, device_ptr(a), CUDA_R_16F, s.k,
                      &beta, const_cast<void*>(device_ptr(output)), CUDA_R_32F, s.n,
                      compute, CUBLAS_GEMM_DEFAULT), "cublasGemmEx");
}

SimpleCutlassGemmV1 aot_arguments(Shape s, CUdeviceptr a, CUdeviceptr b, CUdeviceptr out,
                                  std::uint64_t a_bytes, std::uint64_t b_bytes, std::uint64_t out_bytes) {
    return {sizeof(SimpleCutlassGemmV1), SIMPLE_CUTLASS_AOT_ABI_V1,
        static_cast<std::uint32_t>(s.m), static_cast<std::uint32_t>(s.n), static_cast<std::uint32_t>(s.k), 0,
        a, b, out, a_bytes, b_bytes, out_bytes};
}

SimpleCutlassGemmV1 aot_inspect_probe(Shape s) {
    // The versioned inspect contract treats these as integers. Never submit
    // these sentinel spans or pass them to a device memory API.
    return aot_arguments(s, 0x10000000, 0x20000000, 0x30000000,
                         2ull * s.m * s.k, 2ull * s.k * s.n, 4ull * s.m * s.n);
}

// Independent native cuBLASLt route using the same explicit FP16/FP32,
// no-workspace and no-split-K admission envelope as the prepared Tile ABI.
class NativeLtRelu {
    cublasLtHandle_t handle_{};
    cublasLtMatmulDesc_t op_{};
    cublasLtMatrixLayout_t bt_{}, at_{}, dt_{};
    cublasLtMatmulPreference_t preference_{};
    cublasLtMatmulAlgo_t algo_{};

public:
    explicit NativeLtRelu(Shape s) {
        blas(cublasLtCreate(&handle_), "create native cuBLASLt");
        blas(cublasLtMatmulDescCreate(&op_, CUBLAS_COMPUTE_32F, CUDA_R_32F), "create fused Lt descriptor");
        const cublasLtEpilogue_t epilogue = CUBLASLT_EPILOGUE_RELU;
        blas(cublasLtMatmulDescSetAttribute(op_, CUBLASLT_MATMUL_DESC_EPILOGUE,
                                           &epilogue, sizeof(epilogue)), "select native ReLU");
        // D^T=B^T*A^T presents the same compact row-major buffers.
        blas(cublasLtMatrixLayoutCreate(&bt_, CUDA_R_16F, s.n, s.k, s.n), "describe native B transpose");
        blas(cublasLtMatrixLayoutCreate(&at_, CUDA_R_16F, s.k, s.m, s.k), "describe native A transpose");
        blas(cublasLtMatrixLayoutCreate(&dt_, CUDA_R_32F, s.n, s.m, s.n), "describe native output transpose");
        blas(cublasLtMatmulPreferenceCreate(&preference_), "create native Lt preference");
        const std::size_t workspace = 0;
        blas(cublasLtMatmulPreferenceSetAttribute(preference_, CUBLASLT_MATMUL_PREF_MAX_WORKSPACE_BYTES,
            &workspace, sizeof(workspace)), "require zero native Lt workspace");
        constexpr std::array alignments{
            CUBLASLT_MATMUL_PREF_MIN_ALIGNMENT_A_BYTES, CUBLASLT_MATMUL_PREF_MIN_ALIGNMENT_B_BYTES,
            CUBLASLT_MATMUL_PREF_MIN_ALIGNMENT_C_BYTES, CUBLASLT_MATMUL_PREF_MIN_ALIGNMENT_D_BYTES,
        };
        for (std::size_t index = 0; index < alignments.size(); ++index) {
            const std::uint32_t bytes = index < 2 ? 2 : 4;
            blas(cublasLtMatmulPreferenceSetAttribute(preference_, alignments[index], &bytes, sizeof(bytes)),
                "set matched native Lt alignment");
        }

        std::array<cublasLtMatmulHeuristicResult_t, 8> choices{};
        int count = 0;
        blas(cublasLtMatmulAlgoGetHeuristic(handle_, op_, bt_, at_, dt_, dt_, preference_,
            static_cast<int>(choices.size()), choices.data(), &count), "find native fused ReLU algorithms");
        if (count < 0 || static_cast<std::size_t>(count) > choices.size())
            throw std::runtime_error("invalid native ReLU heuristic count");
        for (int index = 0; index < count; ++index) {
            const auto& choice = choices[index];
            if (choice.state != CUBLAS_STATUS_SUCCESS || choice.workspaceSize != 0) continue;
            std::uint64_t flags = 0;
            std::uint32_t split_k = 0;
            std::size_t flags_bytes = 0, split_bytes = 0;
            if (cublasLtMatmulAlgoCapGetAttribute(&choice.algo, CUBLASLT_ALGO_CAP_NUMERICAL_IMPL_FLAGS,
                    &flags, sizeof(flags), &flags_bytes) != CUBLAS_STATUS_SUCCESS ||
                cublasLtMatmulAlgoConfigGetAttribute(&choice.algo, CUBLASLT_ALGO_CONFIG_SPLITK_NUM,
                    &split_k, sizeof(split_k), &split_bytes) != CUBLAS_STATUS_SUCCESS ||
                flags_bytes != sizeof(flags) || split_bytes != sizeof(split_k) || split_k > 1 ||
                (flags & CUBLASLT_NUMERICAL_IMPL_FLAGS_ACCUMULATOR_TYPE_MASK) !=
                    CUBLASLT_NUMERICAL_IMPL_FLAGS_ACCUMULATOR_32F) continue;
            algo_ = choice.algo;
            return;
        }
        throw std::runtime_error("no native zero-workspace FP32 fused ReLU algorithm for " +
            std::to_string(s.m) + "x" + std::to_string(s.n) + "x" + std::to_string(s.k));
    }
    void launch(CUstream stream, CUdeviceptr a, CUdeviceptr b, CUdeviceptr output) const {
        const float alpha = 1, beta = 0;
        auto* dst = const_cast<void*>(device_ptr(output));
        blas(cublasLtMatmul(handle_, op_, &alpha, device_ptr(b), bt_, device_ptr(a), at_,
            &beta, dst, dt_, dst, dt_, &algo_, nullptr, 0, reinterpret_cast<cudaStream_t>(stream)),
            "native cuBLASLt GEMM+ReLU");
    }
    void close_after_drain() const {
        blas(cublasLtMatmulPreferenceDestroy(preference_), "destroy native Lt preference");
        blas(cublasLtMatrixLayoutDestroy(dt_), "destroy native output layout");
        blas(cublasLtMatrixLayoutDestroy(at_), "destroy native A layout");
        blas(cublasLtMatrixLayoutDestroy(bt_), "destroy native B layout");
        blas(cublasLtMatmulDescDestroy(op_), "destroy native Lt descriptor");
        blas(cublasLtDestroy(handle_), "destroy native Lt handle");
    }
};

class TileAot {
    const char* label_;
    void* module_;
    decltype(&simple_cutlass_gemm_inspect_v1) inspect_;
    decltype(&simple_cutlass_gemm_submit_v1) submit_;
    decltype(&rt_tile_aot_executor_prepare_v1) prepare_ = nullptr;
    decltype(&rt_tile_aot_executor_retire_v1) retire_ = nullptr;
    decltype(&rt_tile_aot_executor_begin_capture_v1) begin_capture_ = nullptr;

    static SimpleCutlassGemmResultV1 result() {
        return {sizeof(SimpleCutlassGemmResultV1), SIMPLE_CUTLASS_AOT_ABI_V1, 0, 0, 0, 0, 0};
    }

public:
    TileAot(const char* label, const char* path, bool warm_path, bool relu)
        : label_(label), module_(dlopen(path, RTLD_NOW | RTLD_LOCAL)) {
        if (!module_) throw std::runtime_error(std::string(label_) + " image: " + dlerror());
        inspect_ = reinterpret_cast<decltype(inspect_)>(
            dlvsym(module_, relu ? "rt_tile_aot_gemm_relu_inspect_v1" : "rt_tile_aot_gemm_inspect_v1", "SIMPLE_TILE_AOT_1.0"));
        submit_ = reinterpret_cast<decltype(submit_)>(
            dlvsym(module_, relu ? "rt_tile_aot_gemm_relu_submit_v1" : "rt_tile_aot_gemm_submit_v1", "SIMPLE_TILE_AOT_1.0"));
        if (!inspect_ || !submit_) {
            dlclose(module_);
            throw std::runtime_error(std::string(label_) + " canonical versioned Tile AOT exports absent");
        }
        if (warm_path) {
            prepare_ = reinterpret_cast<decltype(prepare_)>(
                dlvsym(module_, "rt_tile_aot_executor_prepare_v1", "SIMPLE_TILE_AOT_1.0"));
            retire_ = reinterpret_cast<decltype(retire_)>(
                dlvsym(module_, "rt_tile_aot_executor_retire_v1", "SIMPLE_TILE_AOT_1.0"));
            begin_capture_ = reinterpret_cast<decltype(begin_capture_)>(
                dlvsym(module_, "rt_tile_aot_executor_begin_capture_v1", "SIMPLE_TILE_AOT_1.0"));
            if (!prepare_ || !retire_ || !begin_capture_) {
                dlclose(module_);
                throw std::runtime_error(std::string(label_) + " warm Tile AOT prepare/capture/retire exports absent");
            }
        }
    }
    // A thrown driver error can leave work accepted without a proven
    // completion. Only the successful drained path explicitly closes it.
    TileAot(const TileAot&) = delete;
    TileAot& operator=(const TileAot&) = delete;
    void close_after_drain() { dlclose(module_); }

    bool supports(const SimpleCutlassGemmV1& args, Shape s) const {
        auto evidence = result();
        const auto status = inspect_(&args, &evidence);
        if (evidence.phase != SIMPLE_CUTLASS_PRE_SUBMISSION || evidence.status != status)
            throw std::runtime_error(std::string(label_) + " invalid pre-submission inspect evidence");
        if (status == SIMPLE_CUTLASS_OK && evidence.workspace_bytes == 0) return true;
        std::printf("# %s unavailable m=%d n=%d k=%d inspect_status=%d workspace_bytes=%llu\n",
                    label_, s.m, s.n, s.k, status, static_cast<unsigned long long>(evidence.workspace_bytes));
        return false;
    }

    void prepare(Shape s, CUcontext context, CUstream stream, bool relu) const {
        if (!prepare_) return;
        const SimpleCuBlasLtPrepareV1 request{sizeof(SimpleCuBlasLtPrepareV1), SIMPLE_CUTLASS_AOT_ABI_V1,
            static_cast<std::uint32_t>(s.m), static_cast<std::uint32_t>(s.n), static_cast<std::uint32_t>(s.k),
            relu ? SIMPLE_CUBLAS_TILE_RELU_V1 : SIMPLE_CUBLAS_TILE_PLAIN_V1,
            reinterpret_cast<std::uintptr_t>(context), reinterpret_cast<std::uintptr_t>(stream)};
        auto evidence = result();
        const auto status = prepare_(&request, &evidence);
        check_executor_evidence(status, evidence, "prepare");
    }

    void begin_capture(CUcontext context, CUstream stream) const {
        const auto submission = submit_record(context, stream);
        auto evidence = result();
        const auto status = begin_capture_(&submission, &evidence);
        check_executor_evidence(status, evidence, "begin capture");
    }

    void retire(CUcontext context, CUstream stream) const {
        if (!retire_) return;
        auto evidence = result();
        const auto status = retire_(reinterpret_cast<std::uintptr_t>(context),
            reinterpret_cast<std::uintptr_t>(stream), &evidence);
        check_executor_evidence(status, evidence, "retire");
    }

    void check_executor_evidence(std::int32_t status, const SimpleCutlassGemmResultV1& evidence,
                                 const char* operation) const {
        if (status != SIMPLE_CUTLASS_OK || evidence.status != status ||
            evidence.phase != SIMPLE_CUTLASS_PRE_SUBMISSION || evidence.workspace_bytes != 0) {
            std::fprintf(stderr, "%s %s status=%d phase=%u driver_status=%d producer_status=%d\n",
                         label_, operation, status, evidence.phase, evidence.cuda_driver_status, evidence.cutlass_status);
            throw std::runtime_error(std::string(label_) + " returned invalid executor evidence");
        }
    }

    void verify_host_contract(Shape supported, bool fixed_shape) const {
        auto descriptor = aot_inspect_probe(supported);
        if (!supports(descriptor, supported))
            throw std::runtime_error(std::string(label_) + " expected host inspect shape refused");
        auto evidence = result();
        --descriptor.struct_size;
        if (inspect_(&descriptor, &evidence) != SIMPLE_CUTLASS_BAD_ABI ||
            evidence.phase != SIMPLE_CUTLASS_PRE_SUBMISSION)
            throw std::runtime_error(std::string(label_) + " bad V1 record was accepted");
        if (fixed_shape) {
            evidence = result();
            const auto wrong_shape = aot_inspect_probe(Shape{5, 3, 2, 1});
            if (inspect_(&wrong_shape, &evidence) != SIMPLE_CUTLASS_BAD_DESCRIPTOR ||
                evidence.phase != SIMPLE_CUTLASS_PRE_SUBMISSION)
                throw std::runtime_error(std::string(label_) + " non-fixed CuTe shape was accepted");
        }
        if (prepare_) {
            evidence = result();
            const SimpleCuBlasLtPrepareV1 malformed{};
            if (prepare_(&malformed, &evidence) != SIMPLE_CUTLASS_BAD_ABI ||
                evidence.phase != SIMPLE_CUTLASS_PRE_SUBMISSION)
                throw std::runtime_error(std::string(label_) + " malformed prepare was accepted");
            evidence = result();
            const SimpleCutlassSubmitV1 malformed_capture{};
            if (begin_capture_(&malformed_capture, &evidence) != SIMPLE_CUTLASS_BAD_ABI ||
                evidence.phase != SIMPLE_CUTLASS_PRE_SUBMISSION)
                throw std::runtime_error(std::string(label_) + " malformed capture was accepted");
        }
        std::printf("PASS %s Tile AOT V1 exports and inspect m=%d n=%d k=%d\n",
                    label_, supported.m, supported.n, supported.k);
    }

    static SimpleCutlassSubmitV1 submit_record(CUcontext context, CUstream stream) {
        return {
            sizeof(SimpleCutlassSubmitV1), SIMPLE_CUTLASS_AOT_ABI_V1,
            reinterpret_cast<std::uintptr_t>(context), reinterpret_cast<std::uintptr_t>(stream), 0, 0,
        };
    }

    void launch(const SimpleCutlassGemmV1& args, CUcontext context, CUstream stream) const {
        const auto submission = submit_record(context, stream);
        auto evidence = result();
        const auto status = submit_(&args, &submission, &evidence);
        if (status != SIMPLE_CUTLASS_OK || evidence.phase != SIMPLE_CUTLASS_ENQUEUED) {
            std::fprintf(stderr, "%s submit status=%d phase=%u driver_status=%d producer_status=%d\n",
                         label_, status, evidence.phase, evidence.cuda_driver_status, evidence.cutlass_status);
            throw std::runtime_error(std::string(label_) + " did not enqueue");
        }
    }
};

using Artifacts = std::array<std::unique_ptr<TileAot>, artifact_flags.size()>;

std::uint64_t verify(CUdeviceptr output, const std::vector<float>& oracle, const char* route) {
    auto actual = oracle;
    cuda(cuMemcpyDtoH(actual.data(), output, actual.size() * sizeof(float)), "copy correctness output");
    std::uint64_t digest = 14695981039346656037ull;
    for (std::size_t i = 0; i < actual.size(); ++i) {
        if (actual[i] != oracle[i]) {
            std::fprintf(stderr, "%s oracle mismatch at %zu: actual %.9g, expected %.9g\n",
                         route, i, actual[i], oracle[i]);
            throw std::runtime_error("device oracle mismatch");
        }
        const auto bits = actual[i] == 0 ? 0u : std::bit_cast<std::uint32_t>(actual[i]);
        digest = (digest ^ bits) * 1099511628211ull;
    }
    return digest;
}

void measure_shape(Shape s, int samples, const SimpleTileKernels& kernels, CUcontext context, CUstream stream,
                   cublasHandle_t handle, const Artifacts& artifacts, InputContract contract,
                   bool prepared_receipts, bool witness_only, bool relu, const cute_tensorop::Kernel* cute_large) {
    const auto& route_labels = relu ? relu_labels : labels;
    std::mt19937 rng(1729 + s.m * 3 + s.n * 5 + s.k * 7);
    Operand left(s.m * s.k, rng, contract);
    const Operand right(s.k * s.n, rng, contract);
    if (relu) make_relu_signed_operands(s, contract, left);
    const auto oracle = host_oracle(s, left, right, contract, relu);
    CUdeviceptr a{}, b{}, output{};
    const auto a_bytes = left.packed.size() * sizeof(std::uint16_t);
    const auto b_bytes = right.packed.size() * sizeof(std::uint16_t);
    cuda(cuMemAlloc(&a, a_bytes), "allocate A");
    cuda(cuMemAlloc(&b, b_bytes), "allocate B");
    cuda(cuMemAlloc(&output, oracle.size() * sizeof(float)), "allocate C");
    cuda(cuMemcpyHtoD(a, left.packed.data(), a_bytes), "copy A");
    cuda(cuMemcpyHtoD(b, right.packed.data(), b_bytes), "copy B");
    const auto aot_args = aot_arguments(s, a, b, output, a_bytes, b_bytes, oracle.size() * sizeof(float));
    const auto guarded = guarded_launch(kernels, s);
    const SimpleTileLaunch retained{kernels.retained, 1, 3, 5, relu ? retained_relu_entry : retained_entry};
    std::vector<std::size_t> routes = witness_only ? std::vector<std::size_t>{backed_cublas_route} :
        relu ? std::vector<std::size_t>{0, direct_cublas_route} : std::vector<std::size_t>{0, 1, 2};
    if (!witness_only && is_cute_fixed_shape(s)) routes.push_back(retained_route);
    const SimpleTileLaunch cute_launch{cute_large ? cute_large->function() : nullptr,
        cute_tensorop::grid, cute_tensorop::lanes, 1, cute_tensorop::entry, cute_tensorop::shared};
    const cute_tensorop::Operands cute_operands{a, b, output};
    if (cute_large && s.m == int(cute_tensorop::side) && s.n == s.m && s.k == s.m)
        routes.push_back(cute_tensorop_route);
    for (std::size_t index = 0; !witness_only && index < artifacts.size(); ++index) {
        // Only the fixed CuTe shape joins the matched suite for this producer.
        if (index == cute_slot && !is_cute_fixed_shape(s)) continue;
        if (artifacts[index] && artifacts[index]->supports(aot_args, s))
            routes.push_back(builtin_routes + index);
    }
    const bool has_warm = std::find(routes.begin(), routes.end(), backed_cublas_route) != routes.end();
    if (artifacts[simple_cublas_slot] && (!has_warm ||
            (witness_only && !artifacts[simple_cublas_slot]->supports(aot_args, s))))
        throw std::runtime_error("selected simple_cublas_aot refused a matched shape");
    std::unique_ptr<NativeLtRelu> native_relu;
    if (relu) native_relu = std::make_unique<NativeLtRelu>(s);
    if (has_warm) artifacts[simple_cublas_slot]->prepare(s, context, stream, relu);
    auto launch = [&](std::size_t route) {
        if (route == 0) launch_simple(guarded, false, stream, s, a, b, output, relu);
        else if (relu && route == direct_cublas_route) native_relu->launch(stream, a, b, output);
        else if (route == cute_tensorop_route) cuda(cute_large->launch(stream, a, b, output), "launch pinned CuTe TensorOp");
        else if (route == retained_route) launch_simple(retained, true, stream, s, a, b, output);
        else if (route < builtin_routes)
            launch_blas(handle, s, a, b, output, route == 1 ? CUBLAS_COMPUTE_32F_PEDANTIC : CUBLAS_COMPUTE_32F);
        else artifacts[route - builtin_routes]->launch(aot_args, context, stream);
    };

    std::array<CUgraphExec, labels.size()> graphs{};
    std::array<std::unique_ptr<EventPair>, labels.size()> clocks;
    std::array<std::vector<Timing>, labels.size()> timings;
    std::array<std::uint64_t, labels.size()> digests{};
    std::string prepared_realization;
    const std::array<CUdeviceptr, 3> prepared_operands{a, b, output};
    std::vector<double> host_capture_enqueue_us;
    for (const auto route : routes) {
        cuda(cuMemsetD32Async(output, 0x7fc0dead, oracle.size(), stream), "poison output");
        launch(route);
        cuda(cuStreamSynchronize(stream), "retire correctness operation");
        digests[route] = verify(output, oracle, route_labels[route]);
        clocks[route] = std::make_unique<EventPair>();
        if (route == backed_cublas_route) {
            artifacts[simple_cublas_slot]->begin_capture(context, stream);
        } else {
            cuda(cuStreamBeginCapture(stream, CU_STREAM_CAPTURE_MODE_THREAD_LOCAL), "begin timing graph capture");
        }
        clocks[route]->record_start(stream);
        if (!witness_only && prepared_receipts && route == backed_cublas_route &&
                s.m == 512 && s.n == 512 && s.k == 512) {
            // Capture-time CPU submission includes descriptor encoding. Graph
            // replay measures a separate already-encoded device workload.
            host_capture_enqueue_us.reserve(s.launches);
            for (int i = 0; i < s.launches; ++i) {
                const auto start = std::chrono::steady_clock::now();
                launch(route);
                host_capture_enqueue_us.push_back(std::chrono::duration<double, std::micro>(
                    std::chrono::steady_clock::now() - start).count());
            }
        } else {
            for (int i = 0; i < s.launches; ++i) launch(route);
        }
        clocks[route]->record_stop(stream);
        CUgraph graph{};
        cuda(cuStreamEndCapture(stream, &graph), "end timing graph capture");
        const auto* expected = route == 0 ? &guarded : route == retained_route ? &retained : route == cute_tensorop_route ? &cute_launch : nullptr;
        clocks[route]->verify_nodes(graph, s.launches, route_labels[route], expected,
            prepared_receipts && route == backed_cublas_route ? &prepared_realization : nullptr,
            route == cute_tensorop_route ? &cute_operands : nullptr, &prepared_operands, relu);
        cuda(cuGraphInstantiate(&graphs[route], graph, 0), "instantiate timing graph");
        cuda(cuGraphDestroy(graph), "destroy graph description");
    }
    for (int warmup = 0; !witness_only && warmup < 2; ++warmup)
        for (const auto route : routes) {
            cuda(cuGraphLaunch(graphs[route], stream), "warm graph");
            cuda(cuStreamSynchronize(stream), "retire warm graph");
        }

    // Rotate all groups. Measure the two cuBLAS paths adjacently with
    // equally frequent AB and BA order in the full parity suite.
    for (int sample = 0; sample < samples; ++sample)
        for (const auto route : measurement_order(routes, sample))
            timings[route].push_back(clocks[route]->measure(stream, graphs[route], s.launches));

    // Re-poison and verify every captured route after timing. A shape
    // emits no rows unless all of its measured graphs still write the oracle.
    for (const auto route : routes) {
        cuda(cuMemsetD32Async(output, 0x7fc0dead, oracle.size(), stream), "poison replay output");
        cuda(cuGraphLaunch(graphs[route], stream), "replay correctness graph");
        cuda(cuStreamSynchronize(stream), "retire correctness graph");
        if (verify(output, oracle, route_labels[route]) != digests[route])
            throw std::runtime_error(std::string(route_labels[route]) + " graph replay changed its output");
    }

    if (!witness_only) {
        report_simple_entry(route_labels[0], s, guarded, 10);
        if (is_cute_fixed_shape(s)) report_simple_entry(route_labels[retained_route], s, retained, 3);
    }
    for (const auto route : routes) {
        cuda(cuGraphExecDestroy(graphs[route]), "destroy timing graph");
        clocks[route]->destroy_after_drain();
    }
    if (has_warm) {
        cuda(cuStreamSynchronize(stream), "drain prepared Tile stream");
        artifacts[simple_cublas_slot]->retire(context, stream);
    }

    if (native_relu) native_relu->close_after_drain();

    cuda(cuMemFree(output), "free C");
    cuda(cuMemFree(b), "free B");
    cuda(cuMemFree(a), "free A");
    if (!prepared_realization.empty())
        std::printf("# simple_cublas_kernel m=%d n=%d k=%d name=%s\n",
            s.m, s.n, s.k, prepared_realization.c_str());
    if (witness_only) return;
    if (!host_capture_enqueue_us.empty()) {
        std::sort(host_capture_enqueue_us.begin(), host_capture_enqueue_us.end());
        std::printf("# simple_cublas_host_capture_enqueue_us m=%d n=%d k=%d samples=%zu median=%.6f min=%.6f max=%.6f\n",
            s.m, s.n, s.k, host_capture_enqueue_us.size(),
            host_capture_enqueue_us[host_capture_enqueue_us.size() / 2],
            host_capture_enqueue_us.front(), host_capture_enqueue_us.back());
    }

    if (has_warm) {
        std::vector<double> deltas;
        std::printf("# paired_device_delta_us m=%d n=%d k=%d reference=%s route=%s",
                    s.m, s.n, s.k, route_labels[direct_cublas_route], route_labels[backed_cublas_route]);
        for (int sample = 0; sample < samples; ++sample) {
            const auto delta = 1000.0 * (timings[backed_cublas_route][sample].device_ms -
                                         timings[direct_cublas_route][sample].device_ms);
            deltas.push_back(delta);
            std::printf(" %+.6f", delta);
        }
        std::sort(deltas.begin(), deltas.end());
        std::printf(" median_paired_delta=%+.6f\n", sorted_median(deltas));
    }

    for (const auto route : routes) {
        const auto& raw = timings[route];
        std::vector<double> device, host;
        for (const auto& sample : raw) {
            device.push_back(sample.device_ms);
            host.push_back(sample.host_graph_us);
        }
        std::sort(device.begin(), device.end());
        std::sort(host.begin(), host.end());
        const double median = sorted_median(device);
        const auto gflops = 2.0 * s.m * s.n * s.k / (median * 1.0e6);
        std::printf("# samples_us m=%d n=%d k=%d route=%s", s.m, s.n, s.k, route_labels[route]);
        for (const auto& sample : raw) std::printf(" %.6f", sample.device_ms * 1000);
        std::putchar('\n');
        std::printf("%d,%d,%d,%s,%d,%d,%.6f,%.6f,%.6f,%.3f,%.6f,true,%016llx\n",
                    s.m, s.n, s.k, route_labels[route], s.launches, samples,
                    median * 1000, device.front() * 1000, device.back() * 1000, gflops,
                    sorted_median(host), static_cast<unsigned long long>(digests[route]));
    }
    std::fflush(stdout);

}
} // namespace

int main(int argc, char** argv) try {
    static_assert(std::endian::native == std::endian::little);
    if (argc == 2 && std::strcmp(argv[1], "--host-check") == 0) {
        host_check();
        unsigned compact_shapes = 0;
        for (int m = 0; m <= 33; ++m) {
            for (int n = 0; n <= 33; ++n) {
                const bool expected = m > 0 && n > 0 && m * n <= 32;
                if (uses_simple_outer_product(Shape{m,n,1,gemms_per_graph}) != expected ||
                    uses_simple_outer_product(Shape{m,n,2,gemms_per_graph}))
                    throw std::runtime_error("Simple compact CUDA selector mismatch");
                if (expected) ++compact_shapes;
            }
        }
        if (compact_shapes != 119) throw std::runtime_error("incomplete Simple compact CUDA selector check");
        return 0;
    }
    const bool context_only = argc >= 2 && std::strcmp(argv[1], "--context-only") == 0;
    const bool inspect_only = argc >= 2 && std::strcmp(argv[1], "--inspect-only") == 0;
    const char* retained_ptx = nullptr;
    const char* cute_tensorop_cubin = nullptr;
    bool quick = false;
    bool relu = false;
    bool prepared_receipts = false;
    bool witness_only = false;
    bool primary_context = false;
    std::array<const char*, artifact_flags.size()> artifact_paths{};
    for (int index = 2; index < argc; ++index) {
        if (!inspect_only && !context_only && !cute_tensorop_cubin && index + 1 < argc &&
            std::strcmp(argv[index], "--cute-tensorop-cubin") == 0) {
            cute_tensorop_cubin = argv[++index];
            continue;
        }
        if (!context_only && std::strcmp(argv[index], "--relu") == 0 && !relu) {
            relu = true;
            continue;
        }
        if (std::strcmp(argv[index], "--retained-ptx") == 0 && !inspect_only && !context_only &&
            !retained_ptx && index + 1 < argc) {
            retained_ptx = argv[++index];
            continue;
        }
        if (std::strcmp(argv[index], "--primary-context") == 0 && !inspect_only && !primary_context) {
            primary_context = true;
            continue;
        }
        if (std::strcmp(argv[index], "--quick") == 0 && !context_only && !inspect_only && !quick) {
            quick = true;
            continue;
        }
        if (!context_only && !inspect_only &&
                std::strcmp(argv[index], "--prepared-kernel-receipts") == 0 && !prepared_receipts) {
            prepared_receipts = true;
            continue;
        }
        if (!context_only && !inspect_only &&
                std::strcmp(argv[index], "--prepared-witness-only") == 0 && !witness_only) {
            witness_only = true;
            continue;
        }
        const auto flag = std::find_if(artifact_flags.begin(), artifact_flags.end(),
            [&](const char* option) { return std::strcmp(argv[index], option) == 0; });
        const auto slot = static_cast<std::size_t>(flag - artifact_flags.begin());
        if (context_only || flag == artifact_flags.end() || artifact_paths[slot] || index + 1 == argc)
            return 64;
        artifact_paths[slot] = argv[++index];
    }
    if (argc < 2 || (!inspect_only && !context_only && !retained_ptx)) {
        std::fprintf(stderr, "usage: %s SIMPLE_PTX --retained-ptx RETAINED_PTX [--quick] [--primary-context] [--relu] "
                     "[--cutlass-aot PATH] [--tilelang-aot PATH] [--cute-aot PATH] [--cute-tensorop-cubin PATH] [--simple-cublas-aot PATH] | "
                     "--context-only [--primary-context] | --host-check | --inspect-only [--relu] AOT_OPTIONS\n", argv[0]);
        return 64;
    }
    if (cute_tensorop_cubin && quick) return 64;
    const auto& route_labels = relu ? relu_labels : labels;
    if ((prepared_receipts || witness_only) && !artifact_paths[simple_cublas_slot]) return 64;
    if ((prepared_receipts && witness_only) || ((prepared_receipts || witness_only) && quick)) return 64;
    auto load_artifacts = [&] {
        Artifacts loaded;
        for (std::size_t index = 0; index < artifact_paths.size(); ++index)
            if (artifact_paths[index])
                loaded[index] = std::make_unique<TileAot>(route_labels[builtin_routes + index], artifact_paths[index], index == simple_cublas_slot, relu);
        return loaded;
    };
    if (inspect_only) {
        auto loaded = load_artifacts();
        if (std::none_of(loaded.begin(), loaded.end(), [](const auto& image) { return image != nullptr; }))
            return 64;
        constexpr std::array probes{shapes[1], shapes[0], cute_fixed_shape, shapes[2]};
        for (std::size_t index = 0; index < loaded.size(); ++index) {
            if (!loaded[index]) continue;
            loaded[index]->verify_host_contract(probes[index], index == cute_slot);
            if (relu && index != cute_slot) {
                for (const auto shape : shapes)
                    if (!loaded[index]->supports(aot_inspect_probe(shape), shape))
                        throw std::runtime_error(std::string(route_labels[builtin_routes + index]) +
                            " refused a required fused host inspect shape");
                if (artifact_paths[cute_slot] &&
                    !loaded[index]->supports(aot_inspect_probe(cute_fixed_shape), cute_fixed_shape))
                    throw std::runtime_error(std::string(route_labels[builtin_routes + index]) +
                        " refused the matched fixed fused host inspect shape");
                std::printf("PASS %s inspect for the full fused suite\n", route_labels[builtin_routes + index]);
            } else if (index == simple_cublas_slot) {
                for (const auto shape : shapes)
                    if (!loaded[index]->supports(aot_inspect_probe(shape), shape))
                        throw std::runtime_error("simple_cublas_aot refused a required host inspect shape");
                if (artifact_paths[cute_slot] &&
                    !loaded[index]->supports(aot_inspect_probe(cute_fixed_shape), cute_fixed_shape))
                    throw std::runtime_error("simple_cublas_aot refused the matched fixed host inspect shape");
                std::puts("PASS simple_cublas_aot inspect for the full matched suite");
            }
            loaded[index]->close_after_drain();
        }
        return 0;
    }
    cuda(cuInit(0), "initialize CUDA driver");
    CUdevice device{};
    cuda(cuDeviceGet(&device, 0), "select CUDA device 0");
    char name[128]{};
    CUuuid uuid{};
    int major = 0, minor = 0, driver = 0, cublas_version = 0;
    cuda(cuDeviceGetName(name, sizeof(name), device), "device name");
    cuda(cuDeviceGetUuid(&uuid, device), "device UUID");
    cuda(cuDeviceGetAttribute(&major, CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR, device), "device major");
    cuda(cuDeviceGetAttribute(&minor, CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MINOR, device), "device minor");
    if (major != 12 || minor != 1 || std::strstr(name, "GB10") == nullptr)
        throw std::runtime_error(std::string("requires a GB10 SM 12.1 device; selected ") + name);
    std::string device_uuid = "GPU-";
    for (std::size_t index = 0; index < sizeof(uuid.bytes); ++index) {
        if (index == 4 || index == 6 || index == 8 || index == 10) device_uuid += "-";
        char hex[3]{};
        std::snprintf(hex, sizeof(hex), "%02x", static_cast<unsigned>(static_cast<unsigned char>(uuid.bytes[index])));
        device_uuid += hex;
    }
    if (const char* expected_uuid = std::getenv("SIMPLE_TILE_PERF_EXPECTED_UUID");
        expected_uuid && device_uuid != expected_uuid)
        throw std::runtime_error("CUDA selected " + device_uuid + " instead of " + expected_uuid);
    CUcontext context{};
    CUstream stream{};
    CUmodule module{}, retained_module{};
    SimpleTileKernels kernels;
    cublasHandle_t handle{};
    CUdeviceptr workspace{};
    constexpr std::size_t workspace_bytes = 32u * 1024u * 1024u;
    std::printf("# selected_device=%s sm=%d.%d context=%s uuid=%s\n", name, major, minor,
                primary_context ? "primary" : "cuCtxCreate_v2", device_uuid.c_str());
    std::fflush(stdout);
    if (primary_context) {
        cuda(cuDevicePrimaryCtxRetain(&context, device), "retain CUDA primary context");
        cuda(cuCtxSetCurrent(context), "make CUDA primary context current");
    } else {
        cuda(cuCtxCreate_v2(&context, 0, device), "create isolated CUDA context v2");
    }
    CUdevice context_device{};
    cuda(cuCtxGetDevice(&context_device), "identify admitted CUDA context");
    if (context_device != device) throw std::runtime_error("context device changed");
    auto close_context = [&] {
        if (primary_context) {
            cuda(cuCtxSetCurrent(nullptr), "clear CUDA primary context");
            cuda(cuDevicePrimaryCtxRelease(device), "release CUDA primary context");
        } else {
            cuda(cuCtxDestroy(context), "destroy CUDA context");
        }
    };
    if (context_only) {
        close_context();
        std::puts("PASS selected GB10 CUDA context");
        return 0;
    }
    cuda(cuStreamCreate(&stream, CU_STREAM_NON_BLOCKING), "create explicit stream");
    cute_tensorop::Kernel cute_large;
    if (cute_tensorop_cubin && !witness_only) {
        cuda(cute_large.prepare(cute_tensorop_cubin, context, stream), "prepare pinned CuTe TensorOp");
        std::printf("# artifact_route=%s abi=driver_v1 shape=1024x1024x1024 grid=64x1x1 block=128x1x1 shared=65536\n",
                    route_labels[cute_tensorop_route]);
    }
    cuda(cuModuleLoad(&module, argv[1]), "load exact Simple PTX");
    cuda(cuModuleGetFunction(&kernels.generic, module, "processing_tile_gemm"), "resolve Simple GEMM");
    cuda(cuModuleGetFunction(&kernels.outer_product, module, "processing_tile_gemm_outer_product_f16"),
         "resolve Simple K=1 outer product");
    cuda(cuModuleLoad(&retained_module, retained_ptx), "load exact retained release Simple PTX");
    cuda(cuModuleGetFunction(&kernels.retained, retained_module, relu ? retained_relu_entry : retained_entry),
         "resolve retained release 5x3x1 epilogue entry");
    verify_simple_entry(kernels.generic, "processing_tile_gemm", 10);
    verify_simple_entry(kernels.outer_product, "processing_tile_gemm_outer_product_f16", 10);
    verify_simple_entry(kernels.retained, relu ? retained_relu_entry : retained_entry, 3);
    blas(cublasCreate(&handle), "create cuBLAS handle");
    blas(cublasSetStream(handle, stream), "set common stream");
    if (!relu) {
        cuda(cuMemAlloc(&workspace, workspace_bytes), "allocate fixed cuBLAS workspace");
        blas(cublasSetWorkspace(handle, const_cast<void*>(device_ptr(workspace)), workspace_bytes), "set workspace");
    }
    cuda(cuDriverGetVersion(&driver), "CUDA driver version");
    blas(cublasGetVersion(handle, &cublas_version), "cuBLAS version");

    std::printf("# device=%s sm=%d.%d cuda_driver=%d cublas=%d workspace_bytes=%zu uuid=",
                name, major, minor, driver, cublas_version, relu ? 0 : workspace_bytes);
    for (unsigned char byte : uuid.bytes) std::printf("%02x", static_cast<unsigned>(byte));
    std::puts(witness_only ? "\n# prepared_dso_witness=untimed" :
        "\n# device_timing=in_graph_external_cuda_events");
    std::printf("# timing_plan=paired_ab_ba launches_per_sample=%d nominal_cuda_event_resolution_us=%.1f "
                "nominal_resolution_per_gemm_us=%.6f\n", gemms_per_graph, nominal_event_resolution_us,
                nominal_event_resolution_us / gemms_per_graph);
    std::puts(relu ? "# operation=fused_relu_dense_f16_f16_f32_gemm" :
                    "# operation=plain_dense_f16_f16_f32_gemm");
    std::puts("# device-resident same packed operands and reused output, CPU oracle required");
    std::puts("m,n,k,route,launches_per_sample,samples,device_median_us,device_min_us,device_max_us,device_gflops,host_graph_submit_median_us,correct,oracle_hash");
    std::fflush(stdout);
    auto artifacts = load_artifacts();
    for (std::size_t index = 0; index < artifacts.size(); ++index)
        if (artifacts[index]) std::printf("# artifact_route=%s exports=SIMPLE_TILE_AOT_1.0\n",
                                          route_labels[builtin_routes + index]);
    const auto contract = relu || artifacts[simple_cublas_slot] ? InputContract::PositiveIntegers : InputContract::PositiveQuarters;
    std::printf("# input_contract=%s\n",
        relu ? "signed_mixed_k_integral_exact" :
        contract == InputContract::PositiveIntegers ? "positive_integral_exact" : "positive_quarters_exact");
    const int samples = witness_only ? 0 : quick ? 5 : parity_samples;
    const auto measure = [&](Shape shape) {
        if (witness_only) shape.launches = 1;
        measure_shape(shape, samples, kernels, context, stream, handle, artifacts, contract,
            prepared_receipts || witness_only, witness_only, relu,
            cute_large.function() ? &cute_large : nullptr);
    };
    if (!relu || artifacts[cute_slot]) measure(cute_fixed_shape);
    for (std::size_t index = 0; index < shapes.size(); ++index)
        if (!quick || index < 4) measure(shapes[index]);
    for (const auto& image : artifacts)
        if (image) image->close_after_drain();
    cuda(cute_large.close_after_drain(), "retire pinned CuTe TensorOp");
    blas(cublasDestroy(handle), "destroy cuBLAS handle");
    if (workspace != 0) cuda(cuMemFree(workspace), "free cuBLAS workspace");
    cuda(cuModuleUnload(retained_module), "unload retained release Simple PTX");
    cuda(cuModuleUnload(module), "unload Simple PTX");
    cuda(cuStreamDestroy(stream), "destroy stream");
    close_context();
    return 0;
} catch (const std::exception& error) {
    std::fprintf(stderr, "benchmark stopped: %s\n", error.what());
    return 1;
}
