#include "cuda_tile_row_prefix_max_f16_word_state.h"

#include <bit>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <random>
#include <stdexcept>
#include <string_view>
#include <vector>

#ifdef SIMPLE_PREFIX_MAX_CUDA_DRIVER
#include <cuda.h>
#endif

namespace {
using namespace simple_cuda_tile_row_prefix;
using simple_cuda_tile_row_prefix_max::prefix_extreme_row;
enum class Kind { Sum, Max, Min };
constexpr uint32_t poison = 0x7fc0deadu;
constexpr uint32_t canary = 0x5f128a4bu;

void require(bool good, const char* reason) {
    if (!good) throw std::runtime_error(reason);
}

#ifdef SIMPLE_PREFIX_MAX_CUDA_DRIVER
void check(CUresult code) {
    if (code == CUDA_SUCCESS) return;
    const char* name = nullptr;
    cuGetErrorName(code, &name);
    throw std::runtime_error(name != nullptr ? name : "CUDA Driver API failed");
}

struct Device {
    CUdevice device;
    CUcontext context;
    CUmodule module;
    CUfunction kernel;
    bool uncertain = false;

    explicit Device(const char* image, Kind kind) {
        check(cuInit(0));
        check(cuDeviceGet(&device, 0));
        if (const char* expected = std::getenv("SIMPLE_PREFIX_EXPECTED_UUID")) {
            int visible{};
            check(cuDeviceGetCount(&visible));
            require(visible == 1, "select exactly one CUDA device");
            CUuuid uuid{};
            check(cuDeviceGetUuid(&uuid, device));
            std::string selected = "GPU-";
            for (size_t i = 0; i < sizeof(uuid.bytes); ++i) {
                if (i == 4 || i == 6 || i == 8 || i == 10) selected += "-";
                char hex[3]{};
                std::snprintf(hex, sizeof(hex), "%02x",
                    static_cast<unsigned>(static_cast<unsigned char>(uuid.bytes[i])));
                selected += hex;
            }
            require(selected == expected, "CUDA device missed explicit UUID");
            std::printf("CUDA UUID %s\n", selected.c_str());
        }
        check(cuDevicePrimaryCtxRetain(&context, device));
        check(cuCtxSetCurrent(context));
        check(cuModuleLoad(&module, image));
        const char* entry = kind == Kind::Sum ? "tile_row_prefix_f16_v1" :
            kind == Kind::Max ? "tile_row_prefix_max_f16_v1" : "tile_row_prefix_min_f16_v1";
        check(cuModuleGetFunction(&kernel, module, entry));
        char name[128];
        check(cuDeviceGetName(name, sizeof(name), device));
        std::printf("CUDA device %s\n", name);
    }

    ~Device() {
        // Failed launch/sync can leave submitted work live. Process teardown
        // owns recovery in that case; never unload or free under uncertainty.
        if (uncertain) return;
        cuModuleUnload(module);
        cuCtxSetCurrent(nullptr);
        cuDevicePrimaryCtxRelease(device);
    }

    void run(std::vector<uint32_t>& words, layout abi, uint32_t groups, uint32_t width) {
        CUdeviceptr storage;
        const auto bytes = words.size() * sizeof(uint32_t);
        check(cuMemAlloc(&storage, bytes));
        check(cuMemcpyHtoD(storage, words.data(), bytes));
        CUdeviceptr payload = storage + sizeof(uint32_t);
        void* args[]{&payload, &abi.rows, &abi.cols, &abi.valid_rows, &abi.valid_cols,
            &abi.flags, &abi.packed_words, &abi.output_offset};
        uncertain = true;
        check(cuLaunchKernel(kernel, groups, 1, 1, width, 1, 1, 0, nullptr, args, nullptr));
        check(cuCtxSynchronize());
        uncertain = false;
        check(cuMemcpyDtoH(words.data(), storage, bytes));
        check(cuMemFree(storage));
    }
};
#else
struct Device {
    Kind kind;
    explicit Device(const char*, Kind operation) : kind(operation) {}
    void run(std::vector<uint32_t>& words, layout abi, uint32_t groups, uint32_t width) {
        if (!valid_layout(abi) || groups != (abi.rows + lanes - 1) / lanes || width != lanes) return;
        for (uint32_t row = 0; row < abi.rows; ++row) {
            auto* payload = words.data() + 1;
            if (kind == Kind::Sum) prefix_row(payload, abi, row);
            else if (kind == Kind::Max) prefix_extreme_row<false>(payload, abi, row);
            else prefix_extreme_row<true>(payload, abi, row);
        }
    }
};
#endif

layout describe(uint32_t rows, uint32_t cols, uint32_t vr, uint32_t vc, bool masked, bool segmented = false) {
    const uint32_t valid = vr * vc;
    const uint32_t half = (valid + 1) / 2;
    const uint32_t flags = (masked ? 1u : 0u) | (segmented ? 4u : 0u);
    return {rows, cols, vr, vc, flags, half, half + (masked + segmented) * ((valid + 31) / 32)};
}

void compare(Device& device, Kind kind, layout abi, const std::vector<uint16_t>& half,
             const std::vector<bool>& mask = {}, const std::vector<bool>& starts = {}) {
    require(valid_layout(abi), "invalid test layout");
    require(half.size() == abi.valid_rows * abi.valid_cols, "invalid compact half extent");
    require((abi.flags & 1u) ? mask.size() == half.size() : mask.empty(), "invalid compact mask extent");
    require((abi.flags & 4u) ? starts.size() == half.size() : starts.empty(), "invalid compact start extent");
    std::vector<uint32_t> buffer(abi.output_offset + abi.rows * abi.cols + 2, poison);
    buffer.front() = buffer.back() = canary;
    auto* input = buffer.data() + 1;
    for (size_t index = 0; index < half.size(); index += 2) {
        const uint16_t high = index + 1 < half.size() ? half[index + 1] : uint16_t{0x7e55};
        input[index / 2] = half[index] | (uint32_t{high} << 16);
    }
    for (uint32_t word = abi.packed_words; word < abi.output_offset; ++word) input[word] = 0;
    for (uint32_t index = 0; index < mask.size(); ++index)
        if (mask[index]) input[abi.packed_words + index / 32] |= 1u << (index % 32);
    const uint32_t start_base = abi.packed_words + static_cast<uint32_t>((mask.size() + 31) / 32);
    for (uint32_t index = 0; index < starts.size(); ++index)
        if (starts[index]) input[start_base + index / 32] |= 1u << (index % 32);
    auto expected = buffer;
    for (uint32_t row = 0; row < abi.rows; ++row) {
        bool present = false;
        float best = 0.0f;
        for (uint32_t col = 0; col < abi.cols; ++col) {
            const uint32_t index = row * abi.valid_cols + col;
            uint32_t word = absent;
            if (row < abi.valid_rows && col < abi.valid_cols) {
                if (!starts.empty() && starts[index]) present = false;
                if (mask.empty() || mask[index]) {
                    const float next = static_cast<float>(std::bit_cast<_Float16>(half[index]));
                    if (!present || std::isnan(next)) {
                        best = next;
                    } else if (kind == Kind::Sum) {
                        const volatile float rounded = best + next;
                        best = rounded;
                    } else if ((kind == Kind::Max && next > best) || (kind == Kind::Min && next < best)) {
                        best = next;
                    }
                    present = true;
                    word = std::isnan(best) ? 0x7fc00000u : std::bit_cast<uint32_t>(best);
                }
            }
            expected[1 + abi.output_offset + row * abi.cols + col] = word;
        }
    }
    device.run(buffer, abi, (abi.rows + lanes - 1) / lanes, lanes);
    require(buffer == expected, "wrong prefix words, poison, or red-zone write");
}

void negative(Device& device) {
    const layout good = describe(3, 5, 2, 3, true);
    std::vector<uint32_t> packet(good.output_offset + good.rows * good.cols + 2, poison);
    auto check_no_write = [&](layout abi, uint32_t blocks, uint32_t width) {
        const auto original = packet;
        device.run(packet, abi, blocks, width);
        require(packet == original, "invalid envelope wrote into poison");
    };
    auto bad = good;
    bad.flags = 2;
    check_no_write(bad, 1, lanes);
    bad = good;
    ++bad.output_offset;
    check_no_write(bad, 1, lanes);
    bad = good;
    ++bad.packed_words;
    check_no_write(bad, 1, lanes);
    bad = good;
    bad.valid_cols = 6;
    check_no_write(bad, 1, lanes);
    check_no_write(good, 2, lanes);
    check_no_write(good, 1, 32);
    require(!valid_layout(describe(0, 1, 0, 0, false)), "zero area is host NoWork");
    require(!valid_layout(describe(1, 0, 0, 0, false)), "zero width is host NoWork");
    require(!valid_layout(describe(65536, 256, 1, 1, true)), "combined word bound ignored");
    require(valid_layout(describe(65536, 256, 0, 0, false)), "exact word cap refused");
    require(!valid_layout(describe(65536, 256, 1, 1, true, true)), "segment bitmap word cap ignored");
    bad = good;
    bad.flags |= 4;
    check_no_write(bad, 1, lanes);
    bad = good;
    bad.flags |= 8;
    check_no_write(bad, 1, lanes);
}

void qualify(Device& device, Kind kind) {
    negative(device);
    std::vector<uint16_t> all(65536);
    for (size_t index = 0; index < all.size(); ++index) all[index] = static_cast<uint16_t>(index);
    compare(device, kind, describe(65536, 1, 65536, 1, false), all);
    compare(device, kind, describe(129, 7, 0, 4, true), {});
    compare(device, kind, describe(129, 7, 0, 4, true, true), {});
    const std::vector<uint16_t> edges{0x7e55, 0x3c00, 0xfc01, 0x8000, 0x0000, 0xc000,
        0x3c00, 0x4000, 0x4400, 0x7c00, 0xfc00, 0x4800};
    const std::vector<bool> starts{true, false, true, false, false, true, false, false, true, false, false, true};
    compare(device, kind, describe(3, 7, 2, 6, true, true), edges,
        {true, true, false, true, true, true, true, true, true, true, true, true}, starts);
    compare(device, kind, describe(3, 7, 2, 6, false, true), edges, {}, starts);
    compare(device, kind, describe(4, 9, 2, 5, true), {0x8000, 0, 0x0001, 0x7e31, 0x7c00,
        0, 0x8000, 0xfc00, 0x7c00, 0xfc07}, {true, true, false, true, true, true, true, true, true, false});
    std::mt19937 random(20261130);
    for (uint32_t round = 0; round < 32; ++round) {
        const uint32_t rows = 129 + round % 3;
        const uint32_t valid_rows = 1 + round % 7;
        const uint32_t valid_cols = 17 + round;
        std::vector<uint16_t> half(valid_rows * valid_cols);
        std::vector<bool> mask(half.size()), resets(half.size());
        for (size_t i = 0; i < half.size(); ++i) {
            half[i] = static_cast<uint16_t>(random());
            mask[i] = round != 0 && ((random() & 7u) > 1);
            resets[i] = i % 31 == 0 || (random() % 7 == 0);
        }
        compare(device, kind, describe(rows, valid_cols + 1, valid_rows, valid_cols, true), half, mask);
        compare(device, kind, describe(rows, valid_cols + 1, valid_rows, valid_cols, true, true), half, mask, resets);
    }
    const char* name = kind == Kind::Sum ? "Sum" : kind == Kind::Max ? "Maximum" : "Minimum";
    std::printf("PASS ordered prefix %s, all binary16 seeds, masks, segments, and poison guards\n", name);
}
}

int main(int argc, char** argv) try {
#ifdef SIMPLE_PREFIX_MAX_CUDA_DRIVER
    require(argc == 2 || argc == 3, "pass exact PTX or cubin and optional sum|max|min");
    const std::string_view mode = argc == 3 ? argv[2] : "max";
    require(mode == "sum" || mode == "max" || mode == "min", "invalid mode");
    const auto kind = mode == "sum" ? Kind::Sum : mode == "max" ? Kind::Max : Kind::Min;
    Device device(argv[1], kind);
    qualify(device, kind);
#else
    require(argc == 1, "CPU oracle takes no arguments");
    (void)argv;
    for (const auto kind : {Kind::Sum, Kind::Max, Kind::Min}) {
        Device device(nullptr, kind);
        qualify(device, kind);
    }
#endif
    return 0;
} catch (const std::exception& error) {
    std::fprintf(stderr, "%s\n", error.what());
    return 1;
}
