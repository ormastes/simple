#include <stdint.h>

// Input words use SelectionTile presence ABI V2, least-significant bit first.
extern "C" __global__ void processing_scan_presence_v2(
    const uint32_t* keys, const uint32_t* presence, uint32_t* matched,
    uint64_t version_rows, uint32_t minimum, uint32_t maximum) {
    const uint32_t rows = static_cast<uint32_t>(version_rows);
    const uint32_t row = blockIdx.x * blockDim.x + threadIdx.x;
    if (row >= rows || rows > 65536) {
        return;
    }

    uint32_t selected = 0;
    if ((version_rows >> 32) == 2 && minimum <= maximum &&
        ((presence[row >> 5] >> (row & 31)) & 1u) != 0) {
        const uint32_t key = keys[row];
        selected = static_cast<uint32_t>(minimum <= key && key <= maximum);
    }
    matched[row] = selected;
}
