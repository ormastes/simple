// The pinned TileLang tool emits both modes with the same entry name.
// Compile in one translation unit so the generated support headers are shared.
#define ordered_tile_kernel tilelang_ordered_plain_kernel
#include "generated_tile_plain.cu"
#undef ordered_tile_kernel
#include "generated_tile_relu.cu"
