#include "strict-aot/simple_cute_tile.h"
#include <type_traits>

static_assert(sizeof(simple_cute_tile_Kernel_Module_t) == sizeof(void *));
static_assert(sizeof(simple_cute_tile_Tensor_a_t) == sizeof(void *));
static_assert(sizeof(simple_cute_tile_Tensor_b_t) == sizeof(void *));
static_assert(sizeof(simple_cute_tile_Tensor_c_t) == sizeof(void *));
using Expected = int32_t (*)(simple_cute_tile_Kernel_Module_t *, simple_cute_tile_Tensor_a_t *,
    simple_cute_tile_Tensor_b_t *, simple_cute_tile_Tensor_c_t *, cudaStream_t);
static_assert(std::is_same_v<decltype(&cute_dsl_simple_cute_tile_wrapper), Expected>);
