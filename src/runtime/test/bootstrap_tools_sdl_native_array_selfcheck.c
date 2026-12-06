/* Actual native tagged-array route over the same SDL provider and raw oracle. */
#define SIMPLE_RUNTIME_NATIVE_ARRAY_OWNER 1
#include "../runtime_sdl2.c"

#define REQUIRE(check) do { if (!(check)) { fprintf(stderr, "SDL native array check failed at line %d: %s\n", __LINE__, #check); return 1; } } while (0)

int main(void) {
    if (!sdl2_load() && strncmp(g_sdl2_load_error, "SDL2 unavailable: none", 22) == 0) {
        fprintf(stderr, "SKIP: %s\n", g_sdl2_load_error);
        return 77;
    }
    REQUIRE(rt_sdl2_init() == 1);
    int64_t native = rt_sdl2_create_window("native", 2, 2);
    int64_t oracle = rt_sdl2_create_window("raw", 2, 2);
    REQUIRE(native && oracle);
    int64_t raw[] = {0x123456ff, 0xfedcba80, 0xff0000ff, 0x0000ffff};
    SplArray* array = rt_array_new(4);
    REQUIRE(array);
    for (int i = 0; i < 4; ++i) REQUIRE(rt_array_push(array, rt_value_int(raw[i])));
    REQUIRE(rt_sdl2_present_rgba(native, array, 2, 2));
    REQUIRE(spl_sdl2_present_rgba_i64_view(oracle, raw, 4, 2, 2));
    SDL_Surface* actual = SDL_GetWindowSurface(sdl2_window_get(native));
    SDL_Surface* expected = SDL_GetWindowSurface(sdl2_window_get(oracle));
    REQUIRE(actual && expected && actual->pixels && expected->pixels);
    REQUIRE(actual->w == 2 && actual->h == 2 && actual->pitch == expected->pitch);
    REQUIRE(memcmp(actual->pixels, expected->pixels, (size_t)actual->pitch * actual->h) == 0);
    REQUIRE(!rt_sdl2_present_rgba(native, array, 2, 3));
    REQUIRE(!rt_sdl2_present_rgba(native, NULL, 2, 2));
    REQUIRE(!rt_sdl2_present_rgba(native, array, INT64_MAX, 2));
    REQUIRE(rt_array_set(array, 2, rt_value_bool(true)));
    REQUIRE(!rt_sdl2_present_rgba(native, array, 2, 2));
    REQUIRE(memcmp(actual->pixels, expected->pixels, (size_t)actual->pitch * actual->h) == 0);
    REQUIRE(rt_array_set(array, 2, rt_value_int(raw[2])));
    uintptr_t stale_array = (uintptr_t)array;
    rt_array_free(array);
    REQUIRE(!rt_sdl2_present_rgba(native, (SplArray*)stale_array, 2, 2));
    REQUIRE(!rt_sdl2_present_rgba(native, (SplArray*)(uintptr_t)rt_value_int(9), 2, 2));
    array = rt_array_new_with_cap_u64(4);
    REQUIRE(array);
    for (int i = 0; i < 4; ++i) REQUIRE(rt_array_push(array, raw[i]));
    REQUIRE(rt_sdl2_present_rgba(native, array, 2, 2));
    REQUIRE(spl_sdl2_present_rgba_i64_view(oracle, raw, 4, 2, 2));
    REQUIRE(memcmp(actual->pixels, expected->pixels, (size_t)actual->pitch * actual->h) == 0);
    REQUIRE(rt_sdl2_destroy_window(native));
    REQUIRE(!rt_sdl2_present_rgba(native, array, 2, 2));
    rt_array_free(array);
    REQUIRE(rt_sdl2_destroy_window(oracle));
    REQUIRE(rt_sdl2_quit());
    puts("SDL native tagged array/raw pixel parity PASS");
    return 0;
}
