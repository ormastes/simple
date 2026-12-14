/* rt_enum_register_renderer: the write-once render-function table that lets
 * rt_to_string print a user enum's variant WITH its payload (TODO 1007).
 * Build (from the repo root; same units and flags as check_enum_mixed_owner.shs):
 *   F="-std=c11 -O1 -ffunction-sections -fdata-sections -DSIMPLE_RUNTIME_MEMORY_OWNER=1 -Isrc/runtime"
 *   for u in runtime runtime_native; do clang $F -c src/runtime/$u.c -o $OUT/$u.o; done
 *   for u in runtime_memory runtime_memtrack; do clang $F -D_GNU_SOURCE -c src/runtime/$u.c -o $OUT/$u.o; done
 *   clang $F -D_GNU_SOURCE -c src/runtime/test/enum_renderer_selfcheck.c -o $OUT/t.o
 *   clang -Wl,--gc-sections -Wl,--allow-multiple-definition $OUT/t.o $OUT/runtime.o \
 *     $OUT/runtime_native.o $OUT/runtime_memory.o $OUT/runtime_memtrack.o -lm -lpthread -ldl -o $OUT/selfcheck
 *   $OUT/selfcheck   # PASS enum_renderer_selfcheck checks=11
 */
#include "runtime.h"
#include <stdio.h>
#include <stdint.h>
#include <string.h>

/* Defined in runtime_native.c; not in runtime.h. */
void rt_enum_register_name(int32_t enum_id, int32_t discriminant, const uint8_t* name, int64_t len, int64_t arity);

static unsigned checks;
#define CHECK(label, expression) do { \
    ++checks; \
    if (!(expression)) { fprintf(stderr, "FAIL %s check=%u\n", label, checks); return 1; } \
} while (0)

static int text_is(int64_t value, const char* want) {
    int64_t len = rt_string_len(value);
    const char* data = (const char*)rt_string_data(value);
    return data && len == (int64_t)strlen(want) && memcmp(data, want, (size_t)len) == 0;
}

/* Stand-in for a compiler-generated `__enum_to_text_Shape_*`: discriminant 0
 * is `Circle(r)`, 1 is `Dot`. */
static int render_calls;
static int64_t render_shape(int64_t handle) {
    ++render_calls;
    if (rt_enum_discriminant(handle) == 1) return rt_string_new((const uint8_t*)"Shape::Dot", 10);
    int64_t sb = rt_string_builder_new();
    rt_string_builder_push(sb, rt_string_new((const uint8_t*)"Shape::Circle(", 14));
    rt_string_builder_push(sb, rt_to_string(rt_enum_payload(handle)));
    rt_string_builder_push(sb, rt_string_new((const uint8_t*)")", 1));
    return rt_string_builder_finish(sb);
}

static int64_t render_other(int64_t handle) {
    (void)handle;
    return rt_string_new((const uint8_t*)"WRONG", 5);
}

/* A renderer that answers a non-text word must fall back, never print it. */
static int64_t render_not_text(int64_t handle) {
    (void)handle;
    return 0;
}

int main(void) {
    const int32_t shape = 731001;
    const int64_t circle = rt_enum_new(shape, 0, rt_value_int(2));
    const int64_t dot = rt_enum_new(shape, 1, rt_value_nil());

    /* Unregistered: the opaque fallback, the renderer table is not consulted. */
    CHECK("unregistered is not a variant", !text_is(rt_to_string(dot), "Shape::Dot"));

    rt_enum_register_renderer(shape, render_shape);
    CHECK("payload variant", text_is(rt_to_string(circle), "Shape::Circle(2)"));
    CHECK("unit variant", text_is(rt_to_string(dot), "Shape::Dot"));
    CHECK("renderer called", render_calls == 2);
    /* The `any` sink (rt_value_to_string) reaches the same table. */
    CHECK("any sink", text_is(rt_value_to_string(circle), "Shape::Circle(2)"));

    /* Write-once: a second registration for the same id never replaces it. */
    rt_enum_register_renderer(shape, render_other);
    CHECK("first registration wins", text_is(rt_to_string(dot), "Shape::Dot"));

    /* Null is ignored. */
    rt_enum_register_renderer(731002, NULL);
    CHECK("null renderer ignored", !text_is(rt_to_string(rt_enum_new(731002, 0, rt_value_nil())), "WRONG"));

    /* A renderer only answers its own id. */
    rt_enum_register_renderer(731003, render_other);
    CHECK("other id unaffected", text_is(rt_to_string(circle), "Shape::Circle(2)"));

    /* Inside a collection: the element renders through the table. */
    SplArray* xs = rt_array_new(2);
    rt_array_push(xs, circle);
    rt_array_push(xs, dot);
    CHECK("array of enum", text_is(rt_to_string((int64_t)(uintptr_t)xs), "[Shape::Circle(2), Shape::Dot]"));

    /* A non-text render result falls back to the registered name. */
    rt_enum_register_renderer(731004, render_not_text);
    rt_enum_register_name(731004, 0, (const uint8_t*)"Mark::On", 8, 0);
    CHECK("non-text result falls back", text_is(rt_to_string(rt_enum_new(731004, 0, rt_value_nil())), "Mark::On"));

    /* Option / Result keep their reserved-id formatting. */
    CHECK("option untouched", text_is(rt_to_string(rt_enum_new(1, 1, rt_value_nil())), "Option::None"));

    printf("PASS enum_renderer_selfcheck checks=%u\n", checks);
    return 0;
}
