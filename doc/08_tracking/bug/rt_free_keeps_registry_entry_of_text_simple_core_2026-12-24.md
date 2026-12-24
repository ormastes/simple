# Simple runtime: `rt_free` on a text leaves its registry entry, the scope end frees it again

**Status:** OPEN (P2)

Only programs linked with `--runtime-bundle=simple-core` (and the planned Stage 4
program) use this runtime. The C runtime had the same fault
(`rt_free_keeps_registry_entry_of_text_c_2026-12-24`).

`raw_release_claimed` in `src/runtime/simple_core/core_memory.spl` frees the block
and removes only the raw-block records. The text registry in `core_string.spl`
keeps the address; `string_reclaim_transient` at the end of the scope finds it,
reads the freed header and calls `free` again.

Measured on 2026-12-24 on Linux aarch64, archive built by
`scripts/check/check-simple-core-runtime-smoke.shs` (LLVM backend):
`simple runtime: freed 1 time(s) by rt_free, 2 in all`, exit 1. The probe counts
the calls of `free` for one address and does not pass them on, so it does not crash.

```c
/* Simple runtime: is a text of the running scope freed twice after rt_free? */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
extern int64_t rt_string_new(const uint8_t*, uint64_t);
extern void rt_free(void*);
extern int8_t rt_transient_array_scope_begin(void), rt_transient_array_scope_end(void);
int64_t spl_f64_to_bits(double v) { int64_t b; memcpy(&b, &v, 8); return b; }
double spl_bits_to_f64(int64_t b) { double v; memcpy(&v, &b, 8); return v; }
void __real_free(void*);
static void* watched; static int frees;
void __wrap_free(void* p) { if (p && p == watched) { frees++; return; } __real_free(p); }
int main(void) {
    char b[200]; memset(b, 'x', 200);
    rt_transient_array_scope_begin();
    watched = (void*)((uintptr_t)rt_string_new((uint8_t*)b, 200) & ~(uintptr_t)7);
    rt_free(watched);
    int early = frees;
    rt_transient_array_scope_end();
    printf("simple runtime: freed %d time(s) by rt_free, %d in all\n", early, frees);
    return frees != 1;
}
```

```
clang -O1 -w probe.c libsimple_runtime.a -Wl,--wrap=free -lm -lpthread -ldl -o probe && ./probe
```

Repair: `rt_free` and `rt_realloc` remove the text record too, as
`spl_object_entry_forget_v1` does in `src/runtime/runtime_native.c`.
`rt_realloc` and the other object kinds were not measured here.
