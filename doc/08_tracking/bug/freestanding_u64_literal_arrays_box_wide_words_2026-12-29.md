# SimpleOS and bare-metal builds box wide `[u64]` words, and a wipe does not clear the box

- **Status:** open. Fix (a) is in the source for 64-bit SimpleOS (2026-12-30) and needs a compiler deploy. Bare metal and
  32-bit SimpleOS are not fixed. Steps 3 (real SimpleOS link), 4 (guest and board) and 5 below are not done.
- **Severity:** P1 for a SimpleOS process that hashes or signs with a secret (`std.common.crypto` SHA-512, Ed25519, PBKDF2)
- **Found:** 2026-12-29, rc-1.0.0-rc.87 linux-x86_64 (`simple-runtime` sha256 `55e1303c…bd55c`), sources at `cd57d751b6f`
- **Follows:** [native_sha512_boxes_secret_words_unwiped_2026-12-29.md](native_sha512_boxes_secret_words_unwiped_2026-12-29.md),
  whose fix relies on a `[u64]` literal being packed. That holds on hosted targets only.

## What was measured

Probe: a `[u64]` literal, four stores of words of 2^60 or more that are computed at run time, reads, then a loop that
stores `0u64` in every slot (`mut` parameter). Built with `native-build --emit-object --release --backend llvm --target <t>`.

| Target | Literal | Element store | Element read |
|---|---|---|---|
| `x86_64-unknown-linux-gnu` | `rt_array_new_with_cap_u64`, `rt_typed_words_u64_push` | `rt_typed_words_u64_set` | `rt_typed_words_u64_at` |
| `x86_64-unknown-simpleos`, `x86_64-unknown-none`, `aarch64-unknown-none`, `riscv64-unknown-none`, `riscv32-unknown-none` | `rt_value_int_wide` for each element, `rt_array_new`, `rt_array_push` | `rt_value_int_wide`, then `rt_array_set` | `rt_typed_words_u64_at` |

The objects come from the pure-Simple lowering, not the seed's: the build log carries `mir_setup:provider_feed`, a
string found only in `src/compiler/80.driver`, and the rc.87 binary contains `packed_f64_lane_target_v1`.

`wasm32-unknown-unknown` did not build (`BACKEND_PLUGIN_TARGET: wasm32` rejected), so wasm is **not measured**.

The disassembly shows the wipe as `rt_value_int_wide(0)` and `rt_array_set`: it replaces the slot and never touches the
value the slot pointed to.

aarch64 and riscv64 SimpleOS programs link `src/runtime/runtime_native.c`: `scripts/os/simpleos-sysroot-aarch64.shs`
and `simpleos-sysroot-riscv64.shs` compile it into `libsimple_runtime_native.a`. For x86_64,
`simpleos-native-build.shs` merges that archive into `libsimple_runtime.a` when it exists; what builds it there was
not found. The other candidate, `src/runtime/simple_core/core_values.spl`, boxes too (`calloc(1, 16)`).
In `runtime_native.c`, `rt_value_int_wide` puts a value outside 61 signed bits in a 16-byte `malloc` block and
registers it as immortal. `rt_array_set` stores the new word over the handle and releases nothing. The box refcount
(`rt_num_box_rc_release`) is used by dict replacement and `rt_array_free_deep_numbers`, not by an array store.

Run: both objects of the probe were linked on Linux with that same `runtime_native.c` (clang 23.1.6, flags of
`scripts/check/check-runtime-hotpath-selfchecks.shs`, not the sysroot's `RT_CFLAGS`). After the wipe the process waits, and its writable memory
outside the stack is searched for the four words:

| Object | Each of the 4 words found |
|---|---|
| hosted lowering | 0 times |
| SimpleOS lowering | 1 time, each directly after the box header `31 54 4e 49 00 00 00 00` (`RT_VALUE_HEAP_INT`, scope 0) |

This is the SimpleOS lowering on a hosted build of the runtime. Nothing was run on SimpleOS, in QEMU or on a board.

## Bare-metal kernels (source reading only, not run)

Their runtimes are under `src/os` and `examples/09_embedded/simple_os`, both frozen here and owned by `simple-os`.
They differ:

- A separate box for a wide word: riscv64 `rv64_value_abi.inc.h` (`rv_alloc`), arm64 `baremetal_stubs.c` (`malloc`),
  x86_64 `rt_extras.c` (`simpleos_wide_int`; its allocator was not read). Only the constructors were read. Whether
  their `rt_array_set` clears an old box was not checked; the compiled wipe does not ask for it.
- No box, the word is cut to 61 bits: x86_32 `baremetal_stubs.c` (`rt_value_int_wide` is `ENCODE_INT`). That leaves
  no residue, but a full 64-bit word is stored wrongly, so SHA-512 over such an array cannot be right there. Not run;
  it needs its own record in `simple-os` if a kernel uses `std.common.crypto.sha512` this way.
- No `rt_value_int_wide` found: aarch64 `freestanding_runtime.c`, `src/os/kernel/arch/riscv64/boot/freestanding_runtime.c`
  (which also lacks `rt_typed_words_u64_at`), and the rv32/arm32 runtimes under `src/os`. Their `rt_value_u64` cuts to
  61 bits, but this lowering does not call it. What the import resolves to there was not established; a missing
  runtime function can become a stub that answers nil.

## Fixes compared

**(a) Pack `[u64]` on 64-bit SimpleOS — chosen.** `packed_f64_lane_target_v1()`
(`src/compiler/50.mir/_MirLoweringExpr/method_calls_array_ops_v1.spl:95`) refuses `simpleos` because "freestanding C
runtimes do not define the providers". For 64-bit SimpleOS that is not so: `runtime_native.c` and
`src/runtime/simple_core/core_array_ops.spl` / `core_array.spl` define `rt_array_new_with_cap_u64`,
`rt_array_new_with_cap_f64`, `rt_typed_words_u64_{at,set,push}`, `rt_typed_f64_{at,set}` and `rt_bytes_u8_at`. The
one `__simpleos__` condition in that part of `runtime_native.c` (line 15396) only makes the array owners weak. Edit: let the gate answer true for `target_os == "simpleos"` with arch `x86_64`, `aarch64`,
`arm64` or `riscv64`, the same list as `freestanding_byte_copy_fn_v1` below it. The gate also switches the `[f64]`
and `[u8]` lanes (about 20 call sites), so all three change together. The LLVM backend declares the packed functions without a target condition
(`src/compiler/70.backend/backend/llvm_backend.spl:488`); the other backends were not checked. The seed has its own
lowering (`src/compiler_rust/compiler/src/mir/lower/lowering_expr_collection.rs`, switch `target_lowering_abi` in
`mod.rs:134`). It was not analysed: these objects did not come from it, and the seed is for bootstrap only. Bare-metal and 32-bit SimpleOS stay off until their runtimes have the providers (`simple-os`).

**(b) Runtime only: clear a box when its slot is overwritten — rejected.** `rt_array_set` does not know whether the
old handle is held elsewhere: `rt_array_copy` copies the slot words and shares the boxes
(`core_array_retain_num_boxes`), and `rt_array_get` hands the handle out. Clearing would corrupt the other holder.
Finding out costs a registry probe on every store, which is the cost `rt_typed_words_hot_path_selfcheck.c` was
written to remove. "Clear on free" does nothing: the boxes are never freed.

**(c) Keep secret words in `[u8]` or 32-bit halves in the library — fallback.** Works with today's compilers on every
target (values below 2^60 are never boxed; `ed25519` limbs already rely on this) but slows hosted SHA-512 and belongs
to the owner of `src/lib/common/crypto/**`. Worth doing only if (a) cannot ship, or for the bare-metal kernels.

## How to verify (a)

1. Deploy a compiler with the gate change. Build the probe for `x86_64-unknown-simpleos` with `--emit-object`:
   `llvm-nm` must show `rt_array_new_with_cap_u64` and `rt_typed_words_u64_set`, and no `rt_value_int_wide`.
2. Link that object with `runtime_native.c` on Linux as above and scan: each word 0 times. The old object is the red
   control (1 time each).
3. Link a real SimpleOS program (`scripts/os/simpleos-native-build.shs`, all three 64-bit sysroots) and check there
   is no undefined `rt_typed_*` / `rt_array_new_with_cap_*`: a missing runtime function becomes a stub that answers nil.
4. Run the SHA-512 and Ed25519 known answers in a SimpleOS guest under real firmware and, per the board rule, on a
   board; `[f64]` and `[u8]` users (font rasterizer, byte buffers) must still be right, since their lanes switch too.
5. Compare speed and binary size of a SimpleOS build before and after.

### Result of steps 1 and 2 (2026-12-30, x86_64)

- The object imports `rt_array_new_with_cap_u64` and `rt_typed_words_u64_{at,push,set}` and no box function.
- Linked with `runtime_native.c` on Linux and run: each of the 4 words is found 0 times. The object of the compiler
  before the change: 1 time each.
- The same program appends, stores, concatenates, copies and sums `[f64]`, `[u8]` and `[u64]`; the sums are right.
- `runtime_native.c` compiled with the SimpleOS defines for x86_64, aarch64 and riscv64 defines the packed functions
  in all three objects. `rt_array_lookup_f64` is only in `simple_core`, and is only called with that bundle.

## Probe

```
extern fn rt_sleep_secs(seconds: i64)

fn wipe(mut a: [u64]):
    var i = 0
    while i < a.len():
        a[i] = 0u64
        i = i + 1

fn work(rounds: i64) -> u64:
    var a: [u64] = [1u64, 2u64, 3u64, 4u64]
    var x = 0x0123456789ABCDEFu64
    var acc = 0u64
    var i = 0
    while i < rounds:
        var k = 0
        while k < 4:
            x = x ^ (x << 13)
            x = x ^ (x >> 7)
            x = x ^ (x << 17)
            a[k] = x
            acc = acc ^ (a[k] >> 60)
            k = k + 1
        i = i + 1
    wipe(a)
    acc

fn main():
    val acc = work(1)
    print "ready acc={acc}"
    rt_sleep_secs(60)
```

Words: `3f2800d6569e01b4`, `606f949a3cebd0b7`, `c69bba40dddccad6`, `bdc162a6bf8906c3`; the program prints `acc=2`.
The harness is `#include "runtime_native.c"` plus a `main` that calls `__simple_main`, linked with
`runtime_legacy_core.c` and `runtime_core_intrinsics.c`.
