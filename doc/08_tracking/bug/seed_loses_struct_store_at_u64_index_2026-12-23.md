# Seed: `xs[i] = v` with a `u64` index stores nothing in a compiled program

**Status:** FIXED (verified on LLVM-enabled Rust seed 2026-12-26). **Severity:** P1 (silent loss of data)

## Symptom

`self.list[i] = Item(...)` with `i: u64` keeps the old element in a hosted
native program of the seed. No message. By reading, the interpreter and the
JIT are right. `val item = Item(...)` first does not help; an `i64` index does.
Seen first in the socket and port tables of simple-os, in hosted tests.

## Cause

`mir/lower/lowering_stmt.rs` boxes the index of the generic store
(`rt_index_set`). A `u64` went through `rt_value_u64`, which keeps a dict key
exact, but always makes a heap box in the C runtime. `rt_index_set` there took
only a tagged integer for a position and answered "not stored", and native code
does not look at that answer. The Rust runtime of the JIT decodes the box.

Measured with the seed of 2026-12-16 and the runtime of release 2d6841e1801, by
the fixture of the spec below: a struct is lost in all six forms of the index
expression, and so are class, enum, optional, tuple, array, bool and `i32`
elements (each tried in one form). A `[u64]`
loses a plain literal (`words[i] = 10`): `u32`, `u64` and `text` arrays take
their own path, with a plain number as index, only when the value has exactly the
element type. `u8` and `f64` arrays always do (read). On the reading side, `s[i]`
on a text gave nothing; reads from arrays were right.

## Repair

- Lowering: an index into an array, tuple or text is a position and is boxed as
  a tagged integer. Only a dict key, or the key of an untyped receiver, keeps
  the `u64` box. This also saves one heap box per store:
  before, 260 to 440 ns and a leaked box for a lost store at a `u64` index, 8 to
  15 ns at an `i64` index (loaded host, three runs).
- `rt_index_set`, `rt_index_get` and `rt_get` in `runtime_native.c`, and the
  twin in `simple_core/core_array.spl`, decode a boxed position, for untyped
  receivers.
- A `u64` index has no negative values, but the runtimes read a position as signed
  and -1 is the last element. A value of 2^60 and more therefore becomes one past
  the end of every array (`position_of_index`), for stores and reads, in every
  lane. Before, the packed stores (`i64`, `u64`, `u32`, `u8`, `f64`) at
  `i - 1` with `i = 0` overwrote the last element, on the JIT and natively.
- A read in `while i < n` skips that step, because the condition has compared the
  `u64` index unsigned (`loop_len_bound_proof`; `codegen/instr/core.rs`, "Native
  integer comparison"). That proof was too generous, and the read behind it has no
  check at all. Measured on the JIT: after `i = i - 1` the last element of an
  `[f64]`; after `n = 9` in the body foreign memory from a `[u64]`; after `xs.pop()`
  between `n = xs.len()` and the loop the removed elements. Now the index may change
  only in the last statement of the body (`index_keeps_its_bound`), and `n` counts
  as the length only until a statement may shorten the array or writes `n`
  (`forget_stale_len_sources`).
- An index that can never be a position (bool, text, struct, enum, array, tuple, dict,
  function) is a compile error for an array store. A float already was.

## Places

`src/lib`: `common/tmux_session_model.spl:46`,
`nogc_async_mut/game_net/loopback.spl:73,77`,
`nogc_async_mut/game_net/server.spl:67,83,109`. None in `src/app`. In `src/os` a script that
guesses types finds 752 candidates, some of them false; they matter only where
that code is built with the hosted C runtime.

Not hit, by reading simple-os 24ba0022: freestanding kernels. Their own
`rt_value_u64` (arm64, riscv64, riscv32, aarch64) returns a tagged integer for
any index, and x86_64 decodes the boxed one in `rt_index_set`.

## Limits

- Self-hosted compiler (rc.78, measured): a store or read at the largest `u64` stops with the index message. It stops at a
  signed -1 as well: `selfhosted_native_refuses_negative_array_index_2026-12-24`.
- `simple run` with `xs[true] = v`: the compile error sends the module to the
  interpreter, which takes `true` for 1 and stores:
  `seed_interpreter_takes_bool_as_array_index_2026-12-24`.
- A store outside the array is still silent in a native program: generated code
  ignores the refusal of `rt_index_set`. To stop there needs `rt_trap_index_oob`
  in every freestanding runtime (no simple-os kernel has it), or no image links.
- Every simple-os `rt_index_set` takes a tagged integer, as it does for an `i64`
  index today (read, not run with the repaired seed).
- The self-hosted compiler passes a plain number to `rt_array_set`.

## Tests

`test/03_system/compiler/native_array_store_index_types_spec.spl`,
`mir/lower/tests/array_index_by_position.rs`,
`src/runtime/test/rt_array_hardening_selfcheck.c`.
