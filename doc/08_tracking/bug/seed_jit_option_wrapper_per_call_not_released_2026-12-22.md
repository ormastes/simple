# Seed JIT: an optional passed to an untyped parameter leaks its `Option` wrapper

Status: open

Status: open

Split from `seed_jit_erased_float_arg_heap_box_per_call_never_released_2026-11-27`
(2026-12-22). P3, open. Leak only, values are right.

`fn g(x) -> i64` with a `Some` / `None` match, 2,000,000 calls, strict JIT:

| argument | resident growth | state |
|---|---|---|
| `f64` | 64 KiB | released |
| `f64?` built by `Some(0.1)` | 64 KiB (107,716 before) | fixed 2026-12-22 |
| `f64?` holding `None` | about 105,000 KiB | leaks |
| `f64?` assigned a bare `0.1` | about 108,500 KiB | leaks |
| `i64?` | about 100,900 KiB | leaks |

Cranelift and LLVM native stay flat for the first three; the C runtime shares
`None` as a singleton. The last two were not measured natively.

Cause: `rt_box_flat_f64_option_for_any` / `rt_box_tagged_option_for_any` return
either a new wrapper or the caller's own value, so the call lowering cannot
release the result unconditionally (`lowering_expr_call.rs`,
`coerce_args_for_param_slots_impl`). The Rust runtime also allocates `None` on
every call, and `rt_enum_release_fresh` refuses a unit payload.

Next step: give the lowering a freshness token (result differs from the
argument), and make `rt_option_none` a shared value as in the C runtime.
