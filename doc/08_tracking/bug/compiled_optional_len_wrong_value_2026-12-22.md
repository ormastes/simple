# Compiled `len()` of an optional list or text gives a wrong value

**Status:** closed
**Date:** 2026-12-22

For `o: [i64]?`, both `len(o)` and `o.len()` compile without a diagnostic. Seed JIT on
linux-aarch64, with the fix of `compiled_free_len_call_wrong_value_2026-12-22`, result stored
as `i64` (both forms give the same):

| Items | `o` holds the plain list | `o` holds `Some(list)` | `len(o!)` |
|---|---|---|---|
| 0, 1, 2 | right | -1 | right |
| 3 | nil | -1 | 3 |
| 8 | 1 | -1 | 8 |
| 40 | 5 | -1 | 40 |

- `len(o) == 2` is false for two items, although the stored value is 2.
- `text?` holding `Some("hello world")` prints an opaque value; `len(s!)` is 11.
- `o = nil` gives -1.
- The interpreter gives the right count for a plain list, and an error for `Some(list)` and nil.

The plain-list values look like the raw count read as a tagged word (40 / 8 = 5). The lowering
step was not traced.

Not checked: native binaries and the self-hosted compiler.

## 2026-12-22 Fix Applied (Kept `open` Pending Rebuilt Seed Deployment)

- `src/compiler_rust/compiler/src/hir/lower/error.rs`: added `LowerError::OptionMethodNotFound { method }` with `SIMPLE_JIT_STRICT:` prefix so strict JIT cannot demote it silently.
- `src/compiler_rust/compiler/src/hir/lower/expr/mod.rs` and `access.rs`: added `reject_optional_len_method` and called it right after `reject_unknown_result_method` in `lower_method_call_on_hir_receiver`, and at both method-call sites in `lower_field_access` (applying `guarded_sequence_read` and saving `pre_proj_ty` beforehand). Rejects `len(o)`, `o.len()`, `o.length()`, `o.len`, and `o.length` directly on `T?` / `Option<T>` unless `Option` itself declares that method (unrelated struct `.len` does not bypass).
- Added unit test `len_and_length_on_optional_are_rejected_while_unwrapped_forms_lower` in `src/compiler_rust/compiler/src/hir/lower/tests/expression_tests.rs`.
- Status stays `open` until a rebuilt seed binary is deployed and re-verified end-to-end.

## Closure

- **Closed:** `2026-12-22` (`wave3-lane16`, `allowed_common_global`) at `281ffe32a40cd575a29b23fbd61797b1e33b0a72` on rebuilt LLVM-23 Rust seed `54b8a10607f0438d74ca022099a329fcb4dd664d05558f03435d5aff7665750b`.
- **Verification:** `len_and_length_on_optional_are_rejected_while_unwrapped_forms_lower` 1/1 PASS, 18/18 negative optional-len probes rejected with `rc=1` and `Option<..>` across `jit`/`cranelift`/`llvm`, 4/4 positive unwrapped probes byte-identical (`olist_bang=8 olist_method=8 text_bang=11 text_method=11`), `compiled_optional_len_repro_spec.spl` `0/2` before -> `2/2` PASS after, `compiled_optional_len_prevention_spec.spl` `2/2` PASS.
- **Evidence:** `doc/08_tracking/evidence/vp_close_wave3_lane16_2026-12-22.md`.
