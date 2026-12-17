# Type checker accepts a `text?` as the result of a `-> bool` method

- **Id:** type_check_bool_return_accepts_optional_text_2026-12-16
- **Severity:** P3
- **Status:** closed
- **Found by:** lane BF, 2026-12-16, while re-running `test/02_integration/app/scv_metadata_batch_spec.spl`

## Symptom

`2fee3f0c38d` (2026-12-15) changed `WriteAheadLog.checkpoint` in
`src/lib/nogc_sync_mut/database/wal.spl` to:

```text
me checkpoint() -> bool:
    val result = self.write_checkpoint(false)   # text?
    result.?                                    # .? passes a T? through: still text?
```

`.?` on an Optional returns the Optional itself
(`doc/07_guide/quick_reference/syntax_quick_reference.md`, "Existence Check").
So the method returned a `text?` from a `-> bool` signature: `None` on failure
and the WAL document on success. Nothing rejected this when the change landed.
It was caught only at run time on the failure path. On the Rust seed
(`bin/local/simple`, sha256 `8fa24ec3f70f7103…`), the example "preserves
checkpoint counters and pending entries when replacement fails" failed with
`semantic: nil is forbidden by the non-optional return contract of 'checkpoint'`.
The success path returned a text where a bool was declared, and no check reported it.

The call site was fixed separately with `.is_some()`, on lane-BF branch
`work/bug-fix-cs-scv-20261216`. This record is about the checker gap: the
implicit return of a `T?` (or of a non-bool `T`) from a `-> bool` function
should be a type error at check time.

## Related: `save()` ignores the checkpoint result

`src/lib/nogc_sync_mut/database/core.spl` `save()` (around line 710) calls
`w.checkpoint()` and discards the result. If the checkpoint fails after the
main file is written, `save()` still returns `true` and the WAL keeps its
pending entries. Replay of those entries over the already-saved file is
expected to be idempotent, but that is not verified here. Decide whether
`save()` should report the failure.

## Repro / acceptance

- Red, before the `.is_some()` fix: `scv_metadata_batch_spec` 7/8, as above.
- Acceptance: a checker spec in which `fn f() -> bool: opt_text.?` and
  `fn g() -> bool: some_text` are rejected statically.

## Consumer Gate Fix

- `src/compiler/80.driver/hir_typecheck_consumer_v1.spl`:
  - `option_shape_severity_verdict_v1` escalates `"cannot satisfy the non-optional return type"` as `MandatoryError` under `collect_module_typecheck_receipt_v1` (`Advisory` and `Deny`).
  - `_mandatory_abi_mismatch_msg_v1` now enforces `E-TYPE-BOOL-TEXT` for `Bool`/`Optional(Bool)` vs `Str`/`Optional(Str)` mismatches across return and data ABI boundaries (in both expected/found orderings) under all profiles including default `Advisory`.
  - `collect_module_fn_value_receipt_v1` (the default `Advisory` compile gate) now also promotes `"cannot satisfy the non-optional return type"` into `receipt.errors` alongside `E-TYPE-BOOL-TEXT`, without escalating unrelated `Advisory` diagnostics.
- Verified in `test/01_unit/compiler/type_infer/bool_return_optional_text_repro_spec.spl`.
