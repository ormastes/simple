# Seed interpreter: `.byte_len()` on a nested call result fails

- **Status:** fix-implemented-verification-pending (`37371396e02`; see triage 2026-12-06)
- **Found:** 2026-11-12, diag-P4 markdown lane
- **Component:** Rust seed interpreter (method dispatch on call-expression receivers)
- **Severity:** P3 (workaround: bind to a typed local first)

## Symptom
`text_line.slice(0, col).byte_len()` fails in the seed interpreter with
`method 'byte_len' not found on value of type str in nested call context`.
Binding first works:

```simple
val prefix: text = text_line.slice(0, col)
prefix.byte_len()
```

## Where worked around
- `src/lib/editor/services/md_diagnostics.spl` `_md_byte_col` (comment cites this)
- `src/app/md_lsp/md_lsp_handler.spl` `_md_lsp_line_candidates` (typed locals)

## Repro
```simple
val s = "café x"
print(s.slice(0, 4).byte_len())   # fails on seed; expected 5
```

## Related (different shapes, not this one)
- `seed_untyped_byte_len_binding_raw_i64_misdecoded_2026_11_09.md`
- `llvm_seed_text_byte_len_dispatch_2026-11-07.md`

## Triage 2026-12-06 (lane p3d) — fixed in seed source, not reproduced

- `37371396e02` "fix(seed-interp): byte_len/char_at on chained str receivers
  (nested call context)" adds `byte_len` to the `Value::Str` arm of
  `interpreter_helpers/method_dispatch.rs` (lines 144-146 at `fe9d5e01b9c`).
- Probe on seed `C:/dev/keep/seeds/simple-local-20261202-carbon.exe`, both the
  default lane and `SIMPLE_EXECUTION_MODE=interpret`: `s.slice(0, 4).byte_len()`
  no longer errors and prints the same value as the typed-local form (`4` for
  both; `slice` is byte-indexed on this seed, so the repro's "expected 5"
  assumed char indexing and is a separate question).
- Not closed: no reproducer/prevention spec yet. The two workarounds
  (`md_diagnostics.spl`, `md_lsp_handler.spl`) may be inlined once one exists.
