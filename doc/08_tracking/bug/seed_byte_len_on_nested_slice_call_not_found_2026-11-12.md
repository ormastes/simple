# Seed interpreter: `.byte_len()` on a nested call result fails

- **Status:** partially fixed — open (see addendum 2026-12-06 lane p3-k1: ASCII path
  fixed by `37371396e02` and spec-pinned; multibyte literal in a spec `it` block
  still fails with the original error)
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

## Addendum 2026-12-06 (lane p3-k1) — partially fixed; multibyte in spec `it` block still fails

Verified on release/1.0.0 tip `fa08a6360c9`, Windows seed
`simple-local-20261202-carbon.exe`. The 2026-12-06 p3d triage probe was
ASCII-only; the original repro input is multibyte, and it still fails:

| Context | String | `s.slice(0, 4).byte_len()` chained |
|---|---|---|
| plain `run` | `"hello world"` | works |
| plain `run` | `"café x"` (valid boundary, `(0, 5)`) | works (5) |
| plain `run` | `"café x"` (splits `é`, `(0, 4)`) | works (4) |
| spec `it` block | `"hello world"` | works |
| spec `it` block | `"café x"` | **fails**: `method 'byte_len' not found on value of type str in nested call context` |

So `37371396e02` covers the plain-run path and ASCII spec closures, but a
multibyte string literal captured into a spec `it` closure still reaches a
nested-dispatch arm without `byte_len`. Same file, same seed; only the
closure shape and literal differ. Needs a Rust seed change (out of scope for
pure-Simple lanes).

Spec landed: `test/01_unit/compiler/interpreter/nested_str_call_byte_len_spec.spl`
pins the fixed ASCII chained `byte_len`/`char_at` behavior (3/3 green); the
multibyte `it`-block case is documented there and here, not asserted, until
the seed arm covers it. Bug stays OPEN for the multibyte residual.
