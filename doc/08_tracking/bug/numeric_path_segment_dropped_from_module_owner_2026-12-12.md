# Numeric path segment dropped from module owner → HIR "origin mismatches the symbol owner"

**Status: FIXED in source by `e98431aab8a` (2026-12-09)** — `hir_symbol_owner_module` now returns an already-derived external logical name (leading `.` or `X_.`) unchanged, so numeric OS segments survive the second pass. Regression spec: `test/01_unit/compiler/hir/hir_owner_name_spec.spl`. Reported against the 2026-12-07 deployed binary, which predates the fix; it clears when a compiler built from `e98431aab8a` or later is deployed.

- **Date:** 2026-12-12
- **Severity:** high (any source under an all-digit directory cannot compile)
- **Binary:** `bin/simple` → `bin/release/aarch64-apple-darwin-macho/simple` (21185504 B, built 2026-12-07 21:36), macOS arm64
- **Error site:** `src/compiler/20.hir/hir_symbol_table_methods.spl:191`

## Repro

```sh
mkdir -p /tmp/x/594017860663/y && cd /tmp/x/594017860663/y
printf 'fn main() -> i64:\n    print "hello"\n    0\n' > h.spl
bin/simple run h.spl
```

The same file in a directory with no all-digit name prints `hello`.

## Observed

```
HIR lowering error in .../s/594017860663/scratchpad/rc76/h.spl: source declaration origin
mismatches the symbol owner (owner=.private.tmp.claude_501.s.scratchpad.rc76.h
declared_owner=.private.tmp.claude_501.s.594017860663.scratchpad.rc76.h ...)
```

There are two module-name derivations from the file path. The canonical `owner`
drops the all-digit segment `594017860663`, while `declared_owner` keeps it. The
module is poisoned at phase 3, so nothing runs.

## Expected

Both derivations give the same module path. Either keep the numeric segment
everywhere (for example, by escaping it into a valid identifier), or drop it
everywhere.

## Fix direction

Find the path-to-module canonicalizer that produces `canonical_owner` (it
filters out segments that are not identifiers) and make it agree with the
declared-owner path. Add a spec that compiles a file under an all-digit
directory.
