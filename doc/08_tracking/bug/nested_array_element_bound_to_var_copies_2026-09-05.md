# Binding a nested-array element to a `var` copies it; writes through that binding are silently lost
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Date:** 2026-09-05
**Status:** OPEN
**Found by:** caret_workbench lane A6 (Caret TUI workbench), while building a
cell grid for the workbench layout renderer.
**Binary:** `src/compiler_rust/target/bootstrap/simple` (Rust seed, 130402384
bytes, 2026-09-05 20:01), macOS arm64.

## Symptom

Given `var outer: [[text]]`, binding an inner row to a variable produces a COPY.
Mutating through that binding succeeds locally and is then silently discarded —
no error, no warning, no diagnostic.

## Reproduction

`build/nb/fixtures/probe_nested_array.spl`:

```simple
fn main():
    var outer: [[text]] = [["a", "b"], ["c", "d"]]
    outer[0][1] = "MUT"
    print("nested_direct={outer[0][1]}")
    var row = outer[1]
    row[0] = "VIA_VAR"
    print("via_var_row={row[0]} outer={outer[1][0]}")
    var flat: [text] = ["x", "y"]
    flat[1] = "FLAT"
    print("flat={flat[1]}")
```

```
$ src/compiler_rust/target/bootstrap/simple run build/nb/fixtures/probe_nested_array.spl
nested_direct=MUT
via_var_row=VIA_VAR outer=c
flat=FLAT
```

## What is and is not broken

The reporting lane described this as "array indexing returns nested arrays by
value", which is broader than what reproduces. Measured:

| form | result |
|---|---|
| `outer[0][1] = "MUT"` — chained index assign | **works**, mutates in place |
| `flat[1] = "FLAT"` — top-level index assign | **works** |
| `var row = outer[1]` then `row[0] = …` | **BROKEN** — writes the copy, `outer[1][0]` still `"c"` |

So the defect is specifically in **binding an inner array to a variable**, not in
indexed assignment generally. A fix or a later census that assumes the broader
claim will look in the wrong place.

## Why it is dangerous

It fails silently in the direction that looks correct: `row[0]` reads back the
value that was just written, so a local assertion on the binding passes while the
real structure is unchanged. Any code that follows the ordinary "grab a row, fill
it in, move on" idiom loses every write, and only an assertion against the OUTER
structure catches it.

## Workaround in use

`src/app/llm_caret/workbench/tui_view.spl` avoids `[[text]]` entirely and uses a
flat row-major cell array:

```simple
struct Grid:
    width: i64
    height: i64
    cells: [text]     # index as y * width + x
```

Direct top-level indexing and struct-field array indexing both mutate correctly,
so the flat form is safe. This is a workaround, not a fix.

## Unblock condition

`var row = outer[1]; row[0] = "X"` must either mutate `outer[1][0]`, or be a
compile-time error that says the binding is a copy. Silently accepting the write
and discarding it is the part that must not survive.

Related prior art: `.claude/memory/interp_receiver_var_and_nested_push_bugs.md`
records a same-family receiver/nested-push defect, so this is likely one instance
of a class rather than an isolated case — check whether one root cause covers
both before fixing only this shape.


## Addendum 2026-11-11 (lane ne17) — LIVE re-confirmed on fresh seed

Exact documented fixture run under fresh seed 46fe8f6b6def (Windows,
worktree simple-p3-ne17-20261111, `run --no-cache`):

```
nested_direct=MUT
via_var_row=VIA_VAR outer=c
flat=FLAT
```

`var row = outer[1]; row[0] = "VIA_VAR"` still writes the copy and silently
discards the write; no error, no warning. The discriminator table from
2026-09-05 reproduces unchanged (chained index assign works, top-level index
assign works, binding-to-var copies).

No fix attempted: the unblock condition offers two acceptable resolutions
(alias semantics vs compile-time copy diagnostic) and both are
language-semantics/owner decisions; verification of either needs the
self-hosted binary, which this lane cannot build. The flat-array workaround
in `src/app/llm_caret/workbench/tui_view.spl` remains the mitigation.
**Grant:** semantics-owner ruling plus a lane with a buildable self-hosted
binary.

## 2026-11-13 triage (P3 misc-a lane, work/p3-misc-a-20261113)

**LIVE (confirmed)** — ne17 re-confirmed verbatim on the fresh seed: via_var write still hits the copy, no error/warning. Both offered resolutions (alias semantics vs compile-time copy diagnostic) are language-semantics owner decisions needing a buildable self-hosted binary. Flat-array workaround in tui_view.spl remains the mitigation.


## Addendum 2026-11-13 (lane work/live-p3-l3-20261113 (worktree lp3-wt, base f790f7f266e = origin/release/1.0.0 tip, seed binary build-commit 46fe8f6b6def))

Re-verified LIVE verbatim on this base: the doc's probe prints
`nested_direct=MUT / via_var_row=VIA_VAR outer=c / flat=FLAT` — the full
discriminator table reproduces (chained index assign works, top-level index
assign works, binding an inner array to a `var` copies and silently discards
the write). No error, no warning. Unblock condition unchanged: mutate through
the binding OR make it a compile-time error. Not attempted in this lane
(language-semantics change in both engines; needs an owner decision per the
record's prior-art note).
## Update 2026-11-29 (vp-stale-closures) — VERIFIED CLOSED (by design) on Linux

Re-verified on Linux with `SIMPLE_LIB=src bin/simple test ... --mode=interpreter --no-cache` (seed `f43f68c218e`):
- `test/01_unit/compiler/interpreter/nested_array_element_var_binding_cow_spec.spl`: 5/5 PASS (normative copy-on-write value-type array semantics per `doc/04_architecture/compiler/array_value_abi_contract.md` §3.1).
- `test/01_unit/compiler/interpreter/core_array_cow_spec.spl`: 24/25 PASS (`detaches nested arrays and struct fields while retaining class identity` / `case_nested_arrays` passes; 1 unrelated failure on `isolates real ExprStoreState constructor getter and installed nested snapshots`).
- Shard status updated to `closed` (`updated_at = 2026-11-29`).
