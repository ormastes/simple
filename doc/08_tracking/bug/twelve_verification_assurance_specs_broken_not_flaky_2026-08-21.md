# 12 verification/assurance specs are stably broken, not flaky — and one is a parser defect

Status: FIXED 2026-11-28 (lane p3-we)
Found: 2026-08-21
Area: `test/01_unit/compiler/verification/`, `test/01_unit/compiler/assurance/`,
`src/compiler/00.common/assurance/`

## Summary

18 specs from the `async` / `verification` / `assurance` block that looked
unstable were each run **3× with `timeout 300`**. **Every one was STABLE** —
same verdict, same `executed`/`passed`/`failed` counts on all three runs.
**Zero were flaky.**

- **6** were artifacts of single-worker **test-daemon head-of-line blocking**
  (`daemon-backlog: N request(s) queued…`), fixed by `7a6f6459a81`. They are
  stably `OK` now; per-spec cost fell ~51 s → ~7.5 s.
- **12** are stably `ERROR` — hard, reproducible failures.

These 12 sit on the "Flaky Tests" list in
`doc/08_tracking/test/test_result.md`, whose stated criterion is *"high
variance in execution time"*. Being labelled flaky is why they have been
ignored. Per repo rules a failing test is not to be skipped or dismissed
without approval; this record exists so none of the 12 is silently carried.

## The 12, with root cause

### Never execute at all (highest priority — zero signal today)

1. **`assurance/formal_delivery_gates_spec.spl`** — `executed=0`.
   `error: compile failed: parse: in
   "src/compiler/00.common/assurance/formal_delivery_gates.spl": Unexpected
   token: expected expression, found Dedent`.

   The construct at `formal_delivery_gates.spl:127-131` (and again at
   `185-189`) is a multi-line `if` condition continued on trailing `or`:

   ```
   if not delivery_hashes_closed_v1(item.receipt_hashes) or
           not sha256_lower_hex_valid(item.evidence_hash) or
           item.diagnostic != "":
       return FormalDeliveryDecisionV1(false, false, highest, "", ...)
   ```

   This is a short, safe, compact form and the parser rejects it. Per
   `CLAUDE.md` ("When a short, safe grammar or compact expression form fails
   … fix it or record a concrete bug/feature request instead of silently
   normalizing the workaround") this is recorded rather than worked around:
   wrapping the condition in parentheses would hide a real grammar gap.
   **The fix belongs in the parser (`src/compiler/10.frontend/**`), which is
   owned by another agent — not edited here.**

2. **`verification/lean_workflow_spec.spl`** — `executed=0`.
   `error: runtime: Module "io" does not export 'fs'`. Broken import.

### Compiler / type defects (4)

3. **`assurance/sha512_integrity_receipt_spec.spl`** — 3 exec / 2 fail.
   `semantic: invalid assignment: cannot index assign value of type array`,
   reached through `sha512_text`; the index-assign is
   `src/lib/common/crypto/sha512.spl:226` (`padded[pi] = padded[pi] & 255`).
   The one passing example is the early-return rejection path that never
   computes a digest.
4. **`verification/lean_block_integration_spec.spl`** — 10/1.
   `semantic: class 'LeanBlock' has no field named 'namespace'`.
5. **`verification/unsupported_construct_spec.spl`** — 15 exec / **14 fail**.
   `semantic: function expects 1 argument(s), but 2 were provided`. Worst of
   the set.
6. **`verification/verification_diagnostics_spec.spl`** — 5/2.
   `semantic: method 'format' not found on type 'dict'`.

### Assertion drift — spec and subject disagree (6)

7. `verification/proof_reference_spec.spl` — 11/2. Compares an
   `Option::Some(...)` against `to_contain` without unwrapping.
8. `verification/lean_basic_spec.spl` — 5/1. `expected true to equal false`
   on the sorry-disabled fail-closed path.
9. `verification/lean_codegen_spec.spl` — 5/1. `expected subject to be
   truthy, got false`.
10. `verification/regeneration_spec.spl` — 4/1. Generated-header text
    mismatch.
11. `verification/report_rendering_spec.spl` — 18/2. Summary / SDN
    state-count text mismatch.
12. `verification/unified_attrs_spec.spl` — 6/1. Emitted Lean theorem text
    mismatch.

## Caveat

The binary used self-identifies as *"this Rust-built Simple binary is a
bootstrap seed only; do not use it as the normal tool."* Items 3-6 in
particular are compiler-behaviour dependent and should be re-confirmed once a
full-CLI pure-Simple binary is deployed. Items 1, 2 and 7-12 are source-level
and will not change.

## Method / reproduction

```
for i in 1 2 3; do bin/simple test <spec> ; done
```

Read the `SPEC FILE VERDICT` line on **stdout**. Exit status is not a pass
signal — a run of `async/state_enum_spec.spl` exited 0 with the verdict only
on stdout, and piping through `tail` showed only stderr warnings and no
`Results:` line at all.

## Related

- `doc/09_report/skipped_flaky_test_census_2026-08-21.md` §5
- Daemon head-of-line blocking fix: `7a6f6459a81`

## Addendum 2026-11-13 — lane p3-comp1 (worktree p3comp1-wt, branch work/p3-compiler-p1-20261113)

Partial re-verification this lane: the record's named parser defect (multi-line if condition on trailing or at src/compiler/00.common/assurance/formal_delivery_gates.spl:127-131) now PARSES — this lane ran "check" on that file with the tracked seed and it passed the frontend (residual blocker is only the missing admitted check-worker artifact, an infra message, not a parse error). The other 11 stably-broken specs were not re-run in full (timebox). The parser-defect leg is FIXED at tip; the remaining 11 stand as recorded.

## Addendum 2026-11-13 — lane lp5 (worktree lp5-wt, branch work/live-p3-l5-20261113)

Full re-run of the 12 at release/1.0.0 tip (tracked seed, `--mode=interpreter
--no-cache --no-session-daemon`). Substantially better than recorded; two rows fixed
in this lane's PR, most of the rest self-greened:

- **lean_workflow (was executed=0, broken import) — FIXED to 7/9.** The
  `import io.fs as fs` row resolved `io` to a facade that does not export `fs`
  (`Module "io" does not export 'fs'`); switched to the canonical `use std.fs`
  (+ `fs.exists`). Also fixed API drift: `is_model_complete()` → `is_fully_proven()`
  (renamed upstream, ×2) and `validate_regeneration` now returns the text
  `"mismatch"`/`"match"` per file, not bool. Remaining 2 failures
  ("writes regenerated files…", "hard-fails on files that still contain sorry") are
  NOT spec drift: both pass in isolation (probed) and fail only in the full-import
  combination with `semantic: ... function 'TextSessionCodec' not found` misattributed
  to spec line 65 — the cross-module private-symbol-collision family
  (compiler-behavior dependent, cf. the record's own caveat). Owned by compiler lane.
- **proof_reference — FIXED to 11/11.** The two failing examples compared
  `Option::Some(<message>)` against `to_contain` without unwrapping; unwrapped with
  `?? ""`.
- **Assertion-drift rows 7-12: 5 of 6 already green at tip** (lean_basic 5/5,
  lean_codegen 5/5, regeneration 4/4, report_rendering 18/18, unified_attrs 6/6) —
  implementation drifted back into agreement since 2026-08-21. proof_reference was
  the only still-red one (fixed above).
- **formal_delivery_gates (parser leg): confirmed FIXED at tip** (concurs with lane
  p3-comp1 same-day addendum above — the multi-line `if` on trailing `or` now parses).
- Not re-run this lane (timebox): sha512_integrity_receipt (compiler index-assign
  class), lean_block_integration (`LeanBlock.namespace` field), unsupported_construct
  (14/15), verification_diagnostics (`method 'format' on dict`). Stand as recorded —
  compiler-behavior dependent per the record's caveat.

## Addendum 2026-11-28 — lane p3-we (seed simple-local-20261127l.exe, `--mode=interpreter --no-cache --no-session-daemon`)

Re-run at release/1.0.0 tip: all 12 are now green except the two fixed here.
- formal_delivery_gates 6/6, sha512_integrity_receipt 3/3, lean_block_integration 10/10,
  unsupported_construct 15/15 — self-greened (parser / compiler fixes since 08-21).
- verification_diagnostics 4/5 -> 5/5: spec called `diag.ffi_in_verified_error`; the helper
  was renamed `sffi_in_verified_error` (message text is "SFFI call ..."). Genuinely stale
  spec name, assertion (`V-UNSAFE-003`) unchanged.
- lean_workflow 7/9 -> 9/9: (a) `write_regenerated_files` refuses to overwrite an existing
  unmarked file, and the spec's `/tmp/simple-lean-workflow-*` dirs persisted between runs
  (second run wrote nothing) — specs now `dir_remove_all` first; (b) strict-checker example
  read `{temp_root}/Demo.lean` but the file is written to `written[0]`, and asserted a
  nonexistent `checker.ProofStatus.Failed` while `status` is a `LeanResult` — now asserts
  `LeanResult.ProofError("sorry found in proof")` plus the unchanged sorry_count/message checks.
Status: FIXED.
