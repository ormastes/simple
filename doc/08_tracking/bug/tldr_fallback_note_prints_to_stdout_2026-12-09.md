# TLDR summary fallback note is printed on stdout ahead of user output (2026-12-09)

- **ID:** `tldr_fallback_note_prints_to_stdout_2026-12-09`
- **Severity:** P2 (release regression: corrupts the stdout of every interpreted script that hits a fallback)
- **Status:** fix-implemented-verification-pending (fixed in source and verified under the Rust seed; the Stage 2 symptom is not re-run, see Resolution)
- **Layer:** `src/compiler/80.driver/cache/tldr_summary_v1.spl:77` (`_tldr_note_fallback_v1`)

## Symptom

A Stage 2 built from `07c275ef827` (release `3f89a21933a` plus this lane's earlier commit; sha256
`85cf92d547d1494d…`), running
`test/04_smoke/selfhosted_interp_seek_argv_probe.spl one two`, writes 37
lines like

```
[tldr-fallback] module=… reason=unsupported:print
```

to **stdout** before the program's own `ARGC 3` line.

The same 37 lines appear with the no-diff release Stage 2 (`6d1cb606891`,
sha256 `e47a527bf20dd816…`), so they come from release, not from that lane.

## Cause

```
fn _tldr_note_fallback_v1(module_id: text, reason: text, out: [text]) -> [text]:
    _TLDR_FALLBACKS_V1 = _TLDR_FALLBACKS_V1 + 1
    print("[tldr-fallback] module={module_id} reason={reason}")
```

The function is a compiler diagnostic, but it uses `print`. Recent commits on
this file: `000e6618806` (SHM Phase 1 TLDRP1 summary slab) and `203a9927a1f`.

## Impact

Any caller that parses a script's stdout gets compiler noise mixed in. That
includes gate workers such as `parse_tree_main.spl` (`PARSE-*` records) and
spec runners.

## Fix direction

Write the note to stderr (`eprint`), or put it behind a debug/trace flag.
Keep the `_TLDR_FALLBACKS_V1` counter. Add a spec asserting that an
interpreted script's stdout starts with its own output.

## Resolution (2026-12-09)

`_tldr_note_fallback_v1` now writes the note with `eprint` from
`std.nogc_sync_mut.io.process_ops`, the same call the neighbouring `[ir-shm]`
diagnostics in `driver_unit_tldr_imports_v1.spl` use. The counter
`_TLDR_FALLBACKS_V1` and the `fallback|<reason>` row are unchanged. The two
other `[tldr-fallback]` per-module notes
(`driver_unit_tldr_imports_v1.spl`, opt-in via `emit_fallback_logs`, and
`driver_tldr_import_route_v1.spl`) moved to `eprint` too; nothing in `src/`,
`scripts/` or `test/` parses the tag from stdout. The worker summary line
`[tldr-imports] worker ...` is left on stdout.

Evidence: `test/01_unit/compiler/driver/tldr_fallback_note_stderr_spec.spl`
(fixture `test/fixtures/tldr_fallback_stderr/probe.spl`) runs the fixture
through `simple run` and asserts stdout starts with the program's own line and
has no tag, stderr has the tag, and the fallback is still counted and
recorded. Under the Rust seed (src/lib and src/compiler are read as source):
base tree 1/3 (tag on stdout ahead of `USER-FIRST`), fixed tree 3/3, on both
`interpret` and `jit`.

Not done: a Stage 2 run. Stage 2 bakes the compiler in, so checking it needs
a fresh Stage 2 built from this tree; none was built for this change.

## Wave N2 verification (2026-12-21, HELD `verification_pending`)

- Source check confirms all three `[tldr-fallback]` diagnostic sites use `eprint` (`tldr_summary_v1.spl:83`, `driver_unit_tldr_imports_v1.spl:445`, `driver_tldr_import_route_v1.spl:539`).
- `test/01_unit/compiler/driver/module_tldr_lexical_sections_spec.spl`: 11/11 PASS (rc=0, interpreter).
- Direct run of `test/fixtures/tldr_fallback_stderr/probe.spl`: rc=0; stdout `USER-FIRST row=true counted=1` (no tag); stderr `[tldr-fallback] module=probe.fallback_mod reason=unsupported:print("x")`.
- `test/01_unit/compiler/driver/tldr_fallback_note_stderr_spec.spl`: 0/3 FAIL (rc=1) — `semantic: ambiguous call to 'env_get': 4 co-compiled definitions` under frozen seed (harness ambiguity, not stdout fallback regression).
- Held pending rebuilt Stage 2/3/4 interpret CLI verification of `test/04_smoke/selfhosted_interp_seek_argv_probe.spl` and resolution of the `env_get` ambiguity in the spec. Evidence: `doc/08_tracking/evidence/wave_n2_p2_p3_seed_vp_2026-12-21.md`.

## Wave O2 verification (2026-12-22, HELD `verification_pending`)

- **Fixed:** `test/01_unit/compiler/driver/tldr_fallback_note_stderr_spec.spl` switched from `use std.io.{process_run, env_get}` to `use std.io_runtime.{process_run, env_get}`, eliminating the Wave N2 `env_get` ambiguity.
- Frozen seed (`sha256: a8f042a865d3ff529da55ac11b299f76e706df66f61d987166fbea1752ef39e1`):
  - `test/01_unit/compiler/driver/tldr_fallback_note_stderr_spec.spl`: `3/3 PASS` (`rc=0`; was `0/3 FAIL`).
  - `test/01_unit/compiler/driver/module_tldr_lexical_sections_spec.spl`: `11/11 PASS` (`rc=0`).
  - `scripts/audit/direct-env-runtime-guard.shs --working`: `STATUS: PASS` (`rc=0`).
- **Remaining blocker:** `crit_n2_tldr_stage2_cli` (`stage2_cli`, `stage2`, `interpreter`, `llvm`) remains `not_run` (`artifact_digest=""`) awaiting rebuilt Stage 2/3/4 interpret CLI verification of `test/04_smoke/selfhosted_interp_seek_argv_probe.spl`.
- Evidence: `doc/08_tracking/evidence/wave_o2_simple_fixes_and_vp_2026-12-22.md`.
