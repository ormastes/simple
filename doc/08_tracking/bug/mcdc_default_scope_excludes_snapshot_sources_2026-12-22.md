# Native MC/DC runs collect no evidence: snapshot sources are out of scope

**Status:** open. The path fix is ready but must not merge alone; see "Blocker".
Found 2026-12-22 while working on TODO 1577.

**Symptom:** a native spec run with `SIMPLE_MCDC_MODE=on` passes, then reports
`MC/DC: NO EVIDENCE`. The obligation manifest holds only its four header lines.

**Cause:** native builds compile a copy of the sources under
`build/scv/snapshots/scv-revision-v2-<id>/`. The default scope in
`mcdc_path_in_instrumentation_scope` (`src/lib/common/mcdc/model.spl`) excludes
any path containing `/build/`, so it excluded every source. Decision IDs also
contained the snapshot path and changed with each revision.

**Fix:** `mcdc_authored_path_v1` names a snapshot copy after its authored source.
Spec: `test/01_unit/lib/common/mcdc/snapshot_scope_spec.spl`. The compiler uses
this function, so the fix needs a rebuilt compiler.

**Blocker:** the test runner turns MC/DC on by default. A run without evidence
passes, but a run with incomplete evidence fails. With product code back in scope,
native specs that pass today would exit 1, because the scope also covers `src/lib`
and the runner's own helpers. Review estimates about 5,600 conditions for
`fat32_alloc_spec.spl`, and parsing the manifest alone would overflow the recorder.
Before merging: collect evaluations before parsing the manifest, exclude
`src/app/test_runner/` and generated spec entries, and decide the default scope.

**Workaround until then:** set `SIMPLE_MCDC_INCLUDE`, for example
`SIMPLE_MCDC_INCLUDE=src/os/kernel/fs/`.

**Older test runners lose the evidence as well.** The runner built from
`fc692e0cd66` drops it in `_attach_scope_evidence`. Current source keeps it
(`attach_test_scope_metrics`). With such a runner, run the kept spec binary
directly with the runner's evidence and manifest arguments.

**Evidence:** `fat32_alloc_spec.spl`, native LLVM, aarch64 Linux: 19 of 19 passed.
With the workaround the manifest has 812 obligations. The spec binary, run
directly, printed 974 evaluations with none dropped. No coverage result has been
computed from them.
