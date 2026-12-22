# Native MC/DC runs collect no evidence: snapshot sources are out of scope

**Status:** open. The path and scope fixes are ready; see "Blocker".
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

**Scope (approved by the project owner, 2026-12-22):** a spec is measured only
against the `src/` files or directories its `# @cover` lines declare
(`native_test_mcdc_scope_v1`). The compiler, the runtime, the recorder and the
test runner stay excluded, and so does a directory that contains any of them. A spec that declares nothing measurable
runs without the recorder and reports `NO EVIDENCE`. Evaluations are collected
before the manifest is parsed. `SIMPLE_MCDC_INCLUDE` still overrides the scope,
and such a run does not use the shared executable cache.

**Blocker:** this change must not merge until the owner decides what incomplete
evidence means. A run without evidence passes, but a normal-profile run with
evidence needs exact coverage (`enforce_mcdc_exact_coverage`). One spec rarely
covers a whole file: the best FAT32 spec so far covers 112 of 812 conditions. So
native specs with a `@cover` line that pass today would exit 1. A declared file
that has no condition, does not exist or is not compiled into the spec also fails,
with `MCDC-E-EVIDENCE-INVALID`. About 70 cover lines name missing `src/` paths.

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

**Building the test runner:** set `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1`.
