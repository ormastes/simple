# Stage 4 segfaults in load_sources; native_all's embedded CLI defaults per-file timeout to 60s (2026-08-17)

Status: CLOSED (P3) — 2026-12-22: Defect 1 cleared by Stage-4 `p4/essentials/simple_cli` (`load_sources` 2383/2383, 1632/1632 linked, 0 SIGSEGVs), Defect 2 fixed (`DEFAULT_NATIVE_FILE_TIMEOUT_SECS = 300`), Defect 3 verified (`12/12` parser specs + `data_ops.spl` compile `rc=0`); see `doc/08_tracking/evidence/rel100_open_bugfixes_2026-12-22.md`.

First end-to-end hand-driven bootstrap of seed -> stage2 -> stage3 -> stage4 in
an isolated worktree (`/mnt/data/worktrees/simple-phase2`, detached at
`c19b514ff2e`). Stages 2 and 3 both COMPLETED and were observed to run. Stage 4
did not. Three separate defects were found on the way; all evidence below is
from real artifacts, not fixtures.

## Observed stage results

| stage | producer | result |
|---|---|---|
| seed (Rust) | cargo `--release --bin simple` | exit 0, 10m52s, 59,618,496 B |
| stage 2 | seed -> `bootstrap_main.spl` | **COMPLETE**, 865 modules, 35,307,368 B, sha `67a572a2c19005a0…` |
| stage 3 | stage2 -> `bootstrap_main.spl` | **COMPLETE**, 865 modules, 35,307,368 B, sha `467cab5d4d5ece3f…` |
| stage 4 | stage3 -> `main.spl` | **SEGFAULT (exit 139)**, reproduced twice |

Stage 2 and stage 3 both satisfy the canonical Stage-2/3 sanity profile:
`--version` prints exactly `simple-bootstrap 1.0.0-beta` with **no Rust-seed
banner** (verified with `SIMPLE_BOOTSTRAP` and `SIMPLE_RUST_SEED_WARNING`
scrubbed from the environment), and `run` / `test` / `lint` are all rejected as
`unknown command` — expected for the minimal bootstrap entry, not a defect.

Stage 3 is **not** a byte-identical fixpoint of stage 2 (same size, different
sha256). That is a separate question from the crash and is not investigated
here.

## Defect 1 — stage 4 segfaults in `load_sources` (the blocker)

`stage3 native-build --entry src/app/cli/main.spl --mode one-binary` with the
canonical `--source src/compiler --source src/app --source src/lib --source
examples/10_tooling` completes closure discovery (`source_closure 1793/1793 step
1/6 complete`) and then dies:

```
[build] load_sources unknown/unknown step 0/6 starting
Segmentation fault (core dumped)
STAGE4_EXIT=139
```

Reproduced twice, ~30s in, at `--threads 8` and `--threads 4`. **Not an OOM**:
no `earlyoom` journal entry, 54 GB still available, and the exit is 139 (SIGSEGV)
rather than a kill. bootstrap.md's "a native-build timeout is often an OOM" note
does not apply — this is a genuine crash, and it is not a timeout at all.

Narrowing it is what produced Defect 3: with `--source src/app/cli` instead of
`--source src/app` (1793 -> smaller closure) the SAME compiler reaches a clean
diagnostic and exits 1 instead of crashing. So the crash is scale- or
ordering-dependent in `load_sources`, and it *masks a real diagnostic*: the
compiler segfaults where it should have printed the parse error below.

## Defect 2 — `native_all`'s embedded CLI defaults `--timeout` to 60s

Stage 3's first attempt failed with:

```
FAILED FILES (2):
  - src/app/io/mod.spl => timeout (60s)
  - src/compiler/10.frontend/core/__init__.spl => timeout (60s)
Build failed: native-build aborted: 2 file(s) failed to compile
```

863 of 865 modules compiled; only the two largest aggregator files exceeded the
per-file budget. Root cause is a **default inconsistency**, not slow code:

- `src/compiler_rust/compiler/src/pipeline/native_project/mod.rs:445` —
  library default `file_timeout: 300`
- `src/compiler_rust/native_all/src/lib.rs:169` — `let mut timeout: u64 = 60;`

A stage-2/stage-3 binary links `libsimple_native_all.a`, so its `native-build`
is served by native_all's embedded CLI and silently gets **60s, not 300s**. The
pure-Simple stage binary is slower than the Rust seed, so the seed clears 60s on
those two files and the self-hosted compiler does not — which is exactly why
this only ever bites at stage 3 and later. The same path also prints `warning:
unknown option '--low-memory', ignoring`, confirming which CLI parsed the argv.

**Workaround (used, and it works):** pass `--timeout 900` explicitly. Stage 3
then completed: `Build complete: 5 compiled, 860 cached, 0 failed`.

**Fix:** align native_all's default with the library's 300s (or have it inherit
rather than re-declare). A 60s default that only the self-hosted lane ever sees
is a bootstrap trap.

## Defect 3 — a valid comparison is parsed as a generic argument list

Revealed once the segfault was routed around. `src/app/office/sheets/data_ops.spl`
line 38 is:

```
    if key_col < 0 or key_col > (max_col - min_col):
```

which the stage-3 compiler rejects at **38:18** (the `0`) with:

```
Unexpected token: expected a type in generic argument position (Simple has no
const generic parameters, so a numeric literal such as `Tensor<i64, 2>` is not
a valid generic argument; ...), found integer literal
```

The source is valid Simple; `key_col<0 or key_col>` is being taken as a generic
argument list. The message is a red herring — nothing here is a `Tensor` and
nothing is a const generic. Related, possibly the same root cause:
`doc/08_tracking/bug/const_generic_argument_rejected_in_constructor_call_2026-08-17.md`.

Not yet minimised: an isolated `if a < 0 or b > c:` in a two-function fixture
parses cleanly on BOTH the seed and stage 3, so the bare comparison shape is not
sufficient to trigger it. Something else in `data_ops.spl` arms the
generic-argument path first. Whoever picks this up should start by bisecting
that file rather than by writing a fresh fixture — the obvious fixture does not
reproduce.

## Not a blocker: ByteOrder

`.claude/rules/bootstrap.md`'s KNOWN BLOCKER section still says stage 3 fails
with `unresolved type: ByteOrder` in `cache_validator.spl`. **That is stale.**
The fix is committed at `cffc414c2de` (save/restore of
`registering_import_symbols` around the lazy import registration in
`src/compiler/20.hir/hir_lowering/_Items/module_lowering.spl`), and stage 3 was
observed to compile all 865 modules here with no ByteOrder error of any kind.
That rules-file section should be updated so the next lane does not budget
effort for an already-fixed defect.

## Gate status: correct, but unreachable

`scripts/check/check-bootstrap-stage3-selfverify.shs` (copied here from
`/mnt/data/worktrees/simple-bootverify`) was run against the real stage-3
artifact — its first non-fixture exercise. Verbatim verdict:

```
ERROR — nothing was checked
```

with `stage3_selfverify_reason=no_stage3_provenance_manifest_found`. **The gate
is not wrong** — its own `--selftest` passes (`PASS — 7 selftest fixture(s)
checked, gate behaves as specified`), its platform-dir glob is correct
(`stage3/*/provenance.env`, so the informational `platform=x86_64` line is
harmless), and refusing to grade an artifact whose provenance it cannot read is
the right behaviour. It correctly did NOT false-green a real stage-3 binary.

But it is currently **unreachable in practice**: the only writer of
`stage3/*/provenance.env` is `scripts/bootstrap/bootstrap-from-scratch.sh`, and
that script cannot run at all — see
`bootstrap_admission_v2_fail_closed_blocks_all_bootstraps_2026-08-17.md`;
`bootstrap_planner_v2_verify` ends in an unconditional `return 1`. So today the
gate can only ever return ERROR on a real artifact, and hand-writing the
manifest to satisfy it would be fabricating provenance. Either the admission
producer ships, or the gate needs a documented way to grade an
explicitly-declared hand-driven artifact.

## Round-10 verdict note (2026-11-06)
Defect 2 (native_all 60s default): ALREADY-FIXED - native_all/src/lib.rs no longer declares the 60s timeout; test native_build_provider_uses_compiler_sized_file_timeout pins the NativeBuildConfig default. Defect 1 (stage4 load_sources SEGV) and Defect 3 (generic-arg misparse, needs a bisect of data_ops.spl) are host-blocked / verification-pending: they need a Phase-3 stage3 binary. Command: bootstrap/stage3/<triple>/simple native-build --source src/compiler --source src/app --source src/lib --entry src/app/cli/main.spl --entry-closure --threads 4 -o build/stage4/simple

## Triage 2026-11-10 (p3-boot3 lane, assignment row 22)

**Verdict: Defect 2 SUPERSEDED (verified fixed-at-tip); Defects 1 and 3
BLOCKED-needs-grant (heavy stage-3-binary repro, compiler owners).**

Defect 2 (native_all 60s per-file timeout) — independently verified at this
lane's base: `src/compiler_rust/native_all/src/lib.rs` no longer declares a 60s
default; the embedded CLI inherits `DEFAULT_NATIVE_FILE_TIMEOUT_SECS = 300`
(`src/compiler_rust/compiler/src/pipeline/native_project/mod.rs:720,728`), and
the pinning test `native_build_provider_uses_compiler_sized_file_timeout`
(native_all/src/lib.rs:1353) asserts `NativeBuildConfig::default().file_timeout
== 300`. (Test execution requires a cargo build — heavy, not run in this lane;
source assertions verified directly.)

Defect 1 (stage-4 `load_sources` SEGV) and Defect 3 (`data_ops.spl:38`
comparison misparsed as a generic-argument list) — both owners are
`src/compiler` (outside this lane's bootstrap-script scope) and both need a
Phase-3 stage-3 binary to reproduce or clear. The misleading-message half of
Defect 3 is the diagnostic fix recorded in
`const_generic_argument_rejected_in_constructor_call_2026-08-17.md`
(RESOLUTION 2026-08-17); whether the `data_ops.spl` misparse itself persists on
the current parser is exactly what the repro below decides. No seed/release
binary exists on this Windows host to run a seed-smoke parse check without a
heavy cargo build.

Exact command for the granted lane:

```sh
bootstrap/stage3/<triple>/simple native-build --source src/compiler \
  --source src/app --source src/lib --entry src/app/cli/main.spl \
  --entry-closure --threads 4 -o build/stage4/simple
```

A clean build clears Defect 1's `load_sources` crash; a diagnostic (not SEGV)
with `data_ops.spl` in the text keeps Defect 3 open for the parser lane.

Also noted, NOT fixed here (out of lane scope): the stale ByteOrder KNOWN
BLOCKER section in `.claude/rules/bootstrap.md` this doc says should be
updated — `.claude/**` is write-protected for this lane.

## Triage 2026-11-11 (P3 boot11 lane, work/p3-boot11-20261111)

**Verdict: Defect 2 SUPERSEDED (source re-verified at this base); Defect 3
FIXED-observed (misparse does not reproduce on the current parser, seed-smoke
verified); Defect 1 BLOCKED-needs-grant — row status stays OPEN.**

- Defect 2 (native_all 60s per-file timeout): re-verified in source at this
  base — `src/compiler_rust/native_all/src/lib.rs:46` imports
  `DEFAULT_NATIVE_FILE_TIMEOUT_SECS` from the compiler pipeline
  (`src/compiler_rust/compiler/src/pipeline/native_project/mod.rs:720` = 300,
  default applied at `:728`); pinning test
  `native_build_provider_uses_compiler_sized_file_timeout`
  (`native_all/src/lib.rs:1353`) asserts `file_timeout == 300`. No 60s
  default remains. (Cargo test execution forbidden in this lane; source
  assertions verified directly — same posture as prior lanes.)
- Defect 3 (`data_ops.spl:38` comparison misparsed as a generic-argument
  list): seed-smoke at this lane's base (fresh tracked seed, build-commit
  46fe8f6b6def):
  `SIMPLE_LIB=src SIMPLE_BINARY=$PWD/bin/simple.exe bin/simple.exe compile
  src/app/office/sheets/data_ops.spl -o build/p3boot11/data_ops.smf` —
  **clean, rc=0**, no 38:18 generic-argument diagnostic; 119 KB artifact
  emitted. The current parser accepts the exact file verbatim, so the
  misparse itself is cleared on this base (the misleading-message half was
  already resolved per the sibling bug's RESOLUTION 2026-08-17). Caveat: the
  original repro was on the stage-3 self-hosted binary at a 1793-module
  closure, so the seed-smoke clears the parse path but not the exact stage-3
  scale conditions.
- Defect 1 (stage-4 `load_sources` SEGV at the 1793-module closure): still
  unverifiable here — it needs the stage-3 self-hosted binary on a POSIX
  host; a full entry-closure native build is forbidden in this lane and the
  Windows native-build hang is a known live defect (recorded, not retried).

Exact command for the granted lane (clears Defect 1 if the build survives
`load_sources`; keep Defect 3 reopened only if a `data_ops.spl` diagnostic
reappears under stage-3 scale):

```sh
bootstrap/stage3/<triple>/simple native-build --source src/compiler \
  --source src/app --source src/lib --entry src/app/cli/main.spl \
  --entry-closure --threads 4 -o build/stage4/simple
```


---

## 2026-11-13 triage (live-P3 lane l1, work/live-p3-l1-20261113, base f790f7f266e)

**Mixed disposition (confirmed)** — Defect 2 SUPERSEDED (300s timeout in `src/compiler_rust/compiler/src/pipeline/native_project/mod.rs:720,728`, no 60s default); Defect 3 FIXED-observed per boot11 seed-smoke; Defect 1 (stage-4 `load_sources` SEGV at 1793-module closure) stays OPEN-BLOCKED, needs the stage-3 self-hosted binary on a POSIX host (exact command recorded in body).

## Triage 2026-12-11 (subsystem plan 4 bootstrap-gated, a10fa9d4/sub4, base release/1.0.0 9646b50035e)

Verdict: **needs-artifact:stage4 (Defect 1 only)**. Left open. No admitted Stage 3 or Stage 4 artifact exists on this host, and a concurrent bootstrap blocked starting one.

Datapoint only, not admission evidence: on aarch64-unknown-linux-gnu, the admitted Stage 2 of pin `35861602ee8f` (an ancestor of this base) ran an UNSANCTIONED, unreceipted direct replay of the official Stage 3 argv/env. It used LLVM, dynload, `--threads 1`, `MemoryMax=48G` and entry closure `src/app/cli/main.spl`, and finished with rc=0 on 2026-12-08. It produced `/home/yoon/dev/stage3-direct-20261208/simple` (48,796,568 B, sha256 `6d4214e8b462d5c7…`; `--version` prints `Simple v1.0.0-rc.1`). Its build.log has 0 SEGV lines and complete load_sources/parse/hir/MIR phase markers. That is a Stage 2 build of the main.spl closure, not the stage3->main.spl Stage 4 shape recorded here, but it did pass load_sources over the full CLI closure.

Artifact needed to settle this record: a Stage 3 binary built from `bootstrap_main.spl`, running the recorded `native-build ... --entry src/app/cli/main.spl --entry-closure` command on a POSIX host.

## Addendum 2026-12-19 (Wave C1-B — Defect-3 spec slice, base f8a19bc9cf9)

- Fixed Defect-3 regression spec `test/01_unit/compiler/parser/comparison_chain_then_paren_group_spec.spl` (`class Limits:` `fn big() -> i64:` -> `static fn big() -> i64:`), resolving the `Limits::big()` failure noted in 2026-12-18 triage.
- Verified `test/01_unit/compiler/parser/comparison_chain_then_paren_group_spec.spl` passes **`6/6` (`rc=0`)** on BOTH Rust seed (`sha256:c5c106ccbc97...`) and admitted Stage-2 LLVM (`sha256:d49786bf6ddd...`).
- Status remains **OPEN** awaiting full `src/app/cli/main.spl` Stage-4 native-build completion (`stage=stage4`).

## Resolution 2026-12-22 — Closed on Stage-4 `p4/essentials/simple_cli` (`dd6ad615d4f`)

- **Defect 1 cleared:** `p4/essentials/simple_cli` (`src/app/cli/main.spl`, `sha256:34ed7da71c66bdcb4934b72203f8228423df1cb2bed6093c04440ca8d9e713b9`) completed `load_sources` `2383/2383` and linked `1632/1632` objects (`0` SIGSEGVs), `--version` -> `Simple v1.0.0-rc.1`, `-c 'print 6 * 7'` -> `42`.
- **Defect 2 verified fixed:** `DEFAULT_NATIVE_FILE_TIMEOUT_SECS = 300` in `src/compiler_rust/compiler/src/pipeline/native_project/mod.rs:774,782`, pinned by `src/compiler_rust/native_all/src/lib.rs:46,1355`.
- **Defect 3 verified:** `comparison_chain_then_paren_group_spec.spl` `6/6 PASS`, `parser_comparison_chain_not_generic_args_spec.spl` `6/6 PASS`, `seed compile src/app/office/sheets/data_ops.spl` `rc=0`.
- Evidence: `doc/08_tracking/evidence/rel100_open_bugfixes_2026-12-22.md`.
