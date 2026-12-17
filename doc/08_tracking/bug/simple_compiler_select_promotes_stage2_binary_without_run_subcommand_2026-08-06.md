# simple_compiler_select promotes a stage-2 binary with no `run` subcommand (and segfaults twice on the way)

- **Date:** 2026-08-06
- **Status:** CLOSED — fixed and verified on `linux_aarch64` (2026-12-18, `carbon-p2w6`)
- **Found by:** guard-wiring fail-open follow-up (`6ad2cda325c`), while making
  `check-riscv-fpga-sidecar-contract.shs` report its failures instead of dying
  silently.
- **Scope:** `scripts/lib/simple-compiler-select.shs`, the deployed binaries
  under `bin/release/` and `build/bootstrap/stage2/`. NOT a RISC-V problem.

## Symptom

Three guard scripts were filed in
`doc/08_tracking/bug/guard_wiring_optout_false_exemptions_2026-08-06.md` as RED
with a shared root cause labelled "riscv-fpga-sidecar-contract self-test". That
label was wrong twice over. The self-test failure was a non-hermetic fixture
(fixed in `6ad2cda325c`), and behind it sat this, which is not riscv-specific:

```
$ sh scripts/check/check-riscv-fpga-sidecar-contract.shs
STATUS: FAIL riscv-fpga-sidecar-contract reason=bundle-generation-failed
  out=.../build/riscv_fpga_sidecar_contract/default exit=1
  compiler=.../build/bootstrap/stage2/x86_64-unknown-linux-gnu/simple
-- generator stdout --
error: unknown command 'run'
```

## Root cause

`simple_compiler_select` returns
`build/bootstrap/stage2/x86_64-unknown-linux-gnu/simple`, and that binary has
no `run` subcommand:

```
$ build/bootstrap/stage2/x86_64-unknown-linux-gnu/simple run --help
error: unknown command 'run'
```

So every guard that selects a compiler this way and then invokes
`"$SIMPLE_BIN" run <script>.spl` fails, regardless of what it is checking.

Two further facts found while probing, each its own defect:

1. **`simple_compiler_select` prints `Segmentation fault` TWICE on stderr and
   still returns a path with exit 0.** The selector is crashing candidates
   during its probe and reporting success. A positive-capability probe that
   segfaults its candidates must not then promote one of them.

2. **`bin/release/simple` is a 2181-byte wrapper that refuses to run**:
   `error: refusing non-production Simple runtime:
   bin/release/x86_64-unknown-linux-gnu/simple`. This is what made the sidecar
   self-test non-hermetic — the wrapper's nonzero exit put the seed-identity
   probe into its fail-closed branch, so the real self-hosted binary was
   classified as a Rust seed. Related prior art:
   `reference_live_bin_simple_lost_all_subcommands_2026-08-01`.

## Why this is filed and not fixed

The fix is in the bootstrap / compiler-deployment lane, which was active with a
Stage-3 investigation at the time. Working around it inside the guard scripts
would mean either selecting a different binary or skipping the generation step
— both would weaken the gates to get green, which repo policy forbids. The
guards now report the failure loudly and precisely instead.

## Affected gates

- `check-riscv-fpga-sidecar-contract.shs` — main path
- `check-riscv-formal-dual-track.shs` — via the above
- `check-riscv-rtl-sby-proof.shs` — via the above
  (`reason=sidecar-contract-failed`)
- `check-simpleos-byl-sby-artifacts.shs` — **now GREEN**; it was red only on
  the non-hermetic self-test, not on this.

Any other guard doing `simple_compiler_select` + `"$SIMPLE_BIN" run` is
presumably affected; that set has not been enumerated here.

## Repro

```sh
sh -c '. scripts/lib/simple-compiler-select.shs; simple_compiler_select --root "$PWD" --quiet'
# -> Segmentation fault (x2 on stderr), then the stage2 path, exit 0
build/bootstrap/stage2/x86_64-unknown-linux-gnu/simple run --help
# -> error: unknown command 'run'
```

## Amendment 2026-08-06 (app/i18n lane, seed-path evidence)

**Claim 1 above ("segfaults twice and still returns exit 0") is WRONG — retracted.**
The two bare `Segmentation fault` lines are the probe *working*. The selector's
own `--self-test` predicts rc=139 on exactly two candidates it must reject —
`bootstrap/stage3/x86_64-unknown-linux-gnu/simple` and `bootstrap/stage2/simple`
— and those are the two crashes observed. A probe that kills a known-bad
candidate and then promotes a surviving one is fail-CLOSED behaviour, not a
defect. Exit 0 with a path on stdout is the documented success contract.

**The real defect is a contract divergence, and it is worse than filed.**
The file header (lines 35-41) states the core tier means *"a host compiler that
can run a .spl"*. The probe never tests `run`: its ladder is `check p.spl` then
`native-build --entry p.spl`. So the tier advertises a capability it does not
measure, and callers doing `"$SIMPLE_BIN" run <script>.spl` get the promoted
binary's `error: unknown command 'run'` instead of a selection failure.

**New fact not in the original report: NO staged binary in this tree implements
`run` at all.** Measured on every default candidate:

| candidate | `run --help` |
|---|---|
| `bootstrap/stage3/x86_64-unknown-linux-gnu/simple` | `error: unknown command 'run'` |
| `bootstrap/stage3/simple` | `error: unknown command 'run'` |
| `build/bootstrap/stage2/x86_64-unknown-linux-gnu/simple` | `error: unknown command 'run'` |
| `bootstrap/stage2/simple` | `error: unknown command 'run'` |
| `release/x86_64-unknown-linux-gnu/simple` | SIGSEGV (core dumped) |
| `bin/release/*-unknown-simpleos/simple` | SIGSEGV / cross-target |
| `bin/release/x86_64-unknown-linux-gnu/simple` | works — but it is the Rust seed, rejected by identity |

Root cause of the absence: `src/app/cli/bootstrap_main.spl:449-484` is the
staged compilers' `main`. It dispatches `native-build`, `compile`, `--version`
and `--help`, and nothing else — `run` was never part of the bootstrap CLI.

Consequence: the **19** scripts that call `simple_compiler_select` and then
`"$SIMPLE_BIN" run` are structurally red regardless of which candidate is
promoted. Changing the selector cannot make them green; there is no binary for
it to find. Fix options, none of which belong to a guard-script lane:

1. Add `run` to `src/app/cli/bootstrap_main.spl` (then rebuild stage2/stage3).
2. Give the selector an explicit `--require run` tier AND wire the 19 callers,
   so they fail early with "no compiler can run a .spl" instead of late with
   "unknown command 'run'".

Option 2 alone is honesty, not a fix. Option 1 is the actual repair.

**Not attempted here** because verifying either requires a stage2/stage3
rebuild, and two Stage 3 builds were already live on this host.

## Triage 2026-09-13 (BUGFIX-10 fanout)

Root cause is pinned to `src/app/cli/bootstrap_main.spl:449-484` (the staged
bootstrap CLI's dispatch never included `run`), with the fix requiring a
stage2/stage3 rebuild to verify — explicitly out of scope for this lane
(no bootstrap runs here) and the record's own two prior attempts both
stopped for the same reason. Confirmed the dispatch table still has no
`run` case:
149:        elif arg == "native-build":
168:    worker_marker == "1" and args.len() >= 3 and args[1] == "run" and
193:    if arg == "--help" or arg == "-h" or arg == "--list-optimizations":
256:        if arg == "native-build":
353:    if removed_bundle == "--help" or removed_bundle == "-h":
610:    if first == "run" and native_worker_marker == "1" and argc >= 3:
616:    if first == "native-build":
618:    if first.len() == 9 and first.starts_with("--version"):
621:    if first.len() == 6 and first.starts_with("--help"):
633:    if first.len() == 7 and first.starts_with("compile"):

No `run` case present, confirming the defect is still live. Left OPEN;
direction unchanged (option 1: add `run` to bootstrap_main.spl's dispatch,
then rebuild stage2/stage3 to verify — a bootstrap redeploy, not a lane
edit).
## Triage 2026-09-13

Architectural gap: the bootstrap CLI (src/app/cli/bootstrap_main.spl)
never implemented a `run` subcommand at all -- confirmed no staged
binary in the tree has one. 19 scripts call simple_compiler_select and
assume `run` exists. Adding `run` to the bootstrap CLI is a real
feature addition affecting the bootstrap-deployment lane, explicitly
filed as "needs a bootstrap/compiler-deployment owner" rather than a
guard-script fix. Out of this lane's scope. Leaving OPEN.

## 2026-12-18 Fix & Closure (`carbon-p2w6`, `linux_aarch64`)

Closed at `CODE_SHA=b32712e0ec762c765d3f6b4bffde08c02d2d9143`:

- Updated `scripts/lib/simple-compiler-select.shs`: defaulted `_scs_storage_root` to `${SIMPLE_WORKTREE_STORAGE_ROOT:-${TMPDIR:-/tmp}}`, raised `SIMPLE_COMPILER_PROBE_TIMEOUT` to `60`s (Stage-3 `simple-p3` cold compile takes ~43.6s), added SCV repo-context fallback on `test/04_smoke/bootstrap_hello_world.spl --source test/04_smoke --threads 2`, and fixed `simple_compiler_can_run` probe to `fn main() -> i64:`.
- Updated `scripts/qemu/check_simpleos_riscv_telnet_serial.shs:76` to pass `--require-run`.
- Added behavior prevention spec `test/01_unit/scripts/simple_compiler_select_behavior_spec.spl` (3/3 PASS) and expanded `test/01_unit/scripts/compiler_select_require_run_spec.spl` (2/2 PASS).
- Verified `--self-test` (`PASS -- 4 discrimination(s) checked`), `simple_runtime_provenance_selection_test.shs` (without `SIMPLE_WORKTREE_STORAGE_ROOT`), `simpleos_matrix_inventory_test.shs` (10 cases), `simpleos_server_payload_compiler_admission_test.shs`, and Stage-2 `9320c88e` + Stage-3 `simple-p3` `--require-run` (`rc=0`).

