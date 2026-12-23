# Cross-language source/SMF actual execution mode receipt missing

**Status:** verification_pending (2026-12-23): the source receipts and the contract test pass; the SMF receipt waits for `selfhosted_run_refuses_smf_it_compiled_2026-12-23`. Evidence: `doc/08_tracking/evidence/vpclean_l4_2026-12-23.md`
Status re-verified 2026-08-17 by source inspection (triage shard 00).
execution remains required before the rows are release-admitted.

The performance harness can request `--interpret` or execute an `.smf`, but the
process emits no machine-verifiable receipt from the selected execution engine.
Command-line intent is insufficient: the run wrapper delegates, environment
selection has fallback behavior, and an `.smf` invocation does not prove which
loader ultimately executed it. Therefore source-interpreter and SMF-loader rows
remain executable blocked rows, never admitted timing evidence.

Required owner change: the CLI execution dispatcher and compiler driver must
emit an opt-in, single-line receipt after final dispatch selection, for example
`simple_execution_mode_v1 requested=<mode> actual=<mode> fallback=false`, from
the component that actually enters interpreter/JIT/SMF execution. The receipt
must be absent on pre-dispatch failure, must report every fallback, and must be
covered by positive interpreter/SMF tests plus forced-fallback and malformed
artifact negatives. The harness can then require exactly one matching receipt
per measured process and replace the two blocked rows.

Resume plan:

1. CLI/runtime owner adds the opt-in receipt at the final engine boundary.
2. Run focused positive and false-admission contracts once on an admitted
   Stage 3/4 compiler.
3. Update the harness to parse requested/actual/fallback and retain raw samples,
   p50, p95, RSS, exit status, checksum, compiler/artifact hashes.
4. Re-seal the source manifest, build a fresh admitted Stage 4, and only then
   run the final performance profile.

## 2026-08-12 implementation

The canonical pure-Simple file execution owner now emits, only when
`SIMPLE_EXECUTION_MODE_RECEIPT=1`, exactly one line with this grammar after a
successful final engine execution:

`simple_execution_mode_v1 requested=<mode> actual=<mode> fallback=<true|false>`

The CLI carries its resolved request across an optional driver process hop.
Explicit interpreter intent is propagated through the existing canonical
`SIMPLE_EXECUTION_MODE=interpret` selector. The in-process source path records
an honest fallback when a requested JIT cannot be used; the SMF path emits only
from its successful load/resolve/execute arm, so malformed artifacts remain
receipt-free. Delegating parents emit nothing because only the child knows the
actual engine.

The retained cross-language harness now admits interpreter and SMF rows only
when every measured process emits exactly one byte-exact `fallback=false`
receipt alongside the existing checksum, timing, RSS, executable hash, and
compiler provenance evidence. The focused contract covers interpreter and SMF
positive receipts, forced-fallback rejection, missing-receipt rejection, and
SMF error-arm ownership. A fresh admitted compiler is still necessary for the
runtime positives; source contracts alone do not close that verification step.

## 2026-08-17 verification (CLI lane) — implemented in source, NOT provable on this host

The receipt owner exists in current source:
`src/app/io/_CliCommands/run_commands.spl:69-75` —
`execution_mode_receipt_enabled()` gates on `SIMPLE_EXECUTION_MODE_RECEIPT == "1"`
and `emit_execution_mode_receipt()` emits exactly
`simple_execution_mode_v1 requested={requested} actual={actual} fallback={fallback_text}`
on stderr.

Empirical run: `SIMPLE_EXECUTION_MODE_RECEIPT=1 bin/simple run hello.spl` -> rc=0,
stdout `hi`, and **no receipt line**. This is NOT evidence of a defect: the
deployed `bin/simple` is the Rust bootstrap seed (it prints the
"this Rust-built Simple binary is a bootstrap seed only" banner), so the
pure-Simple `run_commands.spl` receipt path never executes. Proving the receipt
requires a self-hosted `bin/simple`, which this lane could not produce (a
bootstrap was already occupying the host).

Verdict: **STILL-OPEN (unproven)** — source implementation present, runtime
receipt not demonstrated. Do not close until re-run on an admitted Stage 3/4
self-hosted binary.

## 2026-11-11 addendum (lane intne1, batch p3-intne1-20261111) — verdict: BLOCKED (verbatim grant)

Re-probed on release/1.0.0 tip (worktree simple-p3-intne1-20261111, HEAD 79d5af6723f6):

- Receipt owner still present in source: `src/app/io/_CliCommands/run_commands.spl:69-75`
  (`execution_mode_receipt_enabled` gates on `SIMPLE_EXECUTION_MODE_RECEIPT == "1"`;
  `emit_execution_mode_receipt` writes `simple_execution_mode_v1 requested=… actual=…
  fallback=…` to stderr), with the SMF arm at :116 and the interpreter arm at :146.
- The tracked `bin/simple.exe` (build-commit 46fe8f6b6def, refreshed seed) is still a
  Rust-built seed: it prints the bootstrap-seed banner, and `strings` on the binary
  finds no `simple_execution_mode_v1`.
- Empirical probe on this host: `SIMPLE_EXECUTION_MODE_RECEIPT=1 bin/simple.exe run
  /tmp/intne1/hello.spl` -> rc=0, stdout `hi`, **no receipt line**; the seed's `run`
  is JIT-first with engine-demotion, never entering the pure-Simple `cli_run_file`
  path. A parse-error fixture likewise produced no receipt and no pure-Simple error
  arm. Same wall as the 2026-08-17 CLI lane: the pure-Simple receipt path cannot
  execute under the Rust seed.

Verbatim grant to close this row:

    # on a host with a self-hosted pure-Simple Stage 3/4 binary (NOT the Rust seed):
    cd <repo root>
    printf 'fn main():\n    print("hi")\n' > /tmp/hello.spl
    SIMPLE_EXECUTION_MODE_RECEIPT=1 bin/simple run /tmp/hello.spl 2>&1 \
        | grep 'simple_execution_mode_v1 requested=jit actual=interpreter fallback=true'
    SIMPLE_EXECUTION_MODE_RECEIPT=1 SIMPLE_EXECUTION_MODE=interpret bin/simple run /tmp/hello.spl 2>&1 \
        | grep 'simple_execution_mode_v1 requested=interpret actual=interpreter fallback=false'

Expected if the owner holds: each grep matches exactly one line, and the parse-error
fixture emits no receipt. Then flip Status to FIXED with the captured lines as
evidence.


## Update 2026-11-29

Verified on Linux (`SIMPLE_LIB=src bin/simple test ... --mode=interpreter` and shell contract test):
- `test/01_unit/scripts/cross_language_execution_mode_receipt_contract_test.shs`: `PASS: execution-mode receipt ownership and fail-closed harness admission`
- `test/01_unit/app/engine_differential_contract_spec.spl`: `14/14` passed (`outcome=OK`)
- `test/03_system/check/interpreter_packed_byte_rss_gate_contract_spec.spl`: `3/3` passed (`outcome=OK`)
- Live probe `SIMPLE_EXECUTION_MODE_RECEIPT=1 bin/simple run /tmp/p3_cli_hello.spl` printed `hi` with no receipt because `bin/simple` on this host is the Rust bootstrap seed (`f43f68c218e`).

Status updated to `fix-implemented-verification-pending` in `doc/08_tracking/bug/db/cross_language_actual_execution_mode_receipt_missing_2026-08-12.sdn` (still waiting on a deployed self-hosted Stage 3/4 `bin/simple` binary for live runtime receipt proof).

## 2026-12-18 Verification Check (`lane-7-win-verify`, `windows-x86_64`)

- **Verdict:** `verification_pending` (held) on `release/1.0.0` @ `41218f7ceb05cdf1a53cc475bae8cd2aa8f53686`.
- `sh test/01_unit/scripts/cross_language_execution_mode_receipt_contract_test.shs`: `PASS: execution-mode receipt ownership and fail-closed harness admission` (`rc=0`).
- Live Stage-4 `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run` (`rc.71`) with `SIMPLE_EXECUTION_MODE_RECEIPT=1`:
  - default mode (`hello.spl`): `rc=0`, stdout `hi`, stderr `simple_execution_mode_v1 requested=jit actual=interpreter fallback=true`.
  - `SIMPLE_EXECUTION_MODE=interpret` (`hello.spl`): `rc=0`, stdout `hi`, stderr `simple_execution_mode_v1 requested=interpreter actual=interpreter fallback=false`.
  - parse error (`bad.spl`): `rc=1`, 0 `simple_execution_mode_v1` lines emitted.
- `simple.exe run test/03_system/check/interpreter_packed_byte_rss_gate_contract_spec.spl`: `3/3 ok` (`172.74s`).
- `simple.exe run test/01_unit/app/engine_differential_contract_spec.spl`: `FAIL` (`rc=1`, `63.59s`, `rc.71` Phase 1 reports `src/app/test/engine_differential_contract.spl` empty/excluded from compilation).
- **Reason kept `verification_pending`:** `engine_differential_contract_spec.spl` fails Phase 1 on `rc.71`, SMF execution-mode receipt path was not run on Windows, and formal §9 classification + 2-spec `close_evidence` remain pending.
