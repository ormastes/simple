# Stage 4 provider ABI check uses the producer's compiled-in list so an older RC producer cannot link newer release/1.0.0 source

- **ID:** `stage4_provider_abi_producer_source_skew_2026-12-16`
- **Severity:** P1. Release blocker for any RC cut from `release/1.0.0`: no
  linux-x86_64 compiler can be produced from current source through the RC
  producer path.
- **Status:** `verification_pending`. Fix landed on `work/p15-abi-mir-20261217` (commit `e43aa62e059a128859dff20448270104e740e509`); unit reproducer and prevention specs pass, awaiting a live Stage 4 link receipt.
- **Where:** `src/compiler/70.backend/backend/stage4_symbol_closure.spl`,
  `stage4_validate_process_provider_symbol_contract` ->
  `stage4_validate_runtime_provider_symbol_contract` (about lines 767-830 at
  `4e486d0340f7`; lines 781, 825 and 834 at `c4fdecda357`).

## Symptom

Linux WSL self-hosted compiler build, run 8 (2026-12-16):

| field | value |
|---|---|
| host | WSL distro `simple-crt-check-20261212`, linux x86_64 |
| source | `4e486d0340f7c3ff98b5a56197d3e2897cff4884` |
| producer | `rc-1.0.0-rc.76` linux-x86_64 (tag commit `7f9f9bc1d5a4`), `bin/simple-runtime` sha256 `12bc11db493ed6fb9eaeb751da0df9ea994ec810af50982b7389719501e3d3a1` (receipt `compiler_sha256`) |
| command | `scripts/release/cross-compile-platform-rc.shs`, platform `linux-x86_64`, phase 4, variant `release`, composition `core-host-slim`, with `--runtime-path` backfill |
| progress | all 16 MIR shards and native codegen completed, 0 failures (~11 h, peak RSS ~14.6 GB under a 16 GB cap) |
| result | **FAILED at Stage 4 link** |

```
error: focused native-build: LLVM native linking failed: Stage4 process provider failed: Stage4 process provider definitions differ from the exact ABI: rt_browser_renderer_namespaces_active, rt_browser_renderer_preini... (102 symbols)
```

Receipt: `overall_status: failed`, `bin_status: failed`, `bin_sha256: none`.
The post-build checks (`--version`, stage, enum spec interpreter/native) did
not run (`ABORT: build failed`).

Log (kept locally, not committed):
`C:/dev/simple-linux-crt-wsl-20261212/wsl-compiler-build-console.run8-4e486d0-stage4-process-abi-skew.log`,
error at lines 232325 and 232356, receipt fields at lines 232367-232374.

## Root cause

The Stage 4 provider ABI check runs inside the **producer** compiler and
compares the runtime provider's defined symbols against the producer's
**compiled-in** expected list. Any definition that is not in that list is
rejected.

- rc.76's process-provider list has 17 symbols on ELF (13 base + 4 rt_editor_*).
- The `4e486d0` runtime defines 102 process-provider symbols; 85 of them are not
  in rc.76's list. All 102 are in `4e486d0`'s own list.

So any producer older than a runtime that adds process-provider symbols cannot
link that runtime. `stage4_symbol_closure.spl` changed about 10 times between
`rc-1.0.0-rc.76` and `release/1.0.0`
(`git log --oneline rc-1.0.0-rc.76..origin/release/1.0.0 -- <file>` = 10 at
`c4fdecda357`).

## Consequences

- No platform-wide-rc workflow run has succeeded since rc.76 (the 2026-12-12,
  2026-12-13 and 2026-12-14 runs failed or were cancelled).
- The CI `linux-x86_64-build` and `host-compiler` jobs use the same RC-producer
  path, so they are **expected** to hit the same failure (not yet observed on CI
  for this exact error).
- TODO 51 and 52 (SSR hydration on the self-hosted compiler) stay unproven; see
  `doc/08_tracking/evidence/linux_wsl_postbuild_qualification_2026-12-16.md`.

## Recovery options (none run yet)

a. **Build from the Rust seed through the sanctioned bootstrap**
   (`scripts/bootstrap/bootstrap-from-scratch.sh`), so Stage 4 is linked by a
   compiler built from the same source as the runtime. This is the only option
   that unblocks the current source without a new producer.
b. **Take the expected provider ABI from the source tree being built**, not from
   the producer's compiled-in list. This only helps producers built after the
   change lands; rc.76 keeps its baked list.
c. **Two-step build through an intermediate host compiler.** Does not work on
   its own: the intermediate is itself linked by the old producer, so it hits
   the same check.

## Fix & Verification (2026-12-17, `verification_pending`)

- **Source contract resolution:** `src/compiler/70.backend/backend/stage4_symbol_closure.spl`
  now provides `stage4_parse_process_provider_contract_from_source` and
  `*_from_source` provider validators (`process`, `sqlite_demand`, `font`,
  `memtrack`, `time`, `fork`) that parse expected/optional provider symbol lists
  from the target source tree's `stage4_symbol_closure.spl`.
- **Archive builder wiring:** `src/compiler/70.backend/backend/llvm_native_link_stage4_archives.spl`
  resolves the target `stage4_symbol_closure.spl` via
  `SIMPLE_STAGE4_SYMBOL_CLOSURE_PATH` (fail-closed if explicitly set and
  missing), `SIMPLE_MANAGED_PHASE4_SOURCE_ROOT`, `SIMPLE_PROJECT_ROOT`,
  `SIMPLE_LIB`, or relative `src/compiler/70.backend/backend/stage4_symbol_closure.spl`,
  falling back to compiled-in lists only when no target source contract is
  available while still failing closed on undeclared extra symbols or missing
  required symbols.
- **Unit evidence (`e43aa62e059a128859dff20448270104e740e509`, `linux-aarch64-seed-deployed`):**
  - Reproducer (`RED -> GREEN`, `2/2` PASS): `test/01_unit/compiler/backend/stage4_provider_abi_producer_source_skew_reproducer_spec.spl`
  - Prevention (`4/4` PASS): `test/01_unit/compiler/backend/stage4_provider_abi_producer_source_skew_prevention_spec.spl`
  - Existing Stage 4 specs (`--no-session-daemon`): `stage4_process_provider_spec.spl` (`8/8`), `stage4_final_symbol_closure_spec.spl` (`55/55`), `stage4_native_link_source_contract_spec.spl` (`11/11`).
- **Pending:** A live Stage 4 native link receipt (`scripts/release/cross-compile-platform-rc.shs`, `bin_status: ok`, real `bin_sha256`).

## Acceptance

A linux-x86_64 compiler built from current `release/1.0.0` source that links
Stage 4 (`bin_status` ok, real `bin_sha256`), answers `--version`, and reports
its stage; plus a regression that a newer runtime's extra provider definitions
do not fail a build whose expected ABI comes from the same source.
