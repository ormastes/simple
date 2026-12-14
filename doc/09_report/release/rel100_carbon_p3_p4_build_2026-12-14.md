# Release `1.0.0` Carbon Phase 3 / Phase 4 Build & Bug Closure Receipt (`2026-12-14`)

## 1. Campaign Scope & Merged PR Lineage (`release/1.0.0`)

All Stage I–IV code fixes, grouped TODO registration, Stage 3/4 unblocks, and parallel burndowns were reviewed with exact-head `Model: "pro"` Carbon `APPROVE_CLEAN (P0=0, P1=0)` and merged into `release/1.0.0`:

| Stage / Item | PR | Merge / Head SHA | Summary |
|---|---|---|---|
| Stage I — F1 | `#16734` | merged | MIR untyped `if`/`match` value-join slot fix + unit & acceptance SSpecs |
| Stage I — F2 | `#16738` | merged | HIR cache re-encode self-check specs & real-module codec verification |
| Stage I — F3 | `#16766` | merged | Compiler undeclared imported symbols resolution & diagnostics |
| Stage I — F4 | `#16743` | merged | `HirForwardDecl` ownership documentation & unit/system SSpecs |
| Stage I — F5 | `#16749` | merged | Clean 3 `src/` `char_int_context` warning sites + ADR-005 readiness specs |
| Stage I — F6 | `#16790` | merged | Test-only production function isolation batch 1 + acceptance SSpecs |
| Stage I — F7 | `#16771`, `#16797` | merged | Unwired extractions audit (`mcpgdb` framing, orphan-extraction ratchet gate) -> `closed` |
| Stage I — F8 | `#16755` | merged | SimpleOS `B-HOST-CLI` (`native_scalar_metadata_copy`) fix + guest `R1-R6` split |
| Stage II — TODOs | `#16801` | `ed6ded208315` | Registered grouped TODOs `1235..1243` in `doc/08_tracking/todo/todo_db.sdn` |
| Stage III — TODO 1239 | `#16877` | `d3ddf253bf3c` | `src/lib/` undeclared imports burndown (`22 -> 0`) |
| Stage III — TODO 1241 | `#16899` | `4a04d9a5664c` | `src/os/` undeclared imports burndown (`39 -> 0`) |
| Stage III — TODO 1240 | `#16946` | `e724b18e1014` | `src/app/` undeclared imports burndown (`28 -> 0`) |
| Stage III — P3a Unblock | `#16948` | `da9f1ff4844e` | `rc.76` Stage 3a compile unblock |
| Stage III — P3a Link | `#17000` | `869cdf9d27ea` | Weak `rt_package_chmod` Stage 3a link unblock |
| Stage III — TODO 1236 | `#17095` | `e36ab8d26294` | Flip `ci_default_mode()` `"warn" -> "error"` (`compiler_hir` `2.0.0 -> 2.0.1`) |
| Stage III — TODO 1237 | `#17115` | `78825b5a61db` | Remove `TODO-F1-WA-REMOVE` in `driver_source_parse_selected.spl` (`compiler_driver` `1.33.1 -> 1.33.2`) |
| Stage IV — P4a Win `nm` | `#17199` | `7579d1f5c76e` | Bound Windows Stage-4 `llvm-nm` argv batches `<= 256` & `<= 16,384` bytes (`compiler_codegen` `1.19.5 -> 1.19.6`) |
| Stage IV — F3 Test Slice | `#17284` | `8c8457f4dee6` | Clean `63` undeclared imported symbol findings across `48` compiler specs (`test/{01_unit,03_system}/compiler/**`) |
| Stage IV — F6 Residual | `#17292` | `c064c4743e8e` | Isolate/remove `12` additional zero-prod-caller `*_for_test` helpers (`11` files) |

---

## 2. `BG3` Grouped Phase 3 (`P3a -> P3b`) Evidence (`TODO 1235`)

- **Host Environment:** `windows-x86_64`
- **Producer:** `rc-1.0.0-rc.76` (`windows-x86_64`, SHA-256 `63bce82fe6d8de8f723fd9c66d47985fd67cb1fab2098ffb57f1ee1937c8d234`)
- **Builder Source SHA:** `20ef59ee27b4c08dfa79aba9b0d585eb603a12b1`
- **Duration:** `5h01m48s`
- **`P3a` Binary:** `phase3-a/simple.exe` (`114,756,096` bytes, SHA-256 `b427d48a19439b9af9b8289960a3c8257fa8fec4920670475e72a2306f2ae7c9`), Hello World `rc=0`
- **`P3b` Binary:** `phase3-b/simple.exe` (`123,349,504` bytes, SHA-256 `cf92ec19c9376b85675f75550cb3b7c9f70298caebfc4430ea7087ec802f4965`), Hello World `rc=0`
- **`P3b` `[hir-cache]` Telemetry (`F2`):** 28 shard reports — `hits=22,101`, `misses=1,746`, `stores=1,746` (**100% store rate**, vs historical `25/771`), `refused=0`, `io_failed=0`, `selfcheck_failed=0`
- **Native Repros on `New P3b`:** Positive-handle `pread` smoke, `F1`, `F3` strict imports, `F5` (`char_int_context`), and `F8` (`B-HOST-CLI` `native_scalar_metadata_copy`) — **ALL PASS**

---

## 3. `BG4` Phase 4a Strict Compile & Linked Windows Generation-4 Hosted Release CLI (`TODO 1238`)

### 3.1 `P4a` Strict `SIMPLE_BOOTSTRAP_STAGE4=1` Full-Closure Compilation
- **Builder Source SHA:** `78825b5a61db860eb285fb4aaabedf1800e8f5b7` (post `#17095` `F5` flip-to-error AND post `#17115` `F1` `TODO-F1-WA-REMOVE` workaround removal)
- **Producer:** `New P3b` (`cf92ec19c9376b85675f75550cb3b7c9f70298caebfc4430ea7087ec802f4965`)
- **Result:** **`1,742 / 1,742` modules compiled** (`1,611` `.o` objects), **`0` failed modules**, **`0` `E-BACKEND-LLVM-CONST-TYPE`**, **`0` `W/E-CHAR-INT-CONTEXT`**
- **`P4a` `[hir-cache]` Telemetry (`F2`):** 27 shard reports — `hits=21,496`, `misses=1,745`, `stores=1,745` (**100% store rate**), `refused=0`, `io_failed=0`, `selfcheck_failed=0`
- **Windows Stage-4 Link Boundary:** Fixed Windows `CreateProcessW` 32 KiB `llvm-nm` argv overflow in `#17199`. Remaining `SIMPLE_BOOTSTRAP_STAGE4=1` Windows COFF relocatable capsule projection (`B11-06`, `doc/05_design/coff_relocatable_capsule_provisional.md:96-98`) intentionally returns `Err` on Windows until its separate 16-scenario + 17.9 MB archive qualification completes.

### 3.2 Linked Windows Generation-4 Hosted Release CLI (`win-gen4-cli`, `--profile=prod --release --strip`)
- **Builder Source SHA:** `7579d1f5c76e7ef17fa4eb0190b75744f45b716d` (post `#17095`, `#17115`, `#17199`)
- **Producer:** `New P3b` (`cf92ec19c9376b85675f75550cb3b7c9f70298caebfc4430ea7087ec802f4965`)
- **Profile & Build:** `--profile=prod --release --strip --mode one-binary --runtime-bundle core-c-bootstrap` (`SIMPLE_BOOTSTRAP` & `SIMPLE_BOOTSTRAP_STAGE4` unset), `6h27m2s` (`23,222.07s`), **`exit 0`**, **`1,743 / 1,743` modules rebuilt & linked** (`completed_workers=3 failed_workers=0 failed_modules=0`)
- **Artifact:** `win-gen4-cli/bin/simple.exe` (`25,574,912` bytes / `24.39 MiB`), **`SHA-256: d3cd6cce1b86cd6529cefbc78b0c23a99fa6052389385ec3d00b9a5686a2880c`**, `--version` = `Simple v1.0.0-rc.1` (`rc=0`)
- **`Gen4` `[hir-cache]` Telemetry (`F2`):** 27 shard reports — `hits=21,576`, `misses=1,745`, `stores=1,745` (**100% store rate**), `refused=0`, `io_failed=0`, `selfcheck_failed=0`, `0` `E-BACKEND-LLVM-CONST-TYPE`, `0` `W/E-CHAR-INT-CONTEXT`

### 3.3 `New Gen4` Native AOT Repro Batch — **8 / 8 PASS**
| # | Probe | Compile RC | Run RC | Verdict & Evidence |
|---|-------|-----------:|-------:|--------------------|
| 1 | Hello World | `0` | `0` | **PASS** — `OUT='hello'` |
| 2 | `F1` (`test/fixtures/native_untyped_if_match_value_join/main.spl`) | `0` | `0` | **PASS** — clean compile & run without `TODO-F1-WA-REMOVE` |
| 3 | `F5` default-error neg (`s[i].to_i64()`, **`SIMPLE_CHAR_INT_CONTEXT` unset**) | `1` | N/A | **PASS** — rejected by default: `E-CHAR-INT-CONTEXT: a char has no integer value (\`to_i64\`)` |
| 4 | `F5` default-error pos (`s.char_code_at(i)` + `s[i].ord()`, env unset) | `0` | `0` | **PASS** — clean compile & run |
| 5 | `F3` strict neg (`SIMPLE_STRICT_IMPORTS=1`, undeclared symbol) | `1` | N/A | **PASS** — rejected with `[E-HIR-UNDECL-IMPORT-001]` |
| 6 | `F3` strict pos (`SIMPLE_STRICT_IMPORTS=1`, `CacheRootAuthorityV1`) | `0` | `0` | **PASS** — clean compile & run |
| 7 | `F8` (`test/fixtures/native_scalar_metadata_copy/main.spl`) | `0` | `0` | **PASS** — `SCALAR METADATA COPY VERDICT: PASS 3:array:2:4:array:1:2:4` |
| 8 | Positive-handle `pread` smoke (`cache_host_pread_receipt_v1` + `cache_host_pread_sealed_v2`) | `0` | `0` | **PASS** — `ROOT_HANDLE`, `PUB1 r=4 [65,66,67,68]`, `SEALED r=4 [65,66,67,68]`, `PREAD_SMOKE=PASS` |

### 3.4 Honest Self-Hosted Interpreter Finding (`win-gen4-cli/bin/simple.exe run <spec.spl>`)
Running `win-gen4-cli/bin/simple.exe run test/01_unit/compiler/scalar_metadata_copy_spec.spl` decoded the 52,414-file SCV worktree and lowered/interpreted `std.spec` via the self-hosted HIR interpreter in `308.02s`, failing with:
- `Interpret error in test.01_unit.compiler.scalar_metadata_copy_spec: field access on non-struct value at src/lib/nogc_sync_mut/spec.spl:1904:39` (`self.negated` inside `Expectation.to_contain`).
- Compiler-importing spec `test/01_unit/compiler/backend/stage4_final_requested_symbols_batch_spec.spl` exceeded the `360s` timeout in `win-gen4-cli run`.

This finding is recorded on `doc/08_tracking/bug/db/interp_frontend_gap_chain_2026-12-14.sdn` (`TODO 1461` / `TODO 1462`). Rather than substituting the Rust bootstrap seed to falsely close self-hosted `verification_pending` rows, `TODO 1227` (remaining 2-spec self-hosted `run` check after `F1` native AOT closure), `TODO 1228..1229`, and the `136` pre-triaged 2-spec `BG0-VP`/`BG3-VP`/`BG4-VP` candidates remain honestly pending until the self-hosted HIR interpreter gap chain (`TODO 1461`/`1462`) resolves.

---

## 4. Final `F1`–`F8` & Grouped TODO `1235..1243` Dispositions

| Tracked Item | Final Status | Basis |
|---|---|---|
| `F1` (`native_const_type_void_untyped_if_match_value_join_2026-12-03`) | `closed` (`fixed`) | `#16734` + `#17115` WA removed + `P4a` `1,742/1,742` + `New Gen4` (`d3cd6cce`) native repro PASS + 2-spec PASS |
| `F2` (`stage3_hir_cache_reencode_selfcheck_and_low_store_rate_2026_10_19`) | `closed` (`fixed`) | `#16738` + `P3b` `1,746/1,746` (`100%`) + `P4a` `1,745/1,745` (`100%`) + `Gen4` `1,745/1,745` (`100%`) + `0` `selfcheck_failed` + 2-spec PASS |
| `F3` (`undeclared_imported_symbols_census`) | `verification_pending` | Owned `src/{compiler,lib,app,os}` burndown complete (`1239..1241`), `#17284` (`-63` compiler spec findings), `New Gen4` strict neg/pos PASS; remaining `test/**` backlog stays tracked |
| `F4` (`t15_hir_forward_decl_target_pass_does_not_exist_2026-08-07`) | `blocked` | Blocked on C2/M4 `alias fn/me` forwarding parser grammar & MIR chain-collapse (`TODO 1242`) |
| `F5` (`text_index_char_int_context_warning_to_error_2026-11-03`) | `closed` (`fixed`) | `#16749` + `#17095` flipped to `error` + `P4a`/`Gen4` `0` hits + `New Gen4` default-error neg/pos PASS (env unset) + 2-spec PASS |
| `F6` (`test_only_functions_family_census_2026-08-04`) | `verification_pending` | Batch 1 (`#16790`) + residual slice (`#17292`, 12 `*_for_test` helpers isolated/removed) landed; umbrella census retains whole-module/Rust-seed owner-triage tail |
| `F7` (`unwired_extractions_audit_2026-08-11`) | `closed` (`fixed`) | Closed in `#16797` |
| `F8` (`simpleos_toolchain_deployment_desktop_boot_blockers_2026-08-14`) | `open` | Host `B-HOST-CLI` verified natively on `New P3b` & `New Gen4` (`d3cd6cce`); baremetal/QEMU guest `R1-R6` remain open (`TODO 1243`) |
| Grouped TODOs `1235..1241` (7 items incl. `1238` `TODO-BG4`) | `closed` (`completed`) | Full Tracking-v2 side tables + passing receipts |
| Grouped TODO `1242` | `blocked` | C2/M4 `alias fn/me` forwarding grammar |
| Grouped TODO `1243` | `open` | `BG5+-External` SimpleOS baremetal/QEMU `R1-R6` |
