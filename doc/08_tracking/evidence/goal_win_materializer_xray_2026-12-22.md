# Windows Materializer Closure & XRay `#862` CI Evidence (2026-12-22)

- **Lane:** `goal-win-lane-1` (`work/goal-win-mat-close-20261222`, base `origin/release/1.0.0` `034a1fc5c2fc5dfdd76c214fff2420c26c526a16`)
- **Verdict Summary:**
  - Bug `windows_native_checkout_symlinks_materializer_contract_2026_10_12` -> **CLOSED (`fixed`)**
  - TODO `#862` -> **kept `verification_pending`** (standalone native Windows x64 + arm64 XRay CI probes passed in run `50927532934`; full Stage 3a/3b/4 static-host compiler binary, named trace edges, and backend DLL qualification remain pending)

*(Status convention follows PR `#19236` commit `d46f2466002` and `2a24473a8e2`: `bugs_active.status=closed`, `bug_disposition.disposition=fixed`, `bug_closure=fixed, closed, 2026-12-22`, `bug_effort.state=not_applicable` with empty minute triples, resolved `bug_blockers` removed.)*

---

## 1. Bug Closure: `windows_native_checkout_symlinks_materializer_contract_2026_10_12`

### Live Hosted Windows CI Runs Verified

#### A. `windows-materializer.yml` run [`50867773970`](https://github.com/ormastes/simple/actions/runs/50867773970)
- **Workflow:** `Windows Materializer`
- **Head Branch / SHA:** `release/1.0.0` / `0c4426e055c05df080939de9aaf6add161afaaa9`
- **Status / Conclusion:** `completed` / `success` (`2026-12-21T18:19:11Z` – `2026-12-21T18:38:01Z`)
- **Job:** `157006312332` (`Windows receipt publication`, runner `windows-2025-vs2026`, `2026-12-21T18:36:19Z` – `18:38:01Z`, `completed/success`)
- **Step 3 (`Verify native receipt publication and no-replace behavior`):**
  - Executed: `sh test/01_unit/scripts/materialize_symlinks_windows_receipt_publication_test.shs`
  - Exact output (`2026-12-21T18:37:58.3109907Z`):
    `PASS: Windows receipt publication uses direct native write/flush and no-replace cleanup`
- **Diff to HEAD (`034a1fc5c2fc`):** zero diff in `scripts/setup/materialize-symlinks-windows.shs`, `scripts/bootstrap/bootstrap-materialized-startup.shs`, `.github/workflows/windows-materializer.yml`, `test/01_unit/scripts/materialize_symlinks_windows_receipt_publication_test.shs`, and `test/01_unit/scripts/windows_checkout_placeholder_contract_test.shs`.

#### B. `platform-wide-rc.yml` run [`50833650081`](https://github.com/ormastes/simple/actions/runs/50833650081) job [`156920840601`](https://github.com/ormastes/simple/actions/runs/50833650081/job/156920840601)
- **Workflow:** `Platform-Wide Cross-Compile RC`
- **Head SHA:** `4af595689489deda85d34081f67395cbf5f31844` (`release/1.0.0`)
- **Job:** `Native Windows MSVC windows-x86_64-msvc (release)` (`2026-12-21T16:41:30Z` – `2026-12-21T21:40:59Z`)
- **Materializer steps & exact log lines:**
  - Step 8 (`Materialize Windows source aliases`, `conclusion=success`):
    `2026-12-21T16:43:45.9125524Z materialize-symlinks-windows: created=56 already_ok=0 skipped_pending(target missing)=0 failed=0 strict_missing=1`
  - Cold-start bootstrap undo + strict-missing + receipt verification:
    - `2026-12-21T16:44:11.7688139Z materialize-symlinks-windows: undo: removed=56 mismatched(left alone)=0 failed=0`
    - `2026-12-21T16:44:15.9890282Z materialize-symlinks-windows: created=56 already_ok=0 skipped_pending(target missing)=0 failed=0 strict_missing=1`
    - `2026-12-21T16:44:30.0634387Z Windows materialization receipt verified: /d/a/simple/simple/build/platform-rc/cold-start-bootstrap/materialized-links/windows-materialized-links.2035.env`
  - Subsequent Stage 2 build completed (`1832 compiled, 0 cached, 0 failed`, `simple.exe` SHA-256 `9bf178e3e0fc98bc9022b71ff8ef87aa61176189a0b5dedfca48a033f51f0ce7`). The job later exited at the unrelated 14,400 s `stage2-compiler-tests` campaign deadline (see `doc/08_tracking/evidence/goal_win_ci_50833650081_closures_2026-12-22.md`).
- **Diff to HEAD (`034a1fc5c2fc`):** zero diff in `scripts/setup/materialize-symlinks-windows.shs` and `scripts/bootstrap/bootstrap-materialized-startup.shs`.

### Local Acceptance Criteria & `close_evidence` Specs

All 4 local acceptance criteria recorded PASS in `win_lane_a_20261221_*` (`doc/08_tracking/evidence/goal_win_parallel_lane_a_2026-12-22.md`), and both `close_evidence` specs are tracked on disk:
- `reproducer=test/01_unit/scripts/materializer_junction_access_spec.spl` (tracked, exists)
- `prevention=test/03_system/check/windows_symlink_checkout_guard_spec.spl` (tracked, exists)

Blocker `blk_w2_mat_unit_and_stage3` is satisfied and removed.

---

## 2. TODO `#862` Evidence: `xray-windows-native-verification.yml` Run `50927532934`

- **Workflow:** `XRay Windows native verification (experimental)`
- **Run:** [`50927532934`](https://github.com/ormastes/simple/actions/runs/50927532934)
- **Head Branch / SHA:** `release/1.0.0` / `243abe2dfbafe2b99a496300964be49a91a023b0`
- **Status / Conclusion:** `completed` / `success` (`2026-12-21T23:41:10Z` – `2026-12-22T00:21:45Z`)
- **Diff to HEAD (`034a1fc5c2fc`):** zero diff in `test/02_integration/xray` and `.github/workflows/xray-windows-native-verification.yml`.

### Job `157211323531` — Native Windows x64 security probe (`windows-2025-vs2026`, `completed/success`)
- `2026-12-22T00:20:54.0556461Z XRAY_PROBE architecture=x64 native_processor_arch=9`
- `2026-12-22T00:20:54.0557278Z XRAY_PROBE cfg_query=ok enabled=1 error=0`
- `2026-12-22T00:20:54.0557951Z XRAY_PROBE cet_query=ok enabled=0 strict=0 error=0`
- PE security metadata: `CET compatible`, `CastGuard OS determined failure mode`
- `2026-12-22T00:21:06.1353492Z XRAY_INTEGRATION cfg=ON cet_shstk=OFF`
- `2026-12-22T00:21:06.1354006Z XRAY_INTEGRATION static-enabled PASS entry=50000 exit=50000`
- `2026-12-22T00:21:06.1354727Z XRAY_INTEGRATION concurrent entry=657615 exit=666016 transitions=15000 overlapping_calls=909672600 id_errors=0 corruptions=0`
- `2026-12-22T00:21:06.1355513Z XRAY_INTEGRATION PASS native entry/exit and concurrent patching`
- `2026-12-22T00:21:07.9257862Z XRAY_ABI baseline-entry-EXPECTED-GAP lower_bad=0 upper_bad=16 upper_zero=16 mxcsr=0x1fa0 flags=preserved result=PASS`
- `2026-12-22T00:21:07.9259135Z XRAY_ABI bounded-entry-preservation lower_bad=0 upper_bad=0 upper_zero=0 mxcsr=0x1f80 flags=preserved result=PASS`
- `2026-12-22T00:21:07.9260403Z XRAY_ABI baseline-exit-EXPECTED-GAP lower_bad=0 upper_bad=16 upper_zero=16 mxcsr=0x1fa0 flags=preserved result=PASS`
- `2026-12-22T00:21:07.9261636Z XRAY_ABI bounded-exit-preservation lower_bad=0 upper_bad=0 upper_zero=0 mxcsr=0x1f80 flags=preserved result=PASS`
- `2026-12-22T00:21:07.9262675Z XRAY_ABI dispatch entries=2 exits=2 bad_id_or_kind=0 result=PASS`
- `2026-12-22T00:21:07.9263727Z XRAY_ABI PASS: baseline defect reproduced; bounded YMM/MXCSR remedy verified`
- `2026-12-22T00:21:10.0650370Z SECURITY_CHILD case=cfg-positive launched=1 create_error=0 exit=0x00000000 timeout=0 cfg_reject=0 cet_reject=0 pac_reject=0`
- `2026-12-22T00:21:10.0653409Z SECURITY_CHILD case=cfg-negative launched=1 create_error=0 exit=0xc0000409 timeout=0 cfg_reject=1 cet_reject=0 pac_reject=0`
- `2026-12-22T00:21:10.0654413Z SECURITY_RESULT cfg=ENFORCEMENT_PASS`
- `2026-12-22T00:21:10.0657818Z SECURITY_RESULT cet=UNAVAILABLE_NOT_PROVEN require_native=0` (`cet-positive`/`cet-negative` exited `0x0000004d`)

### Job `157211323975` — Native Windows arm64 security probe (`windows-11-vs2026-arm64`, `completed/success`)
- `2026-12-22T00:21:21.5944985Z XRAY_PROBE architecture=arm64 native_processor_arch=12`
- `2026-12-22T00:21:21.5945497Z XRAY_PROBE cfg_query=ok enabled=1 error=0`
- `2026-12-22T00:21:21.5945911Z XRAY_PROBE cet_query=failed enabled=0 strict=0 error=50`
- PE security metadata: `CF instrumented`, `FID table present`, `CastGuard OS determined failure mode`
- `2026-12-22T00:21:35.3636901Z XRAY_INTEGRATION cfg=ON cet_shstk=UNKNOWN`
- `2026-12-22T00:21:35.3637315Z XRAY_INTEGRATION static-enabled PASS entry=50000 exit=50000`
- `2026-12-22T00:21:35.3637940Z XRAY_INTEGRATION concurrent entry=687992 exit=662051 transitions=15000 overlapping_calls=1182888296 id_errors=0 corruptions=0`
- `2026-12-22T00:21:35.3638546Z XRAY_INTEGRATION PASS native entry/exit and concurrent patching`
- Step 6 (`Check x64 full YMM and MXCSR state regression`): `skipped` (x64-only)
- `2026-12-22T00:21:38.4402697Z SECURITY_CHILD case=cfg-positive launched=1 create_error=0 exit=0x00000000 timeout=0 cfg_reject=0 cet_reject=0 pac_reject=0`
- `2026-12-22T00:21:38.4405622Z SECURITY_CHILD case=cfg-negative launched=1 create_error=0 exit=0xc0000409 timeout=0 cfg_reject=1 cet_reject=0 pac_reject=0`
- `2026-12-22T00:21:38.4406303Z SECURITY_RESULT cfg=ENFORCEMENT_PASS`
- `2026-12-22T00:21:38.4406935Z SECURITY_CHILD case=pac-positive launched=1 create_error=0 exit=0x00000000 timeout=0 cfg_reject=0 cet_reject=0 pac_reject=0`
- `2026-12-22T00:21:38.4412359Z SECURITY_CHILD case=pac-negative launched=1 create_error=0 exit=0xc0000409 timeout=0 cfg_reject=0 cet_reject=0 pac_reject=1`
- `2026-12-22T00:21:38.4412927Z SECURITY_RESULT pac=ENFORCEMENT_PASS require_native=0`

### Why TODO `#862` Remains `verification_pending`

Run `50927532934` validates standalone C++/LLVM IR XRay sleds, x64 bounded YMM/MXCSR preservation, and process-isolated CFG/PAC mitigation enforcement under `test/02_integration/xray/`. It does **not** run or qualify the Simple Stage 3a/3b/4 static-host compiler binary, native Hello with named trace edges, or dynamic loading of the C/Wasm/Vulkan/CUDA/HIP/OpenCL/Lean/Lua/VHDL backend DLLs. Accordingly, TODO `#862` remains `verification_pending` and no `pass` receipt is attached to `crit_s2w1l1b_862_win_phase3_4`.
