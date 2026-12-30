# Wave 5B-1 Evidence — Full-CLI Windows Phase 3b Coordinator Observer Closure (2026-12-23)

- **Bug closed:** `native_build_coordinator_silent_death_before_link_windows_2026-12-14` (`P2`, `fixed`)
- **TODO closed:** `todo:1278` (`completed`)
- **Host / ABI:** `windows_x86_64` (`x86_64-pc-windows-msvc` / `core-c-bootstrap`, LLVM backend, Stage 3b)
- **Worktree source base:** `dea13bee85672eefd04b25bf2054f381d3c13a2d` with 2-file `1d247c1029e` Optional-return patch (`src/compiler/20.hir/return_type_interface_v1.spl`, `src/compiler/30.types/type_infer/inference_control.spl`) and 4 already-merged overlay files (`src/app/cli/native_file_worker_direct_unit_v1.spl`, `src/app/cli/worker_hir_owner_v1.spl`, `src/compiler/25.traits/trait_validation.spl`, `test/01_unit/app/cli/worker_hir_owner_v1_spec.spl`)
- **Observer wrapper:** `scripts/bootstrap/coordinator-exit-observer.shs` with Win32 DWORD exit hook

## Artifacts & SHA-256 Digests

| Artifact | Path (in `C:\dev\wt-goal-w2-bootstrap\build\phased-selfhost-p3b\`) | Bytes | SHA-256 |
|---|---|---:|---|
| Output compiler | `phase3-b\simple.exe` | 124420608 | `3D6AE5E40F8C335FC1DA88BEF8ED2955BA5F2DC9E278E28B2BE73081EB6DC9A3` |
| Prior backup | `phase3-b\simple.exe.pre-1d247c1029e.bak` | — | `D406C75BCE3496A035512B50F46C30FCDD28034B81E3389085008EDFE7B5A9AC` |
| Full-CLI observer log (passing run) | `logs\stage3-b-inc-observer.log` | 134310764+ | `B03C98498FD3999399096217B57175A8C4544ADB40B9BE06E7D494580B77CFE0` |
| Observer status (passing run) | `logs\stage3-b-inc-observer.log.status.sdn` | 185 | `2EA377D944F9233C0C206EDAB80D174C8CE6355798255A036EE3BF013560C600` |
| Observer status (attempt 1, non-silent exit 1) | `logs\stage3-b-inc-observer.attempt1.status.sdn` | 328 | `74BEF19823142C0FB8C55CBFF7FC24029C76E4E167C63ED2D02C6AAF6276D64D` |

## Passing Full-CLI Observer Receipt (`stage3-b-inc-observer.log.status.sdn`)

```sdn
phase3_coordinator_status_v1:
  state: "completed"
  phase: "P3b"
  shell_exit_status: 0
  native_exit_status: "0x00000000"
  output_target: "/c/dev/wt-goal-w2-bootstrap/build/phased-selfhost-p3b/phase3-b/simple.exe"
  output_exists: true
  silent_pre_link_death: false
  started_epoch: 1798002174
  finished_epoch: 1798037571
```

Key log receipts from `logs\stage3-b-inc-observer.log`:
- `phase=native_staged ... total=1788`
- `[mir-shard] done owner=0/1@0+fork-m54 claimed=17 passed=17 sealed_failed=0 borrow_failed=false`
- `[file-worker] done owner=0/1@0 units=55 module_scoped=true`
- `[file-worker] receipts=3576 overlap_proven=true`
- `[file-worker-coordinator] pid=19440 unix_us=1798037439049755 stage=inc_finish.end rss_kib=4461660 peak_kib=4463884`
- `[file-worker-coordinator] pid=19440 unix_us=1798037440712322 stage=link.ready rss_kib=4462080 peak_kib=4463884`

## Earlier Attempt 1 (Honest Non-Silent Failure Capture)

Preserved in `logs\stage3-b-inc-observer.attempt1.log` and `logs\stage3-b-inc-observer.attempt1.status.sdn`:
- `state: "completed"`, `phase: "P3b"`, `shell_exit_status: 1`, `native_exit_status: "0x00000001"`, `output_exists: false`, `silent_pre_link_death: false`
- `[file-worker-coordinator] pid=23184 ... stage=receipts.end`
- `[file-worker] receipts=842 overlap_proven=true`
- `[file-worker] aggregate failure exit=1 failed_modules=1367`

Even on failure, the hardened coordinator + observer eliminated the silent pre-link death signature: it flushed diagnostics, captured coordinator PID and Win32 DWORD exit status `0x00000001`, emitted `receipts=`, and exited cleanly with aggregate failure status `1`.

## Output Binary Verification

- `phase3-b\simple.exe --version`: `Simple v1.0.0-rc.1`
- Hello probe (`test/04_smoke/bootstrap_hello_world.spl` -> `build/phased-selfhost-p3b/phase3-b/hello/hello.exe`): `HELLO_COMPILE_RC=0`, `HELLO_OUT=hello`
