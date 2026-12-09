# Simple Container — remaining work

**Date:** 2026-11-29 (updated from 2026-11-26)
**Parent plan:** `doc/03_plan/platform/container/simple_container_improvement.md`
**Host:** Windows 11 Pro 10.0.26300 (Insider build). Items needing another host are marked.

## Landed

| PR | Scope |
|---|---|
| #11818 | Increment 1: hash policy, immutable object store, capability report and lifecycle journal contracts |
| #11839 | Lane 0 hardening of the increment 1 store (atomic root CAS, fail-closed GC) |
| #11854 | Lane A: SCV adapter onto the shared store |
| #11864 | Lane B: `storage_view_v1` |
| #11901 | Increment 3 lane C (`scv store-init` opt-in, end-to-end `scv gc` spec) |
| #11926, #11932 | Pure-Simple container architecture, SOSIX containment, and pure backend contracts (P0) |
| #11946 | Windows Docker backend live process-isolation run (`nanoserver:ltsc2025`) |
| #12115-#12144 | Store hardening, view conflicts, GC quarantine restore, `rt_dir_sync`, root claim compaction, SCV gc per-run owner |
| #12282 | Session doc reconcile (`476`/`477`/`479` closed, strict-use count `18 -> 7`) |
| #12283 | Increment 4 A1: held pure container on Windows job objects (`hold_running`) |
| #12284 | AppContainer confinement probe over `sosix_app_sandbox_run_v1` (evidence only) |
| #12318 | Engine-group residue edges |
| #12332 | Increment 4 A2: `view_share_v1` sealed hard-linked base, root retire, single-process commit probe |
| #12356 | Typed attempt parse in `pure_adapter_v1` |
| #12540 | Item 4 (todo 471): Windows AppContainer real `filesystem_confinement` flip (`pure_appcontainer_runtime_v1.spl`) |
| #12541 | Item 3 (todo 470) + Item 2 (todo 469): Lane D `storage_view_v1` bound into Windows Docker (`docker_storage_view_bind_v1.spl`) |
| #12544 | Item 1 (todo 468): Increment 4 two-container concurrent shared-base vs private-copy memory comparison + capability diff |
| #12546 | Phase 5 Windows benchmark: Pure-Simple AppContainer (`1,755 ms` median) vs Native Windows Docker (`9,038 ms` median, `5.15x`) |
| b72ad02ccaa | Linux/FreeBSD/SimpleOS containment providers, orchestrator and `shs` lanes, `check-simpleos-container-n4-ovmf.shs` QEMU lane (code landing; host/QEMU verification evidence still owed, todo 472-474) |

## In flight

- `work/container-reflink-20261206` (worktree `C:/dev/keep/container-reflink`): ReFS / Dev Drive block clone (`rt_file_clone_extents` + Simple twin), the deferred A2 follow-up from item 1. See the A2 notes below.

## Remaining work

Each item has an owner-host requirement and the evidence that closes it.
Tracked in `doc/08_tracking/todo/todo_db.sdn` (rows 468-480).

### 1. Increment 4 — pure-Simple Windows backend (Windows host) — DONE (todo 468 closed: #12283, #12332, #12544)
`SimpleContainerOwnerV2.PureSimple` behind SimpleContainer.
- Job object with the Lane E memory cap.
- One `storage_view_v1` per container: create, stop-save, remove-destroy.
- Base files shared from store objects by NTFS hardlink marked read-only (plus ACL), or ReFS / Dev Drive block clone for copy-on-write.
- Shared-memory measurement: per-container commit with vs without a shared base. File-backed read-only pages share the page cache and are not commit-charged.
- The capability report claims only measured fields; `filesystem_confinement` stays `false`.
- Acceptance: a spec plus a transcript showing create/stop/remove leaves no residue, hardlink share verified (same file id), commit-charge numbers for both cases, capability report diffed against measurements.
- **A1 delivered (2026-11-28, branch `work/container-inc4-jobobject-20261128`):** the plan's `SimpleContainerOwnerV2.PureSimple` is the existing `SimpleContainerOwnerV2.Pure` (P4) owner; no second enum case was added. `PureContainerOwnerPolicyV1.hold_running` (default off, one-shot behaviour unchanged) makes `create` prepare the container's storage view, `start` launch the child in the Lane E job (memory cap from `limits.memory`) and return while it runs, `stop` cancel and collect the job (tree proven empty, handle closed), and `destroy` stop a still-running job first, then remove view and scratch. `pure_runtime_v1` is split at the lease (`_begin_v1` / `_stop_v1` / `_finish_v1`; `_execute_v1` = begin + wait + finish). `windows_process_memory_limit_v1` reads the limit back from the live job. Spec: `test/03_system/app/container/feature/pure_job_container_v1_spec.spl` (3/3). `filesystem_confinement` stays `false` (asserted). A2 seam: `store`, `view_root`, `base_root`, `quota` in the policy flow untouched into `_prepare_v1` (view create / `rootfs_materialize_v1`); hardlink/clone base and commit measurement plug in there.
  A1 limits (documented, not fixed): (a) a crash between `_begin_v1` and `_finish_v1` strands the job's view and scratch; a retry hits attempt-exists and `recover` is unsupported, so the attempt dirs must be removed by hand. (b) The wall limit is enforced only inside the owner's poll, so a held job is killed at its deadline when inspect/wait/stop next polls, not asynchronously. (c) `close` refuses (`container-api-pure-container-resources-held`) while any record owns a job, view or scratch; stop then destroy first. (d) An exited child is observed by inspect/wait (RUNNING to EXITED); the view stays until destroy.
- **A2 delivered (2026-11-28, storage view + sealed hardlinked base + measurement; wired into the one-shot owner by `pure_runtime_v1`):**
  - `src/lib/nogc_sync_mut/container/view_share_v1.spl` is the single owner of the view dir and the pin id. `container_view_create_v1` (view, `lower/` of store-object hard links, sealed read-only; a failure after the view exists cleans up inside), `container_view_stop_v1` (save `upper/` over the base as root `container.<id>`; the prefix keeps it out of the base-root namespace and create refuses a base root that starts with `container.`), `container_view_remove_v1` (dematerialize, destroy, delete the view dir, zero residue required, pin matched by exact id), `container_view_verify_share_v1` (same file id; the read-only attribute is READ first and a write is only attempted through a name that already reads back read-only, so an unsealed view is never corrupted by the proof).
  - `pure_runtime_v1` calls create in `_prepare_v1` and remove in `_teardown_v1` (so destroy also retires the container root). Stop-save is `_save_view_v1`, called by the adapter only on a real `stop` (never on destroy) once the job is terminal, and when `_refresh` observes a naturally exited child. A failed save is surfaced as a blocked stop with `pure-container-stop-save-failed: <reason>`, the container stays stopped with `upper/` kept, and the stop can be retried; `pure_job_container_v1_spec` forces the failure. The one-shot `pure_container_run_v1` path is unchanged and does not save.
  - Seal: Windows `file_seal_readonly` cannot seal (runtime chmod is a no-op), so the seal is one `attrib +R <lower>\* /S`, then verified by `file_seal_readonly`'s mode read-back. The attribute is per file, so it covers the store object too; a write through either name fails, and GC plus `dir_remove_all` still work on sealed files (spec collects a sealed orphan). File id is `fsutil file queryfileid` (works unelevated). `attrib.exe`, `fsutil.exe` and `powershell.exe` are called by absolute `%SystemRoot%\System32` path (process_run searches the working directory first).
  - **Named gap (SOSIX):** the seal and the file id still go through external tools (`attrib.exe`, `fsutil.exe`, by absolute System32 path, refused when there is no drive-rooted `SystemRoot`), and the commit probe uses `powershell.exe`. The SOSIX-pure form is `SetFileAttributesW` for the seal and `GetFileInformationByHandleEx(FileIdInfo)` for the id, using the `@abi("system")` extern pattern of `windows_process_owner_abi.spl`; not done here because that module is outside the builder closure until native qualification and needs wide-string and buffer plumbing. Also still direct, not through SOSIX: `view_share_v1` and `view_commit_probe_v1` import `io.process_ops`, `io.file_ops`, `io.dir_ops`, `io_runtime.env_get` and `fs.host_path` directly (as `storage_view_v1` and `rootfs_materialize_v1` already do).
  - **Root retire (owner decision taken):** `immutable_store_v1_retire_root` tombstones every file of a root under `roots/` (pointer first, then claims and floors) into `staging/rootret-*` and deletes the tomb, so GC reclaims its objects and the name is publishable again from generation 0; idempotent (`root-missing`), crash-safe like pin release. `container_view_remove_v1` retires `container.<id>`. The caller must be the root's only writer.
  - ACL: not added; the read-only attribute already refuses writes and the existing read grant / integrity label stay as in `pure_simple_container.md` 4.4.
  - ReFS / Dev Drive block clone: IMPLEMENTED (2026-12-06, branch `work/container-reflink-20261206`): `rt_file_clone_extents` (Windows `FSCTL_DUPLICATE_EXTENTS_TO_FILE`, Linux `FICLONE`, macOS `clonefile`) with C twins (`runtime_native.c`, weak `runtime.c`, `runtime_win_excl_file.h`), the Rust runtime twin plus seed registrations (symbols, codegen, interpreter extern), the self-hosted ABI entry in `text_extern_abi.spl`, and `file_clone_extents` in `file_ops.spl`. `sosix_fs_link_readonly_v1` now tries the block clone between a failed hard link and the byte copy when `allow_copy` is set (status stays `copied`: a clone is a private copy-on-write copy). Evidence on this host: C selfcheck `rt_win_excl_file_selfcheck` 22/22 on NTFS (clone refused with no residue, existing destination never overwritten, missing/directory/junction sources refused); Rust unit test `file_clone_extents_matches_the_share_contract`; `readonly_share_v1_spec` +4 examples. This host has no ReFS/Dev Drive volume, so the clone-success arm is asserted by invariant (identical bytes when the volume clones, no residue when it refuses); a positive clone transcript is owed on a ReFS/Dev Drive, btrfs/XFS or APFS host. Native-build smoke of the new extern is owed until the self-hosted binary is redeployed (todo 935); the deployed binary predates the extern.
  - Measurement, honestly labelled: it compares ONE hard-linked lower file consumed two ways, not a shared base against an unshared one. `view_commit_probe_v1.spl`, seed `simple-local-20261127l`, 8 MiB file, one child process per sample, PrivateMemorySize64 = commit charge, tiny-file control of the same mode subtracted. Mapped read-only (file-backed view, all pages touched): net commit **-28672 B (~0)**, working set +8.08 MB of page cache. Read into the process heap: net commit **+8392704 B (~8.00 MiB)**, working set +8.99 MB. This shows file-backed read-only pages are not commit charged; it does not measure the page-cache saving from two containers sharing one file versus each holding a private copy (not measured).

- **Two-container concurrent comparison + capability diff delivered (2026-11-29, PR #12544):** `view_commit_probe_v1.spl` adds `container_compare_two_containers_memory_v1`, spawning two concurrent child processes holding 8 MiB payloads simultaneously (`ready`/`release` sync). Spec `test/03_system/app/container/feature/pure_container_shared_memory_v1_spec.spl` (2/2, 0 skipped on Windows 11 Pro 10.0.26300) verifies identical NTFS file IDs across store object, `ctr-a/lower/big.bin`, and `ctr-b/lower/big.bin` (`same_file_id=3`, `read_only=3`, `write_refused=3`), measures `shared_base` commit delta `110,592 B` (`57,344 B` + `53,248 B`) vs `private_unshared` commit delta `16,838,656 B` (`8,421,376 B` + `8,417,280 B`; `16,728,064 B` saved), diffs all 20 `ContainerCapabilityReportV1` fields (`readonly_file_backing_reuse=true`, `filesystem_confinement=false` for job+restricted-token), and removes both views with zero residue. Note: on non-default agent desktop `WinSta0\exebox-*`, `pure_job_container_v1_spec.spl` hits `0xC0000142` (`STATUS_DLL_INIT_FAILED`) on `user32.dll`-linked child binaries under `windows-job+restricted-token`.

### 2. Windows Docker process-isolation lane (Windows host, admin) — DONE (todo 469 closed: #11946, #12541)
- Native Windows Docker Engine `29.10.1` (`npipe:////./pipe/docker_engine`, no WSL, no Docker Desktop) installed and running on Windows 11 Pro `10.0.26300`, with image `mcr.microsoft.com/windows/nanoserver:ltsc2025` (`sha256:b911cb54b918`, `OsVersion 10.0.26100.33828`).
- `docker_contract_v1.spl` pins the verified `26300` / `10.0.26100.33828` build pair under `--isolation=process`.
- Live verification re-confirmed (2026-11-29, PR #12541): `test/03_system/app/orchestrator/feature/windows_docker_live_process_spec.spl` **1 passed, 0 failed, 0 skipped**, `docker ps -a` empty.

### 3. Lane D — storage_view bound into Docker/Podman — DONE on Windows (todo 470 closed: #12541)
- `src/lib/nogc_async_mut/container/providers/windows/docker_storage_view_bind_v1.spl` binds a per-container `storage_view_v1` `upper` directory under `policy.workspace_root` into Windows Docker `--isolation=process` (`windows_docker_bound_view_prepare_v1`, `windows_docker_bound_view_mount_v1`, `windows_docker_bound_view_save_on_stop_v1`, `windows_docker_bound_view_destroy_v1`), granting `*S-1-5-32-545:(OI)(CI)M` strictly on the ephemeral `upper` directory via `%SystemRoot%\System32\icacls.exe`.
- Live spec `test/03_system/app/container/feature/windows_docker_storage_view_bind_v1_spec.spl` (**3 passed, 0 failed, 0 skipped** on 2026-11-29, PR #12541): creates bound view, runs `nanoserver:ltsc2025` writing `C:\workspace\written.txt`, commits `container.<id>` into the immutable store on stop, destroys container + view, and confirms zero residue (`docker ps -a` empty, `container_view_residue_v1 == 0`, `container.<id>` root retired).

### 4. Windows AppContainer filesystem confinement (Windows host) — DONE (todo 471 closed: #12284, #12540)
- Evidence probe landed in PR #12284 (`app_container_confinement_probe_v1.spl`), and real confinement flip landed in **PR #12540** (2026-11-29):
  - `src/lib/common/contracts/container/pure_backend_v1.spl`: added `read_confinement_observed: ContainerCapabilityFlagV1` (default `false`) and `pure_container_evidence_with_read_confinement_v1`. `pure_container_capability_report_v1` sets `filesystem_confinement = write_confinement and (read_confinement and read_confinement_observed)` — staying `false` on `windows-job+restricted-token` and when `read_confinement_observed` is `false`.
  - `src/lib/nogc_sync_mut/container/pure_appcontainer_runtime_v1.spl`: qualifies (`pure_appcontainer_qualify_v1`) via `windows_appcontainer_confinement_probe_run_v1` and runs workloads (`pure_appcontainer_run_v1`) through `sosix_app_sandbox_run_v1` backed by `container_view_create_v1` / `container_view_remove_v1` with fail-closed admission.
  - Specs (2026-11-29, PR #12540): `test/01_unit/lib/common/contracts/container/pure_backend_v1_spec.spl` (**21/21**) and `test/03_system/app/container/feature/pure_appcontainer_confinement_v1_spec.spl` (**6/6, 0 skipped** on Windows using staged `KERNEL32`-only `probe.exe` over immutable store view, proving positive inside read/upper write, negative outside read exit `5` while host reads before/after, admission refusal on unqualified/unobserved evidence, and zero residue).

### 5. Other hosts (blocked from this Windows host) & Phase 5 benchmarks
- **Phase 5 Windows benchmark — DONE (2026-11-29, PR #12546):** `test/03_system/app/container/feature/windows_container_benchmark_v1_spec.spl` (**4/4, 0 skipped**) and `doc/09_report/simple_container_windows_benchmark_20261129.md` benchmark 3 iterations each on Windows 11 Pro `10.0.26300`: Pure-Simple AppContainer (`pure_appcontainer_run_v1` with `KERNEL32`-only `probe.exe` over `ImmutableStoreV1`/`StorageViewV1`) min/median/max `1,407 / 1,755 / 2,329 ms` vs Native Windows Docker (`nanoserver:ltsc2025`, `--isolation=process`) `8,859 / 9,038 / 11,536 ms` (**5.15×** faster median, zero residue).
- **Cross-host code landed (2026-12-05, `b72ad02ccaa`):** Linux namespaces/cgroups containment (`sosix/linux/containment_v1.spl`, `contain_canary_probe_linux.spl`, `providers/linux/`), FreeBSD jail (`sosix/freebsd/*`, `providers/freebsd/jail_runtime_v1.spl`, `providers/freebsd/simple_container_adapter_v2.spl`), SimpleOS containment (`sosix/simpleos/*`), and the QEMU check lanes `check-simpleos-container-n4-ovmf.shs` / `check-linux-orchestrator-host-qemu.shs`. This is a code landing, not host evidence: serial/SSH transcripts per the board evidence bar are still owed, QEMU is not installed on this Windows host, and the macOS Seatbelt lane is unchanged by that commit.
- **Blocked on other hosts / QEMU (`todo 472`, `todo 473`, `todo 474` cross-host):**
  - Linux namespaces/cgroups + Podman, macOS Seatbelt, FreeBSD jail: run on those hosts or the repo QEMU lanes (QEMU not installed on this Windows host).
  - Phase 3 SimpleOS page sharing: needs the SimpleOS QEMU real-firmware lane plus a board, per `.claude/rules/board-runnable.md`.
  - Cross-host Phase 5 benchmarks (Linux Podman/overlayfs, macOS, FreeBSD, SimpleOS).
  - Acceptance: serial/SSH transcripts with host identity, per the board evidence bar.

### 6. Tooling limits (not container work, but they gate verification)
- Single-file `simple check` cannot resolve std module surfaces on Windows; the baseline `src/lib/scv/store.spl` fails identically.
- `check-io-runtime-facade-imports.shs` runs more than 40 minutes (rc=124).

### 7. P2 backlog
Carried by reference, not duplicated: see the "Open (P2, next increment)" list in `doc/03_plan/platform/container/simple_container_improvement.md`.

### 8. Open at session close (2026-11-27)
Landed this run on `release/1.0.0`: #12115-#12143 (store hardening, view conflicts, GC quarantine restore, `rt_dir_sync`, root claim compaction, SCV gc per-run owner). Items below marked DONE are closed; the rest are tracked in `doc/08_tracking/todo/todo_db.sdn`:
- DONE (2026-11-28, todo 476 closed, 951bdc66a8e): keep-marked pin tombs and `pins/<id>.r<n>` restored pins are listed and reclaimed by their owner.
- DONE (2026-11-28, todo 477 closed, 6c590d005e9 + 64a2eb08ce6): unmarked `scv-gc:` pins of dead runs are reclaimed via a per-run liveness record, not pin age.
- DONE (2026-11-28, todo 478 closed): Windows native-build smoke of `dir_sync` links and prints `true` then `false` (root cause: `type Codegen` alias, see `doc/08_tracking/bug/seed_jit_type_alias_captures_same_named_trait_dispatch_2026-11-28.md`).
- DONE (2026-11-28, todo 479 closed, af7af5e8918): storage view read/write use handle-relative under-root I/O that refuses links at open time.
- 7 undefined-but-used strict-use imports block flipping `SIMPLE_STRICT_USE` on by default; see `doc/08_tracking/bug/strict_use_default_blocked_by_unprovided_imports_2026-11-27.md` (todo 480).
- Owed (2026-12-06, todo 935): native-build smoke of `rt_file_clone_extents` (ReFS / Dev Drive block clone) once the self-hosted binary is redeployed past this extern; until then the evidence is the seed-lane spec run, the Rust unit test and the C selfcheck (same pattern as todo 478).

### 9. macOS Apple Silicon (M4) Seatbelt, App Sandbox & Caret Orchestrator Live Verification (2026-12-09)
- **Host:** `Darwin Yoons-MacBook-Air.local 25.5.0 Darwin Kernel Version 25.5.0: Mon Apr 27 20:41:26 PDT 2026; root:xnu-12377.121.6~2/RELEASE_ARM64_T8132 arm64`, `macOS 26.5` (`25F71`), Apple M4 (`aarch64-apple-darwin`).
- **macOS N3 Seatbelt (`todo 472` macOS leg, `todo 867`):** `SECTION_1_C_23_CANARY_LEAF: PASS` (`tmp/sosix_darwin_sandbox_v1_selfcheck` `d71415befc8d0d88dff168d431bb2171aa0495310c2a5c79eafa67628b106c95`, 23 canaries -> `SEATBELT_QUALIFIED_V1`), `SECTION_2_PROTOCOL_PROFILE_PROVIDER: PASS`, and `SECTION_3_N3_SEATBELT_LIVE: PASS` (`pure_macos_seatbelt_qualify_v1`, `pure_macos_seatbelt_run_v1` over `ImmutableStoreV1` root `"main"`, `api_v2` `simple_container_open_macos_seatbelt_v2` prepare/create/start/wait/logs/destroy/absence/execution_user/close with zero residue). Fixed `seatbelt_provider_v1.spl` deadline parameter order, `prepare` deadline gate, and `_state_v1` `node_boot_id` scope fence. Linux (`473`), FreeBSD (`474`), and SimpleOS remain on their respective hosts/QEMU lanes.
- **Native App Sandbox (`todo 362`, `todo 365` macOS, `todo 971` superseded by `362`):** `SECTION_4_APPSANDBOX_CROSS_HOST: PASS` in `tmp/w2_darwin_live_verify_bin` (`49154ca306c61eda1b3c8f6837bd3f07664cd6677c366cb3d0cfc3702c895878`, `1m9s`, `FAILURES=0`). Rebuilt `macos_sandbox_worker` (`8185840faf0a5ac2e66e7de24abb6ad8178ca27bb526867d276e3042412bcbef`); `macos_sandbox_host` (`a9f71c25acec9d5ca47ccd359c707f0a62795fbb038b6e631e148ff0ddf13039`).
- **Caret + Orchestrator + `agy` (`todo 1097`, `todo 1095`, `todo 888`):** `SECTION_5_CARET_SEATBELT_LIVE: PASS` and `SECTION_6_ORCH_AGY: PASS` (`simple_orchestrator` `cc470d39b519094902b0cdcae74f27d879e0fcefdc5370f753d7cebb4d3e0d42`; standalone `w2_orch_agy_acc_bin` `00d2c072e33557ccae5f4c931b916f0cf5d271ad2bb40bda52d43a565fc61d51`, `1m3s`, `ORCH_AGY_ACCEPTANCE: PASS (2/2)`).
- **`todo 342` (`profile_switchable_container_algorithms`):** Still blocked on shared `todo 341` and Wave 5 Stage-4 CLI.
