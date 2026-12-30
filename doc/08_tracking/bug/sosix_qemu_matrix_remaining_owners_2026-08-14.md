# SOSIX QEMU matrix remaining owners

## Triage 2026-09-13
OPEN, out of scope for this lane: hardware/QEMU-matrix ownership tracker
across RV64/x86_32/ARM32/Windows/FreeBSD/macOS guests, each blocker requiring
a real or QEMU-emulated target host and an admitted Stage-4 CLI build. Not
reproducible or actionable from a pure-Simple bugfix worktree. Left OPEN.

Status: VERIFICATION_PENDING (P2) — 2026-12-26 o6-qemu-ci-fw-fpga: matrix `--self-test` PASS, `--all-guests --preflight` passed all 6 QEMU/TCG probes on thor, freestanding UTF-8 QEMU 5/5 PASS, `sosix_qemu_remaining_owners_spec` 4/4 PASS, `rv64_real_fs_exec_spec` 5/5 PASS; awaits Stage-4 `bin/simple`, `build/os/*.elf` kernels, and external FreeBSD/macOS/Windows hosts

Canonical plan:
[`sosix_parallel_qemu_refactor.md`](../../03_plan/agent_tasks/sosix_parallel_qemu_refactor.md)

## Guest/runtime blockers

| Owner | Evidence location | Blocker | Unblock condition |
| --- | --- | --- | --- |
| RV64 compiler owner | `scripts/check/check-rv64-inline-asm-operand-transport.shs`; `examples/09_embedded/simple_os/arch/riscv64/`; `test/01_unit/os/kernel/loader/rv64_real_fs_exec_spec.spl` | Named/immediate transport and real lifecycle are implemented, but the new result-boundary spec has no provenance-admitted Stage-4 runner and no fresh admitted kernel/image row. | Run the focused spec once on a Stage-4 CLI, then rebuild and run the canonical Linux RV64 row for ordered exit-37/reap evidence and a producer bundle. |
| x86_32 kernel owner | `scripts/check/check-x86-32-cpl3-lifecycle-contract.shs`; `scripts/check/rebuild-sosix-qemu-media.shs`; `examples/09_embedded/simple_os/arch/x86_32/` | Source now binds `esp0` to the execution token's task/generation and the rebuild profile includes the parent SimpleOS, `src/os`, and `src/lib`, but the retained ELF predates the fix and lacks strong `rt_x86_32_tss_set_esp0`/`rt_x86_32_tss_bind_task`. | Rebuild once with an admitted Stage-4 CLI; require `--admit KERNEL_ELF` to prove strong entry/TSS binding/token symbols before the canonical exit-37/reap row. |
| ARM32 kernel owner | `scripts/check/check-arm32-user-lifecycle-contract.shs`; `examples/09_embedded/simple_os/arch/arm32/boot/`; `src/os/kernel/arch/arm32/user_entry.spl`; `examples/09_embedded/simple_os/arch/arm32/fs_exec_entry.spl` | Source owners and the retained linked ELF pass the strong EL0/vector/SVC/token admission gate; no fresh canonical live row proves exit 37 and exact reap. | Run the canonical Linux ARM32 row once with admitted source/media and retain its producer bundle. |
| Full-CLI owner | `release/x86_64-unknown-linux-gnu/simple`; canonical plan replacement-lane receipt | The deployed full CLI exits 139 on `check` and focused interpreter `test`; Stage 3 lacks the full command surface and cannot substitute. | A source-matched admitted Stage 4 CLI passes the remaining compiler/lib/MCP and focused checks once. |

## External-host blockers

| Owner | Blocker | Exact first resume | Unblock condition |
| --- | --- | --- | --- |
| Windows + guest owners | All six distinct `/SOSIXNON.TXT` readers are source-present. Only x86_64 and ARM32 have the full ordered run contract; x86_32 lacks workload-nonce echo, ARM64 lacks workload/listing/program markers, RV32 lacks workload/listing/program/reap, and RV64 lacks workload-nonce echo. No path has native Windows evidence. | `powershell -NoProfile -ExecutionPolicy Bypass -File scripts/check/check-sosix-qemu-matrix.ps1 -AllGuests -Run` | Complete the four guest contracts, verify native PowerShell/QEMU semantics, and retain six bundles; RISC-V64 also needs explicit OpenSBI path/id/version. |
| FreeBSD operator | Checksum-admitted FreeBSD 14.4 media and native execution are unavailable. | `sh scripts/qemu/simple-freebsd-media.shs --check` | Run all six rows on FreeBSD with admitted media and retain producer bundles. |
| macOS operator | No prepared Darwin executor has generated the six required bundles. | `SIMPLE_QEMU_ACCELERATOR=tcg sh scripts/check/check-sosix-qemu-matrix.shs --host macos --all-guests --run --parallel` | Generate six Darwin-host bundles; TCG remains correctness-only and cannot prove native timing. |

## Shared-owner implementation / verification

| Owner/source | Gap | Unblock condition |
| --- | --- | --- |
| Collector: `scripts/check/collect-sosix-qemu-evidence.shs` | Source repair implemented: any non-PASS row produces pending promotion. | Run the behavioral shared-owner gate and modern SSpec once on the admitted full CLI. |
| Media: `scripts/os/prepare_qemu_nonce_media.shs` | Source repair implemented: resolved source/run aliases are rejected before mutation. | Run direct, normalized, and symlink-alias behavioral fixtures once. |
| Matrix: `scripts/check/check-sosix-qemu-matrix.shs` | Source repair implemented: compiler validation receives the admitted runtime. | Prove path/SHA identity and pre/post runtime immutability in the behavioral gate. |
| System-test/docgen owner | The executable typed 24-row SSpec exists, but the deployed self-hosted runtime exits 139 both executing that spec and running docgen. | With a repaired source-matched admitted full CLI, run `release/x86_64-unknown-linux-gnu/simple test test/03_system/os/qemu/sosix_qemu_remaining_owners_spec.spl --mode=interpreter`, then `release/x86_64-unknown-linux-gnu/simple spipe-docgen test/03_system/os/qemu/sosix_qemu_remaining_owners_spec.spl --output doc/06_spec --no-index`; require PASS and zero stubs. |
| SOSIX positioned-I/O owner | `src/os/sosix/core/`; `src/os/sosix/fs/`; `src/os/kernel/abi/syscall_shim_positioned.spl`; `scripts/check/check-sosix-positioned-live-route.shs` | The live x86_64 dispatcher reaches strong 134/135 Simple leaves and adopts value-threaded state, but the default backend is explicitly unavailable and no production owner installs a true positioned backend. FAT32 still has no positioned primitive. The deployed pure-Simple CLI exited 139 before scenario output. | Add a true production backend/install owner, admit the rebuilt linked route, then run each focused spec once on a repaired provenance-admitted Stage-4 CLI. Do not substitute Stage 3 or the Rust seed. |
| Typed evidence importer owner | `sosix_qemu_v2_admission_record_hash_binding_2026-08-16.md`; `src/os/sosix/qemu_evidence/` | Collector hash binding and the closed v2 trusted importer are source-present, and multiline boolean forms now follow the parenthesized Simple grammar. Both focused specs exited 139 before scenario output and a module check exited 139 after printing `Checking`; fd-pinned snapshot primitives are also unavailable. | Run both focused specs once on an admitted Stage-4 CLI; add fd-pinned read/hash support before claiming adversarial concurrent-filesystem hardening. |

All rows retain stable acceptance IDs in the canonical plan. This record may be
closed only after the matching implementation and canonical evidence land; a
plan-document completion or current-host handoff does not close it.

## Triage 2026-11-11 (p3fix lane boot24)

**Verdict: BLOCKED (verbatim grant). Fresh re-verification at tip
6233df4b9f9ea — every unblock condition still requires an admitted
Stage-4 CLI and/or a non-Windows QEMU/target host; none is reachable
from this Windows p3fix worktree (in-lane QEMU and bootstrap runs are
forbidden by campaign policy).**

Fresh checks this pass:

- `test/03_system/os/qemu/sosix_qemu_remaining_owners_spec.spl` exists
  unchanged; the guest/runtime and external-host blocker tables above
  still describe the current state (no RV64/x86_32/ARM32/Windows/
  FreeBSD/macOS row has new evidence).
- No admitted Stage-4 CLI is present in-tree (`release/` carries only
  FILE.md/support.sdn/version.sdn; no `build/bootstrap/` in a fresh
  checkout), so the Full-CLI, system-test/docgen, positioned-I/O, and
  typed-importer rows cannot be exercised here.
- Shared-owner source repairs are still in-tree (e.g.
  `collect-sosix-qemu-evidence.shs:349` writes
  `sosix_qemu_matrix_promotion_status=pending` on non-PASS rows), so the
  remaining gap is execution evidence, not source state.

Grants carried verbatim from this record for the sanctioned lanes:

- Windows + guest owners:
  `powershell -NoProfile -ExecutionPolicy Bypass -File scripts/check/check-sosix-qemu-matrix.ps1 -AllGuests -Run`
- FreeBSD operator:
  `sh scripts/qemu/simple-freebsd-media.shs --check`
- macOS operator:
  `SIMPLE_QEMU_ACCELERATOR=tcg sh scripts/check/check-sosix-qemu-matrix.shs --host macos --all-guests --run --parallel`
- Full-CLI / system-test / positioned-I/O / typed-importer owners:
  with a source-matched admitted Stage-4 CLI,
  `release/x86_64-unknown-linux-gnu/simple test test/03_system/os/qemu/sosix_qemu_remaining_owners_spec.spl --mode=interpreter`
  then
  `release/x86_64-unknown-linux-gnu/simple spipe-docgen test/03_system/os/qemu/sosix_qemu_remaining_owners_spec.spl --output doc/06_spec --no-index`
  (require PASS and zero stubs); per-owner focused specs and gates as
  listed in the tables above.


## BF-10 Fix & Verification Status (2026-11-26)

- **Code fix:** Repaired `REPO_ROOT` / `ROOT` two-level parent path resolution (`/../..`) in `scripts/qemu/create-qemu-temp-layout.shs`, `scripts/qemu/cleanup-qemu-temp.shs` (with multi-match glob iteration in `remove_if_exists`), and `scripts/qemu/linux_qemu_net_parity_bench.shs` (which previously resolved `scripts/` instead of repo root). Verified via `sh -n`, `sh scripts/qemu/simple-qemu-settings.shs --self-test` (`simple_qemu_settings_self_test=pass`), and `test/01_unit/os/wm_bf10/bf10_wm_pin_and_evidence_gates_spec.spl` (`4 passed, 0 failed`). Kernel/compiler/CLI/check-script items (`src/os/kernel/`, `src/compiler/`, `scripts/check/`) remain outside BF-10 file ownership.
- **Pending cross-host QEMU verification:** Run `powershell -NoProfile -ExecutionPolicy Bypass -File scripts/check/check-sosix-qemu-matrix.ps1 -AllGuests -Run`, FreeBSD `sh scripts/qemu/simple-freebsd-media.shs --check`, macOS `sh scripts/check/check-sosix-qemu-matrix.shs --host macos --all-guests --run --parallel`, and Stage-4 `test/03_system/os/qemu/sosix_qemu_remaining_owners_spec.spl`.

## RV64 stdout-capture residue (2026-11-30, lane p3-v3)

- `test/01_unit/os/kernel/loader/rv64_real_fs_exec_spec.spl` already uses the
  session API (`rv64_process_stdout_begin` / `_bind_child` / `_write_byte` /
  `_finish`) at tip — ported in `c55dc6ca6e9` (#13121). Re-run with
  `C:/dev/keep/seeds/simple-local-20261127l.exe test ...`: **5/5**; the
  scheduler `process_stdout_capture_spec.spl`: **5/5**.
- Deleted `src/os/kernel/arch/riscv64/process_stdout_capture.spl`, the
  compatibility re-export of the scheduler-owned capture API. Nothing in `src/`,
  `examples/`, `test/` or `scripts/` imports it; only historical tracking rows and
  the generated `doc/10_metrics/test/hal_branch_source_manifest.sdn` (whose sha
  for that row was already stale) name the path.
- Not covered: the Stage-4 / canonical Linux RV64 QEMU row above. Status unchanged.

## 2026-12-08 ARM64 Linux Audit (`goal-a2-v11`)

- **Disposition:** `open` (cross-target QEMU/Stage-4 matrix and SOSIX positioned-I/O production backend remain unimplemented/QEMU-gated).
- **Checks on ARM64 Linux:**
  - `test/01_unit/os/wm_bf10/bf10_wm_pin_and_evidence_gates_spec.spl`: `4 passed, 0 failed`.
  - `sh scripts/qemu/simple-qemu-settings.shs --self-test`: `simple_qemu_settings_self_test=pass`.

## Blocker Sync (2026-12-18)
- Transitioned shard status `open` -> `blocked` matching active `bug_blockers` (`qmp_w3_stage4`; `stage4_or_target_img`).

## Verification Update (2026-12-18, Carbon Wave A Lane Q1, WSL2 ubuntu-p2 x86_64)

- Verified in WSL `ubuntu-p2` (`x86_64`, `ef51cbf6`): `check-sosix-qemu-matrix.shs --self-test` passed (`sosix_qemu_matrix_self_test=pass`), `check-freestanding-utf8-raw-index-qemu.shs` ran live across 5 ARM32/AArch64/RISC-V64 QEMU targets (`passes=5 fails=0`), and `rv64_real_fs_exec_spec.spl` passed `5/5`. `bf10_wm_pin_and_evidence_gates_spec.spl` (`3/4`) and `sosix_qemu_remaining_owners_spec.spl` (`2/4`) still fail partially under the Rust seed interpreter, and Stage-4 QEMU targets remain unbuilt. Status remains `blocked` (`qmp_w3_stage4`).

## W15-RISCV Verification (2026-12-27, linux_aarch64_thor, `d79c435f3f6`)

- `scripts/check/check-sosix-qemu-matrix.shs --self-test`: `PASS`.
- `scripts/check/check-sosix-qemu-matrix.shs --all-guests --preflight`: all 6 QEMU/TCG probes `PASS` (`qemu-system-riscv32` sha256 `82ac5e889075`, `qemu-system-riscv64` sha256 `078f15bb626b`), blocked on `missing-kernel:build/os/*.elf` and `missing-spec-runtime:bin/simple`.
- `scripts/check/check-freestanding-utf8-raw-index-qemu.shs`: `SUMMARY: passes=5 fails=0` live across ARM32/AArch64/RISC-V64 QEMU.
- `scripts/check/check-rv64-inline-asm-operand-transport.shs --self-test`: `PASS`.
- `scripts/check/check-rv64-real-fs-exec-wiring.shs --self-test`: `FAIL` (`mounted ELF call absent` — `smoke_entry.spl` intentionally replaced unauthenticated `/FSEXEC.ELF` with `riscv64_authenticated_media_acceptance_v1`).
- `sosix_qemu_remaining_owners_spec.spl`: hit pre-#21672 `[E-RETURN-TYPE]` on `FRESH_SIMPLE` (`152632ms`) and `timeout -k 5 180` on `rc.87`; `rv64_real_fs_exec_spec.spl`: `timeout -k 5 180` on `rc.87`.
- Disposition: held `verification_pending`.
