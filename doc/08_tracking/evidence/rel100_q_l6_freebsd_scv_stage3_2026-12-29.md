# Lane 6b Evidence: FreeBSD Stage-3 SCV Inventory Verification (`2026-12-29`)

- **Lane:** L6b-freebsd-scv-stage3
- **Branch:** `work/rel100-q-l6-freebsd-scv-stage3-20261229`
- **Base / tested commit SHA:** `6b73ff4e2ebf7dd1611f6c92dc102ee3cf562b16`
- **Environment:** `freebsd_aarch64_qemu_tcg` (NOT `kvm` — `/dev/kvm` is ACL-restricted on host `thor` `aarch64`)
  - Guest OS: `FreeBSD 14.4-RELEASE arm64` (`releng/14.4-n273675-a456f852d145 GENERIC`)
  - QEMU flags: `-machine virt -cpu max -accel tcg,thread=multi -m 32G -smp 6`, UEFI `/usr/share/qemu-efi-aarch64/QEMU_EFI.fd`, port `2224`
  - Guest swap: 1 GiB `/dev/gpt/swapfs` + 8 GiB `/dev/md0` (`9.0G` total; `0B` used throughout)
  - Guest rootfs: resized child overlay `/tmp/rel100-q-l6/l6-stage3.overlay.qcow2` (64G virtual on top of preserved `/tmp/rel100-q-l3/smf-vm/smf.overlay.qcow2`; deleted after shutdown)
  - Guest toolchain: `rustc 1.99.1`, `llvm23 23.1.7` (`/usr/local/llvm23/lib/libLLVM-23.so`)
  - Git metadata in guest: shallow `--depth=1` `.git` cloned from exact `6b73ff4e2ebf7dd1611f6c92dc102ee3cf562b16` (`175,864` tracked files)
  - Host logs copied to: `/tmp/rel100-q-l6/logs/`

## Verdict

**HELD `verification_pending` for BOTH shards:**
- `stage3_scv_inventory_noncanonical_2026_09_20` (P1)
- `stage3_scv_inventory_noncanonical_and_stage2_struct_push_segv_2026-09-20` (P3 twin)

Step 2 (`produce-bootstrap-planner-admission-v2.shs`) and Step 3 (`SIMPLE_SCV_INVENTORY_COLD_INIT=1 ... --resume-stage3-from-admitted=build/bootstrap`) were **NOT reached** because Step 1 failed during Stage 2 compilation under TCG (`exit=1`). No `inventory-noncanonical` failure was reproduced, and no Stage 3 pass receipt is claimed.

## Exact Step 1 Runs

### Attempt 1 (`l6-step1.log`, `exit=1`, `20,636.02s` real / ~5h44m)

Command:
```sh
sh scripts/bootstrap/bootstrap-from-scratch.sh \
  --backend=llvm --mode=dynload --full-bootstrap --stop-after-stage2 --no-mcp --jobs=full
```

- Pinned snapshot: `6b73ff4e2ebf7dd1611f6c92dc102ee3cf562b16` (`175,864` files)
- `seed-inputs-hash-pre`: `210s`
- `cargo-build-or-skip`: **PASS** (`17,422s` = 4h50m) — all 4 Rust authority Cargo builds (`--profile bootstrap --target aarch64-unknown-freebsd`) succeeded:
  - `rust-seed-build`: `185M` `simple` seed binary (SHA-256 `7c9dbc296211d58365e411ae0fce45d916ab66592bf9693d015fbb534b3251d8`)
  - `rust-native-all-build`: PASS
  - `rust-runtime-nolto-build`: PASS
  - `rust-compiler-backfill-build`: PASS
- `bootstrap-preflight`: **PASS** (`2,398s`)
- `phase1-snapshot-preserve`: **PASS** (`78s`)
- Peak RSS (`/usr/bin/time -l`): `7,695,216 KiB` (~7.34 GiB), `0` swaps
- **Real FreeBSD bootstrap bug discovered at Stage 2 entry (`exit=89`, `status=rss-measurement-failed`):**
  ```
  bootstrap-session: invalid reaper owner arguments
  rss-guard: measurement failed: reaper channel closed at .../scripts/resource/process-tree-rss-watchdog.pl line 1187.
  observer_backend=freebsd-reaper-sysctl
  observation_budget_ms=60000
  ```
  - Root cause: `scripts/bootstrap/bootstrap-from-scratch.sh:471` defaults `SIMPLE_PROCESS_TREE_OBSERVATION_BUDGET_MS` to `60000`, and Windows `scripts/bootstrap/bootstrap-session-exec.c:507` allows `60000ULL`, but FreeBSD `scripts/bootstrap/bootstrap-session-exec.c:878` caps `budget` at `30000` (`!reap_number(argv[4], 30000, &budget)`).
  - Note: this bug was NOT patched on this branch to keep the tested commit pinned at `6b73ff4e2ebf7dd1611f6c92dc102ee3cf562b16`; Attempt 2 worked around it using the supported `SIMPLE_PROCESS_TREE_OBSERVATION_BUDGET_MS=30000` environment variable.

### Attempt 2 (`l6-step1-r2.log`, `exit=1`, `5,465.42s` real / ~1h31m)

Command:
```sh
SIMPLE_PROCESS_TREE_OBSERVATION_BUDGET_MS=30000 \
  sh scripts/bootstrap/bootstrap-from-scratch.sh \
  --backend=llvm --mode=dynload --full-bootstrap --stop-after-stage2 --no-mcp --jobs=full
```

- Reused intact pinned snapshot and skipped Cargo rebuild (`cargo-build-or-skip elapsed_s=0`)
- `bootstrap-preflight`: **PASS** (`123s`, `5 check(s) run, 0 failed (0 skipped)`)
- `phase1-snapshot-preserve`: **PASS** (`107s`)
- FreeBSD reaper active and clean (`observer_backend=freebsd-reaper-sysctl`, `quiescent=1`, `reaper_owner_wait_status=0`)
- Peak RSS: `peak_rss_kib=1545540` (~1.47 GiB; limit `16,762,350 KiB`), `samples=9172`, `sample_overruns=9172`, `sample_duration_max_ms=3355.72`, `0` swaps
- Stage 2 `native-build` (`--target aarch64-unknown-freebsd --backend llvm --threads 6 --mode dynload`, seed noted `dynload` unsupported so emitted `one-binary`) **FAILED** with:
  ```
  [native-build] compiled=22 reused=0 failed=2006 scope=scope-fdbfe9c33858e4da

  FAILED FILES (2006):
    - src/compiler/50.mir/_MirLowering/module_lowering.spl => timeout (300s)
    - src/compiler/20.hir/hir_lowering/_Items/module_declarations_bootstrap.spl => timeout (300s)
    - src/compiler/70.backend/backend/common/type_mapper.spl => timeout (300s)

  Build failed: native-build aborted: 2006 file(s) failed to compile
  ```
- The remaining **2,003** files were `NOT_ATTEMPTED: previous native worker timed out; refusing replacement admission` (`src/compiler_rust/compiler/src/pipeline/native_project/compiler.rs:1225`).
- Under QEMU TCG (`-accel tcg,thread=multi`), compiling 22 files + hitting 3×300s timeouts took 5,465s (~1h31m); default `DEFAULT_NATIVE_FILE_TIMEOUT_SECS = 300` (`native_project/mod.rs:780`, `SIMPLE_NATIVE_FILE_TIMEOUT` in `bootstrap-from-scratch.sh:2952`) cannot finish the largest compiler modules under TCG, and full Stage 2 (2,028 files) + Stage 3 cold-init under TCG is infeasible in a single session without KVM or native FreeBSD hardware.

## Supplemental Checks on Built FreeBSD arm64 Seed (Not Stage 3 Admission)

Using `stage2-runtime-authority/simple` (SHA-256 `7c9dbc296211d58365e411ae0fce45d916ab66592bf9693d015fbb534b3251d8`) inside the FreeBSD 14.4 arm64 guest (Cranelift JIT demoted to interpreter due to W^X `unable to make memory readable+executable`):
- `run test/fixtures/repro/vpclean_l3/stage2_struct_push.spl` -> printed `a` (rc 0)
- `run test/fixtures/repro/vpclean_l3/scv_inventory_sort.spl` -> `len=3000 out_of_order=0 resort_changed=0 torn=0` (`first=src/m0.spl last=src/m999.spl`)
- `test test/01_unit/lib/scv/compile_source_inventory_cold_spec.spl --mode=interpreter` -> **9/9 PASS** (`executed=9 passed=9 failed=0`)
- `test test/01_unit/lib/scv/compile_source_inventory_verified_digest_spec.spl --mode=interpreter` -> **3/3 PASS** (`executed=3 passed=3 failed=0`)

These supplemental checks confirm the merge-sort algorithm and unit specs pass on FreeBSD arm64 under the Rust seed interpreter, but do **not** satisfy `blk_freebsd_cold_readback` (which requires an admitted FreeBSD Stage 2 binary running Stage 3 cold-init with `SIMPLE_SCV_INVENTORY_COLD_INIT=1`).

## Next Actions

1. Fix FreeBSD reaper budget cap mismatch: raise `scripts/bootstrap/bootstrap-session-exec.c:878` from `30000` to `60000` (matching Windows line 507 and `bootstrap-from-scratch.sh:471`).
2. Re-run `blk_freebsd_cold_readback` on native FreeBSD hardware or a KVM-enabled FreeBSD host (or with `SIMPLE_NATIVE_FILE_TIMEOUT` raised sufficiently if retrying on QEMU TCG across a multi-day run).
