# Seed Lane ARM Debug/Spy Acceptance Native-Build Limitations

- **Date:** 2026-12-16
Status: OPEN (P2) — 2026-12-19 w2b-reconcile: moved from verification_pending (no missing physical HW)
- **Shard:** `doc/08_tracking/bug/db/seed_arm_debug_spy_acceptance_native_build_lane_2026-12-16.sdn`
- **Owner / Location:** `src/compiler_rust/driver/src/cli/commands/arg_parsing.rs:90`

## Summary

The Rust seed lane fails `test/03_system/compiler/arm_debug_spy_acceptance/{aop_acceptance,debug_spy_binary_elf}_spec.spl` (900s timeout / >30 GiB OOM on `--xray` hello closure after prior `--debug` and `--mode one-binary` worker fixes).

## 2026-12-18 ARM64 Audit (`carbon-p2w6`, `linux_aarch64`)

- Verified **Stage-2 `9320c88e` (`--threads=2`, `--backend llvm`)**:
  - `aop_native_smoke` built (`rc=0`) and ran (`AOP_RESULT=42`, `UNTOUCHED_RESULT=10`, `AOP_TRACE=before_high,before_low,body:21,after_ok`); `readelf -S -W` shows `xray_instr_map`, `xray_fn_idx`, `simple_xray_semantic_v1`, and `.debug_*`.
  - `test/03_system/compiler/arm_debug_spy_acceptance/aop_acceptance_spec.spl` with `SIMPLE_QUALIFIED_RUNTIME` pointing to Stage-2 passed `2/2` (`rc=0`).
  - `test/04_smoke/bootstrap_hello_world.spl` (`--profile=dev --debug --no-strip --xray --mode one-binary --threads=2`) built (`rc=0`), ran (`hello`), and contains `xray_*` + `.debug_*`; `--profile=prod --release --strip --threads=2` built (`rc=0`), ran (`hello`), and has `NO_DEBUG_OR_XRAY_SECTIONS`.
- **Narrowed open remainders:**
  1. Rust seed still OOMs (>30 GiB) on hello `--xray` closure.
  2. `stage2`, `simple-p3`, and `simple-seed-tip` compiler binaries themselves lack `xray_*` sections checked by `debug_spy_binary_elf_spec.spl` test 1.
  3. `debug_spy_binary_elf_spec.spl` test 3 passes `--threads=1`, which `simple-p3` rejects.
- Fixed invalid `work_kind=fix` -> `implementation` in the `.sdn` shard. Remains **OPEN (P2)**.

## 2026-12-22 Progress (`linux_x86_64`, `release/1.0.0` `dd4ffcf9671`)

- Fixed `test/03_system/compiler/arm_debug_spy_acceptance/debug_spy_binary_elf_spec.spl:92`: `--threads=1` -> `--threads=2` (Stage-3/4 worker pool rejects `--threads=1`).
- Running `debug_spy_binary_elf_spec.spl` and `aop_acceptance_spec.spl` on Rust seed with `SIMPLE_QUALIFIED_RUNTIME=p4/simple` (`MemoryMax=8G`, `timeout 300`, `--no-db`) both timed out (`rc=124`) during fresh-worktree SCV cold-init + entry-closure build.
- Kept **OPEN (P2)** pending remaining sub-item (c) blockers (Rust seed >30 GiB OOM on hello `--xray` closure, compiler binaries lacking `xray_*` ELF sections, and `linux_aarch64` acceptance execution). Evidence: `doc/08_tracking/evidence/rel100_open_bugfixes_2026-12-22.md`.
