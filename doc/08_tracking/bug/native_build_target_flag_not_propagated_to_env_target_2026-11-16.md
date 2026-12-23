# native-build `--target` is not propagated to `SIMPLE_NATIVE_BUILD_TARGET` (2026-11-16)

- id: `native_build_target_flag_not_propagated_to_env_target_2026_11_16`
- severity: P2
- status: closed (2026-12-23: Stage 2 `native-build --target thumbv7em-unknown-none-eabihf` with the variable unset writes a v7E-M Thumb-2 object; see `doc/08_tracking/evidence/vpclean_l5_2026-12-23.md`)

## Symptom

`simple-p2 native-build main.spl --target thumbv7em-none-eabihf --emit-object`
(WSL Ubuntu-24.04, `~/xc/simple-p2` built 2026-11-16 07:12) emits an ARMv7-A
(`Tag_CPU_arch_profile = Application`), ARM-state object: `__simple_main` has an
even `st_value`. ld.lld turns the Thumb crt0's `bl` into `blx`, and the Cortex-M
(QEMU mps2-an386) HardFaults with an empty serial log.

Running the same command with `SIMPLE_NATIVE_BUILD_TARGET=thumbv7em-none-eabihf`
in the environment yields an M-profile Thumb object, which boots and prints
`SimpleOS NVMe FW PASS`. So target selection reads the env
(`app/cli/bootstrap_focused_native_build.spl:115` sets it only on that path),
and the plain `--target` path never sets it.

## Repro

```sh
SIMPLE_BIN=~/xc/simple-p2 OUT_DIR=/tmp/o sh examples/09_embedded/simpleos_nvme_fw/fw_xc/build.shs thumbv7em
sh scripts/check/check-nvme-fw-xc-elf.shs --dir /tmp/o   # RED without the env: "__simple_main is not Thumb"
```

## Workaround (tagged TODO)

`fw_xc/build.shs` exports `SIMPLE_NATIVE_BUILD_TARGET="$triple"`. Remove it once
native-build sets the env (or the target config) from `--target` on every path.

Related: `baremetal_riscv_target_contract_not_applied_2026_11_16` (on RISC-V the
env does not help; objects stay base `rv32i`/`rv64i`).

## Addendum 2026-12-08 (lane goal-a2-v6)

- Confirmed `_bind_native_build_target_env_v1` in `src/app/cli/native_build_main.spl:4222`.
- Re-verified specs in `--mode=interpreter` on ARM64 Linux:
  - `test/01_unit/app/cli/native_build_target_env_propagation_spec.spl`: `2/2` PASS
  - `test/01_unit/app/cli/native_build_env_restore_v1_spec.spl`: `3/3` PASS
  - `test/01_unit/app/cli/focused_native_build_env_owner_contract_spec.spl`: `1/1` PASS
- Status remains `fix-implemented-verification-pending` (`wait-verify`): rebuilt Stage-2/3 `bin/simple native-build --target thumbv7em-none-eabihf` ELF check remains pending.

## 2026-12-18 Verification Check (`lane-3-win-verify`, `windows-x86_64`)

- **Verdict:** `verification_pending` (held) on `release/1.0.0` @ `9767541118618aa891bf2b684ce41f355148a056`.
- **Runner:** `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run` (`Simple v1.0.0-rc.1`, Stage-4 interpreter, `SIMPLE_EXECUTION_MODE` unset).
- `test/01_unit/app/cli/focused_native_build_env_owner_contract_spec.spl`: `FAIL` (`rc=0`, `135.16s`, `0 ok / 1 FAILED`: assertion expects `std.nogc_sync_mut.io.env_ops`, source uses `std.nogc_async_mut.io.env_ops`).
- `test/01_unit/app/cli/native_build_env_restore_v1_spec.spl`: `FAIL` (`rc=1`, `138.24s`, `Interpret error: unresolved method call: is_none (receiver kind nil) at test/01_unit/app/cli/native_build_env_restore_v1_spec.spl:15:29`).
- `test/01_unit/app/cli/native_build_target_env_propagation_spec.spl`: `TIMEOUT` (`rc=-124` at `240s`, `243.99s`).
- **Reason kept `verification_pending`:** Unit specs fail/timeout on Stage-4 Windows `simple.exe run`, and rebuilt Stage-2/3 `--target thumbv7em-none-eabihf` ELF verification remains pending.
