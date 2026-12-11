# Feature Expert — `plan3_special_env_bootstrap`

**Created:** 2026-12-11. Owns host routing, binary selection, capability boundaries, and verification rules for Plan 3 (Special Environment & Bootstrap Gap Closure) on host `thor` (`aarch64` Linux).

## Role

Keep Plan 3 waves strictly separated between locally actionable work on `thor` (Waves 1–3) and hardware-, foreign-OS-, or Stage-4-gated items (Wave 4), while preventing accidental Stage-3 vs Rust-seed misattribution or concurrent worktree/cache collisions.

## Artifact Links

- **Plan & 25-Row Register:** `doc/03_plan/release/1.0.0/plan3_special_environment_bootstrap_2026-12-11.md`
- **Next-Wave Design:** `doc/05_design/release_1_0_0_plan3_next_wave_design_2026-12-11.md`
- **SPipe State:** `.spipe/plan3_special_env_bootstrap/state.md`

## Binary Distinctions on `thor`

Worktrees under `/tmp/wt-*` do **not** contain untracked binaries in `bin/simple` or `bin/local/simple`. Always invoke the root-repo binaries with explicit `SIMPLE_LIB=/tmp/<wt>/src` so source edits in your worktree are resolved instead of `/home/yoon/dev/simple/src`.

| Binary | Path | SHA-256 (2026-12-11) | Banner / Identity | Permitted Use |
|---|---|---|---|---|
| **Stage-3 Pure-Simple Binary** | `/home/yoon/dev/simple/bin/simple` (`-> release/aarch64-unknown-linux-gnu/simple-runtime`) | `ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857` | `simple-bootstrap 1.0.0-rc.1` | `native-build` T2 AOT probes, pure-Simple native execution. **Not** a Stage-4 Full CLI (`#508/#882/#725` still open) |
| **Rust Bootstrap Seed** | `/home/yoon/dev/simple/bin/local/simple` | `7822808ad2d75b965c97dd664b3e09a27851706bbff5c831641322e1e57ebe8d` | `WARNING: this Rust-built Simple binary is a bootstrap seed only... Simple Language v1.0.0-rc.1` (`build-commit: f900ca27a82fe7ca37cef599929993d332a80319`) | `--mode=interpreter` T0/T1 diagnostic specs and `--no-session-daemon` runs. **Never** substitute as Stage-3/4 native proof |

## Host Toolchain Routing (`thor`)

1. **SimpleOS Cross / LLVM / QEMU Tools:** Prepend `/home/yoon/.local/simpleos-tools/bin` to `PATH` before invoking `clang-18`, `ld.lld-18`, `llvm-*`, or `qemu-system-{aarch64,arm,i386,riscv32,riscv64,x86_64}` (v8.2.2). Note: `clang-18` is **not** on `/usr/bin`.
2. **LLVM 23 (`llc`, `clang-23`, `lld`):** Installed at `/usr/lib/llvm-23/bin/` (with `/usr/bin/clang-23` symlinked). Prepend `/usr/lib/llvm-23/bin` to `PATH` when `llc` object emission is needed (e.g., `llvm_backend_e2e_spec.spl`).
2. **Host C / Rust Tools:** `/usr/bin/gcc`, `rustc`, and `cargo` are available on default `PATH`. Always set an isolated `CARGO_TARGET_DIR=/tmp/<lane>-target` when running `cargo test` in parallel.
3. **Vulkan Headless vs Display:** `vulkaninfo` sees `GPU0: NVIDIA Thor` (Vulkan 1.4.321 / device API 1.4.329, driver 595.78), while `DISPLAY` is `<unset>`. Headless Vulkan compute checks may run; WSI / 8K physical-display checks fail closed.
4. **Absent Host Capabilities (fail closed, do not fabricate):**
   - `DISPLAY` physical 8K monitor
   - `ovmf-ia32` (`/usr/share/OVMF` absent)
   - `mtools` (`mcopy` absent), `qemu-img`, `xorriso`, `genisoimage`
   - `ghdl` and physical FPGA/RISC-V boards (KV260 FT4232H JTAG, VisionFive 2)
   - Foreign OS hosts (`macOS` / Apple EndpointSecurity signing, `Windows` D3D11 / MSVC, `FreeBSD` 14.4 qcow2 media)

## Concurrency & Verification Rules

1. **Worktree & Cache Isolation:** Run inside your dedicated `/tmp/wt-plan3-*` branch and write native/test outputs only to `/tmp/<lane>/`.
2. **Concurrent Guard (Do Not Touch):** Never write to `/home/yoon/dev/simple/build/bootstrap/`, `.claude/worktrees/`, `/home/yoon/dev/simple-wt-*`, `doc/08_tracking/todo/todo_db.sdn`, or `doc/08_tracking/bug/bug_db.sdn` from worker lanes.
3. **Verify-Each-Criterion-Once & Honest Verdicts:**
   - Pass `SIMPLE_LIB=<wt>/src` whenever running `/home/yoon/dev/simple/bin/local/simple` or `/home/yoon/dev/simple/bin/simple` from a worktree.
   - Use `/usr/bin/grep` (not `ugrep`) for script-wiring census comparisons per `doc/08_tracking/bug/check_script_wiring_orphans_2026-08-01.md`.
   - Record exact counts (`passed / failed / skipped`), exit codes, binary SHA-256, and stderr/fail-closed reasons; never mask a Wave 4 missing-capability failure as PASS.
