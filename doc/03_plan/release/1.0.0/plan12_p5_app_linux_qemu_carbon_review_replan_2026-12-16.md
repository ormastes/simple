# Carbon Review & Replan — Linux (`thor`) + QEMU Closability Check & Plan (Plan 12)

**Date:** 2026-12-16  
**Baseline:** `origin/release/1.0.0` @ `515b8bb723bee515e18823fc1825327427dda8e2`  
**Inventory:** [plan12_p5_app_linux_qemu_inventory_2026-12-16.sdn](plan12_p5_app_linux_qemu_inventory_2026-12-16.sdn)  
**Parent Plan:** [plan12_p5_app_linux_qemu_bug_todo_closure_2026-12-16.md](plan12_p5_app_linux_qemu_bug_todo_closure_2026-12-16.md)

---

## 1. Empirical Host & QEMU Closability Assessment (`thor`, Linux `aarch64`)

### 1.1 Verified Available Capabilities on `thor`
- **Published GitHub RC Binary (`rc-1.0.0-rc.74`)**: `simple-bootstrap-1.0.0-rc.74-linux-aarch64.spk` verified via SHA-256 + `PROVENANCE.sdn` (`simple-runtime` `sha256: ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`), Phase-3b pure-Simple LLVM compiler.
- **Stage-5 Dispatch & Selftests (Verified `P5A-W0`)**:
  - `sh scripts/bootstrap/phase5.shs --path-check`: `17` actions ALIVE, `status=PASS`.
  - `sh scripts/bootstrap/phase5.shs --dry-run`: `4` P5 tools, `4` P5 apps, `9` Linux backend dynlibs enumerated.
  - `sh scripts/check/check-phase5-backend-dispatch.shs`: `PASS` (`2993` compiler sources checked, `count=71`).
  - `sh scripts/release/publish-local-tools-rc.shs --selftest` & `fetch-gh-tools-rc.shs --selftest`: both `PASS`.
- **QEMU & Cross-Tools**: `qemu-system-{aarch64,x86_64,riscv64,riscv32,i386,arm}` (`8.2.2`), AAVMF (`aarch64`), OVMF (`x86_64`), OpenSBI (`riscv64`/`riscv32`), `/usr/lib/llvm-23/bin`, `/usr/bin/docker`, `/usr/bin/gdb`.

### 1.2 Verified Host Absences (Hard Non-Closable Boundaries on `thor`)
- **No Vulkan / GPU / Display / RenderDoc / Electron / SDL**: `vulkaninfo --summary` returns `VK_ERROR_INCOMPATIBLE_DRIVER` (`0` ICDs), no `DISPLAY`, no `renderdoccmd`, no `electron`.
- **No Rootless Podman**: `podman` and `/etc/simple/container` are absent.
- **No `qemu-img`, `xorriso`, `mcopy`/`mtools`, or `OVMF32`**: SimpleOS disk image rebuild wrappers requiring `mcopy`/GRUB cannot run end-to-end unless prebuilt media exists.
- **No Deployed Stage-4 Full CLI on Host**: `bin/simple` is Stage-3 (`compile` / `native-build` only). Any item whose acceptance strictly requires a deployed Stage-4 `simple test`/`run` full CLI or Windows/macOS/FreeBSD host remains honestly open/`verification_pending`/`blocked`.

---

## 2. Linux + QEMU Closability Check Matrix

| Category | Count | Decision on `thor` | Wave Action |
|---|---:|---|---|
| **Bucket A — Directly Fixable & Closable on Linux `thor` (`GH-RC74-P3B` / Pure-Simple)** | 22 | **Fix/Verify & Close** (`allowed_common_global` or `allowed_route_complete` with Linux `aarch64` native receipts + dual SSpecs) | Fix in `P5A-W1`, prove in `P5A-W2`, close in `P5A-W3` |
| **Bucket B — Conditionally Closable Pending Empirical Verification** | 45 | **Probe Once on `thor`** (`GH-RC74-P3B`, `STAGE2-97F762A`, or `qemu-system-{aarch64,x86_64}`); close ONLY if full original acceptance criteria pass; otherwise record empirical receipt + exact residual blocker / `verification_pending` | Verify in `P5A-W2`, disposition in `P5A-W3` |
| **Bucket C — Blocked on Missing Host / Hardware / Stage-4 / Foreign Claim** | 30 | **Keep Non-Terminal (`open`/`verification_pending`/`blocked`)**: upgrade `unreviewed`/`candidate` rows to `reviewed` (`--skip-claimed`), attach `*_scope_selectors`, `*_acceptance`, and explicit `*_blockers` with exact resume commands | Classify & document blockers in `P5A-W3` |

---

## 3. QEMU Closure Plan & Honesty Rules (`P5-S5`)

1. **`baremetal_image_perf_probe_no_verdict_2026-08-12` + `todo:1188` (`qemu-system-aarch64`)**:
   - Inspect `baremetal_image_scan_timing_probe.spl`, repair missing verdict emission so it prints deterministic pass/fail + timing summary (`P5A-W1`), run under `qemu-system-aarch64` (`P5A-W2`).
   - **Acceleration Gate**: If `/dev/kvm` is rw-accessible and `-accel kvm` is verified in argv + serial log, native timing criteria can be evaluated; if only `-accel tcg` is available on `thor`, close/verify only functional verdict criteria and keep hardware timing (`todo:1188`) blocked on `kvm_accel_required_for_native_timing`.
2. **SimpleOS WM & Desktop Engine2D over QEMU (`wm_guest_css_var_unresolved_blocks_material_admission_2026-08-09`, `simpleos_wm_4k_footprint_exceeds_heap_window_2026-07-14`, `todo:1163`, `todo:501`, `todo:1300`)**:
   - Run the existing SimpleOS QEMU host/WM specs and wrapper preflights on `thor`. Where `mcopy`/GRUB/`stage4` blocks full guest disk image synthesis, record exact `2026-12-16` preflight receipts and retain `stage4_or_mcopy_or_os_heap_blocked` in `*_blockers`.
3. **Container / Orchestrator / Multi-OS QEMU Preflights (`todo:473, 485, 491, 493, 870`)**:
   - Verify exact prerequisite status (`podman` absent, `stage4` absent, external SSH host absent, FreeBSD/Windows/macOS hosts absent), confirm `confidence=reviewed` + `environment=qemu` selectors, and publish exact copy-paste resume commands in `P5A-W4`.
