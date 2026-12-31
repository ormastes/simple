# Wave A Lane 3 Evidence — 3D Physics Joints Zero-Alloc Solver (2026-12-31)

- **Branch:** `work/rel100-wA-lane3-joints3d` (base `origin/release/1.0.0` = `e3324a8912efc840fcb595ccfafe6a167b93d619`)
- **Host:** `linux-x86_64`
- **Seed binary:** `/home/yoon/dev/simple/src/compiler_rust/target/bootstrap/simple` (`sha256: c41163d8f6864c2dcfb255ee008e59f89ed7e51c43a4c7ac208922883bf521a9`)
- **Carbon pack bump:** `simple_nogc_async_mut` `1.197.0` (`abi 1.197`) -> `1.198.0` (`abi 1.198`) in `config/build/carbon_lib_packs.sdn`

---

## Bug (P2): `physics_joints3d_allocates_per_row_2026_12_31`

### Root Cause
`src/lib/nogc_async_mut/engine/physics/joints3d.spl` returned freshly allocated 3-element `[f64]` and `[[f64]]` arrays from every vector and matrix helper (`cross3`, `add3`, `sub3`, `scale3`, `axis3`, `body_rotation`, `body_center`, `to_world`, `to_body`, `solve3`, `spin_response`, `anchor_response`, `sides`, `slider_impulse`, `anchor_impulse`, `spin_impulse`, `rotation_matrix_3d`, `bodies.world_inv_inertia_mul`, `none = [0.0, 0.0, 0.0]`, `[back, 0.0, 0.0]`). In native builds each small returned array cost ~300 ns and accumulated unbounded heap memory (~5 MB/step for 20 joints, ~37.6 ms/step for 40 joints).

### Fix Summary
- Mirrors `src/lib/nogc_async_mut/engine/physics/solver/contact_solver3d.spl` (`BodyMotion3D` / reused per-row objects):
  - Added private `JointBody3D` (inlined quaternion-to-3x3 rotation matrix `R` and world-space symmetric inverse inertia `R * D * transpose(R)` with zero allocations, replacing all `rotation_matrix_3d` and `world_inv_inertia_mul` calls).
  - Added private `JointScratch3D` owned by `JointSet3D` holding reusable `ba`/`bb` body pairs and scalar output registers for levers, gap/turn, anchor response columns, 3x3 Cramer solver, slider/anchor/spin impulses, and drive computations.
  - Added private `JointState3D` (parallel `states: [JointState3D]` on `JointSet3D`, allocated once per joint in `JointSet3D.add`) storing all per-joint 3D vectors as flat scalar `f64` fields for ~1 ns field access without array indexing or allocations.
  - Pre-allocated `SolverJoint3D` legacy `[f64]`/`[[f64]]` fields once in `JointSet3D.add(...)` using packed `float_array()`, preserving 100% of the public API (`JointSet3D`, `SolverJoint3D`, `JOINT_BALL`, `JOINT_HINGE`, `JOINT_WELD`, `JOINT_SLIDER`).
  - Reloaded `s.ba` / `s.bb` immediately inside `push_joint_s` when `place == true` so subsequent transforms and velocity impulses see exact updated orientations and world inverse inertia tensors.
  - Replaced `for j in self.joints:` loops with indexed `while i < n:` loops across `begin_move`, `solve_motion`, `begin_velocity`, `solve_velocity`, `end_velocity`, `solve_position`, and `joins`.

### Verification Results

#### 1. Existing 3D Physics Specs (Seed Interpreter)
- `test/01_unit/lib/engine/physics/physics2/joints3d_spec.spl`: **33/33 PASS** (runtime improved from **177,214 ms** baseline -> **131,064 ms** post-fix, -26% even on the seed interpreter; all closed-form pendulum, torsion spring, stiff damper, momentum/energy conservation to `1e-9`, skewed uneven inertia, heavy chain, motor, stop, weld, and slider assertions preserved).
- `test/03_system/engine/physics_3d/physics3d_world_manual_spec.spl`: **8/8 PASS** (41 s).
- `test/03_system/engine/physics_3d/physics3d_performance_manual_spec.spl`: **7/7 PASS** (62 s).

#### 2. New Reproducer & Prevention Specs
- **Reproducer:** `test/01_unit/lib/engine/physics/physics2/joints3d_zero_alloc_repro_spec.spl` — **2/2 PASS**:
  - 6-body mixed chain (ball + hinge with motor/stops/spring + weld + slider with stops/spring + ball) stepped 60 ticks: finite state, closed anchors, constant `joints.len()` and `states.len()`.
  - Live `src/lib/nogc_async_mut/engine/physics/joints3d.spl` lowered via `parse_full_frontend -> HirLowering -> MirLowering -> MirToLlvm`:
    - All **24** hot solver LLVM IR functions (`JointSet3D.begin_move`, `solve_motion`, `begin_velocity`, `solve_velocity`, `end_velocity`, `solve_position`, `JointBody3D.load`, `JointScratch3D.{load_pair,read_levers,compute_gap,compute_turn,anchor_resp,solve3_into,slider_impulse_into,anchor_impulse_into,spin_impulse_into}`, `push_joint_body_s`, `push_joint_s`, `read_drive_s`, `hold_drive_s`, `hinge_within_s`, `place_now_s`, `rate_now_s`, `closed_rate_s`) audited clean with **0** `@rt_array_new`, **0** `@rt_alloc`, **0** `@malloc`, **0** `@calloc`, **0** `@rt_box` calls.
  - Native x86_64 execution of 40-body ball-joint chain (`joints3d_zero_alloc_chain40`, 30 steps):
    - stdout: `chain40:ok=true closed=true count=40`
    - `/usr/bin/time -v`: `User time: 0.00 s`, `Elapsed: 0:00.00`, `Maximum resident set size: 1920 KB` (compared to bug baseline: `37.6 ms/step` for 40 joints and `104 MB` after 20 steps with 20 joints).
- **Prevention:** `test/01_unit/lib/engine/physics/physics2/joints3d_zero_alloc_prevention_spec.spl` — **3/3 PASS**:
  - All 4 joint kinds (ball pendulum, hinge motor + stops + spring/damper, weld rigid beam, slider rail + stops).
  - NaN/Inf carried-impulse recovery in `begin_move`.
  - Source regression guard verifying zero `rotation_matrix_3d`, zero `world_inv_inertia_mul`, zero `vec3_new`/`vec3_zero`/`float_array` or array literals in hot solver methods, and intact public export line.

## Stage-2 Follow-up
- Bug `physics_joints3d_allocates_per_row_2026_12_31` is advanced `open -> verification_pending` and awaits rebuilt Stage-2 binary verification before moving to `closed`.
