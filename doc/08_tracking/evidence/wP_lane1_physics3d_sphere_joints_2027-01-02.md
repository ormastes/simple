# Wave P Lane 1 — 3D Physics Sphere Inertia & Light-to-Turn Joint Chain Stabilization (2027-01-02)

- **Branch:** `work/rel100-wP-physics-fixes` (base `origin/release/1.0.0`)
- **Admitted Pure-Simple Stage-2 LLVM Compiler:** `S2_WM2` (`f93d6ac92b`, `sha256=e4579aced2c94bd78b0129a45d5aa2fc8297fd2c553fde1c38a66a456f6d5a07`, `stage2-sanity: pass`)
- **Carbon Pack Bump:** `simple_nogc_async_mut` `1.204.0 -> 1.205.0` (`abi_minor=205`, minor bump for `SolverBodyStore3D.set_sphere_inertia` + `JointBody3D.load_with_kg` / `JointScratch3D.load_pair_kg` / `JointSet3D.refresh_geom_stiffness`)

## 1. `[P2]` `physics_ball_inertia_ignores_radius_2027_01_02` — CLOSED (`allowed_common_global`)

- **Root Cause:** `PhysicsWorld3D.add_sphere_collider` (`src/lib/nogc_async_mut/engine/physics/world3d.spl`) pushed the sphere collider without updating the body's inverse inertia, leaving the default `0.4 * m` (`r = 1 m`) from `add_dynamic`.
- **Fix:**
  - Added `SolverBodyStore3D.set_sphere_inertia(idx, radius)` (`src/lib/nogc_async_mut/engine/physics/data/solver_body3d.spl`) computing exact solid-sphere inverse inertia `2.5 * inv_mass / (radius * radius)` (`I = 2/5 * m * r^2`), ignoring static bodies and non-positive/non-finite radii.
  - Updated `PhysicsWorld3D.add_sphere_collider` (`src/lib/nogc_async_mut/engine/physics/world3d.spl`) to call `set_sphere_inertia` unless the body is a cluster body or already carries a collider at least as large (`_has_larger_collider`).
- **Live Admitted Stage-2 LLVM Native Verification (`S2_WM2` native binary `07a0b93ad6051a5ba30592a0d69661259e006bd466fcce344b933c60fb9b3edc`, 24 modules / 23 objects):**
  - Rolling spheres on 15-degree incline (`0.1, 0.5, 1.0, 2.0 m` radii, expected `5/7 = 0.7142857142857143`):
    - `r=0.1 roll_ratio=0.7142857142857135`
    - `r=0.5 roll_ratio=0.7142857142857129`
    - `r=1.0 roll_ratio=0.7142857142857132`
    - `r=2.0 roll_ratio=0.7142857142857162`
  - Larger collider preserves inertia:
    - `box_ii=0.75 after_small_ball=0.75 kept=true`
    - `big_ii=1.25 after_tiny_ball=1.25 kept=true`
- **Executable Specs:**
  - `test/01_unit/lib/engine/physics/physics2/world3d_sphere_inertia_repro_spec.spl`: **1/1 PASS**
  - `test/01_unit/lib/engine/physics/physics2/world3d_sphere_inertia_prevention_spec.spl`: **3/3 PASS**
  - `test/01_unit/lib/engine/physics/physics2/world3d_inertia_spec.spl`: **7/7 PASS**
  - `test/01_unit/lib/engine/physics/physics2/world3d_contact3d_spec.spl`: **4/4 PASS**
  - `test/01_unit/lib/engine/physics/physics2/world3d_spec.spl`: **5/5 PASS**

## 2. `[P2]` `physics_joints3d_unstable_light_to_turn_2027_01_02` — CLOSED (`allowed_common_global`)

- **Root Cause:** Under radial tension `F` along lever `r`, a rigid body experiences pendulum restoring stiffness `F * r`. Explicit RATTLE becomes unstable once `F * r * dt^2` approaches the body's inertia `I`, causing chains of small-inertia bodies on long levers to amplify rotational errors exponentially.
- **Fix:**
  - Implemented zero-allocation, thresholded in-step implicit geometric stiffness stabilization in `src/lib/nogc_async_mut/engine/physics/joints3d.spl`:
    - `JointSet3D.refresh_geom_stiffness` computes per-body radial-tension stiffness `kg = GEOM_ALPHA * dt * sum(max(0, r · p))` (`GEOM_ALPHA = 2.0`, `GEOM_THRESH = 0.5`) from current in-step impulses (`mp`, `hp`) across `begin_move`, `solve_motion`, `begin_velocity`, `solve_velocity`, and `end_velocity` (zero per-step allocations via pre-sized `body_kg: [f64]`).
    - Only radial tension (`r · p > 0`) contributes; perpendicular motor/contact forces (`r · p <= 0`) contribute zero stiffness.
    - When `kg <= GEOM_THRESH * I_axis`, bodies are completely untouched (preserving exact energy, angular momentum, fast-spin, and motor-on-contact invariants). Above threshold, excess geometric stiffness adds to effective rotational inertia per axis (`_geom_scale_axis`) and damps excess pre-move spin in `begin_move`.
- **Live Admitted Stage-2 LLVM Native Verification (`S2_WM2` native binary `07a0b93ad6051a5ba30592a0d69661259e006bd466fcce344b933c60fb9b3edc`):**
  - Pre-fix baseline on `S2_WM2` native binary: 5-ball 5 cm chain blew up (`max_v=239.16 m/s`, `blown=266`); 60-chain matrix failed **32/60**.
  - Post-fix exact 5-ball repro (1 kg, 0.5 m apart, 5 cm sphere / `inv_i=1000`, 120 Hz, 2 substeps, 5 s):
    - `sphere_collider damp=default: ok=true max_v=9.508198978284836 blown=-1`
    - `inv_i=1000 damp=0: ok=true max_v=9.534241607085178 blown=-1`
  - Post-fix full **96-chain matrix** (`n in [2, 5, 12]`, 8 radii `1..20 cm`, levers `[0.25, 1.0] m`, rates `[60, 120] Hz`, 2 substeps, 3 s, zero damping):
    - `MATRIX_96_SUMMARY total=96 failed=0 passed=96 worst_v=39.485816603680625`
- **Executable Specs:**
  - `test/01_unit/lib/engine/physics/physics2/joints3d_light_chain_repro_spec.spl`: **1/1 PASS**
  - `test/01_unit/lib/engine/physics/physics2/joints3d_light_chain_prevention_spec.spl`: **3/3 PASS**
  - `test/01_unit/lib/engine/physics/physics2/joints3d_zero_alloc_prevention_spec.spl`: **3/3 PASS**
  - `test/01_unit/lib/engine/physics/physics2/joints3d_spec.spl`: **34/34 PASS** (zero regressions; motor-on-contact drift `-4.4e-13`, free-pair `L=-4.0`, `2E=11.2`, fast-spin `48.0 rad/s`)
