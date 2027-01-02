# Engine Physics (2D/3D) Feature Expert

## Role

Own feature-specific process knowledge for the active physics engine:
`PhysicsWorld2D` (broadphase BVH + bruteforce, collision filtering, sensor
triggers) and `PhysicsWorld3D` (full 3-axis contact-constraint solving,
buffered Begin/Stay/End contact events). Part of the unified 2D/3D engine
hardening — physics items in the phased plan below.

## Pipeline Links

- Plan: [doc/03_plan/ui/unified_2d_engine/web_wm_gpu_3d_review_2026-07-20.md](../../../../doc/03_plan/ui/unified_2d_engine/web_wm_gpu_3d_review_2026-07-20.md)
  (phases 0-7, 10-item slice — item covering [C29] and the CollisionMatrix
  wiring)
- [verify skill](../../../../.claude/skills/verify/SKILL.md)

## Feature Links

- 2D world (`4c9697fa5d4`):
  [src/lib/nogc_sync_mut/engine/physics/world2d.spl](../../../../src/lib/nogc_sync_mut/engine/physics/world2d.spl)
  (`PhysicsWorld2D`) — new `collision_matrix: CollisionMatrix` field
  (defaults `CollisionMatrix.all_collide()`, from
  `collision_layers.spl`, pre-existing), new API
  `set_collider_filter(node_id, filter)`, `set_trigger(node_id, is_trigger)`,
  `contact_count()`, `get_trigger_events() -> [TriggerContactEvent]`.
  `detect_contacts_bvh`/`detect_contacts_bruteforce` both reject a pair via
  `collision_matrix.should_collide(ca.filter, cb.filter)` BEFORE
  narrowphase, and route `is_sensor` pairs to `trigger_events` instead of
  the constraint solver.
- `Collider2D` (narrowphase/shapes2d.spl) gained a `filter: CollisionFilter`
  field — both static constructors (`circle`, `box_shape`) default it to
  `CollisionFilter.all()`.
- Spec: `test/01_unit/lib/engine/physics/physics2/world2d_filter_trigger_spec.spl`
  (4/4) + probe `probe_world2d_filter_trigger.spl` (13/13).
- 3D world (`fd8e2e4b02a`):
  [src/lib/nogc_sync_mut/engine/physics/world3d.spl](../../../../src/lib/nogc_sync_mut/engine/physics/world3d.spl)
  (`PhysicsWorld3D`) — full 3-axis impulse solver: `vec3_cross`,
  `angular_term_3d(idx, r, d)`, friction rows (`solver/contact_solver3d.spl`)
  for BOTH tangent directions, 3-axis
  angular impulses on all 3 body axes, `events() -> [ContactEvent3D]`.
- [src/lib/nogc_sync_mut/engine/physics/data/constraint3d.spl](../../../../src/lib/nogc_sync_mut/engine/physics/data/constraint3d.spl)
  (new) — `ContactConstraint3DSoA`: xyz normal/point + auto-derived
  orthonormal tangent1/tangent2 basis + 3 accumulated clamped lambdas
  (normal, tangent1, tangent2), structure-of-arrays.
- [src/lib/nogc_sync_mut/engine/physics/events3d.spl](../../../../src/lib/nogc_sync_mut/engine/physics/events3d.spl)
  (new) — `ContactPairTracker3D.diff(body_a, body_b, n) ->
  [ContactEvent3D]`: `CONTACT_PHASE_BEGIN/STAY/END`, pair-identity keyed
  (`pair_key`, lo/hi normalized), set-diffed once per fixed step against
  the previous step's pair set.
- Spec: `test/01_unit/lib/engine/physics/physics2/world3d_contact3d_spec.spl`
  (4/4) + probe `probe_world3d_contact3d.spl` (13/13).

## Forces and torques

- `apply_force`, `apply_force_at_point` and `apply_torque` hold for every fixed
  step and substep of the next `step(dt)` and are cleared when it ends. A
  `step` too short to run a fixed step keeps them for the next one.
  `fixed_step(dt)` clears them after its own step. For a longer force, apply it
  again before each `step(fixed_timestep)`. Calls made on frames shorter than
  the fixed step add up, so one call per frame is too strong there.
- A cluster body that breaks apart loses them at once; no piece inherits them.
- Before 2026-12-31 the first substep cleared them, so a force had
  `1 / (n * sub_steps)` of its effect when one `step` ran `n` fixed steps: a
  quarter for 1/60 s frames with the defaults. Code that raised its forces to
  make up for that must lower them again.
- `SolverBodyStore3D.integrate` and `SolverBodyStore2D.integrate` no longer clear; a caller that
  drives them directly calls `clear_forces()`.
- Spec: `test/01_unit/lib/engine/physics/physics2/world_force_duration_spec.spl`.

## Joints (3D)

- `PhysicsWorld3D.add_ball_joint`, `add_hinge_joint`, `add_weld_joint`,
  `add_slider_joint`,
  `set_hinge_spring`, `set_hinge_limits`, `set_hinge_motor`,
  `hinge_motor_torque`, `hinge_angle`, `remove_joint`; the solver is
  `joints3d.spl`. A joint to the world uses a static body.
- Joints that share a moving body are one group, solved at once in `linked_rows3d.spl`
  (LU in the envelope; rows are objects, since arrays of numbers were read 5 times
  slower). A joint alone keeps the path of its own, as do groups over `MAX_ENTRIES`
  and `WIDE` (a hub with about 40 hinges or 65 balls, a
  net over about 14 by 14): what this list says of passes, `hold_drive`, `grip` and
  `closed_rate` holds for those only.
- In a group the matrix is J(new) W J(old)^T and is made anew in every pass; made once
  it blows chains up. Motors and stops are its last row. At its limit one becomes
  `DRIVE_FULL`, a given impulse, and the group is solved again. `MOTOR_GIVES` and
  `STOP_GIVES` make a stop win over a motor at a parallel joint; without them whichever
  row came later was dropped, and a door passed its stop.
- `soften` gives a body that is light to turn the least inertia for a stable substep
  (Andrews, Teichmann, Kry 2017) and `end_step` takes it back. It damps only the spin
  against the neighbours, as far as those do not turn alike: scaling the whole spin took
  17 % of a free chain's in 2 s, and scaling none brought the blow-ups back.
- `end_motion` does a move again that did not close (`move_again`): it costs energy and
  overruns stops. `MOST_ROUNDS` passes come first, whatever `velocity_iterations` says.
- A joint in the centre of its bodies has no lever: compare its gap with 1e-12 m too,
  or it never counts as closed.
- A slider keeps the centre of `node_b` on a line fixed to `node_a`, without
  turning. `set_slider_spring`, `set_slider_limits`, `set_slider_motor`,
  `slider_motor_force` and `slider_offset` run through the hinge code: offset
  for angle, force for torque, and `grip` is the axis itself. Its lever on `a`
  is where the anchor of `b` is now (`lever_a`), so spin and momentum stay right
  while it is far out. A held load sits lower by up to 2 g h^2.
- What a motor or stop holds is part of `solve_motion` too (`hold_drive`): left
  to `solve_position`, spinning bodies lost up to 30 % of their spin in 4 s. Its
  impulse carries over to the next substep; without that, motors in series need
  far more passes.
- Jointed bodies do not collide with each other. Cluster bodies are refused.
- `solve_motion` gives the impulse that keeps a joint closed during the move to
  the velocity too, along the levers from before the move. Do not fold it into
  `solve_position`: without it a pendulum lost 22 % of its energy in 8 s at the
  default substeps.
- Impulses carry over between substeps in the axes of the body that turns more
  easily. Kept in world axes they slow a fast light body down.
- A hinge damper gives one impulse per substep, on the smaller of the rate and
  the angle really turned. Solving it inside the iterations blew chains up, and
  the rate alone takes load off contacts. In a chain a very stiff damper acts
  too weakly: the links still fall.
- A lever that turns more than about 60 degrees in a substep loses speed, and
  the joint opens for a moment: up to 0.45 m on a 1 m arm at 3 rad a substep.
- A weld turned by exactly 180 degrees from outside stays turned.
- Hard impacts can add a little energy: a dropped five-box chain with a 20 kg
  link gained up to 13.6 J in one step out of 840 J, then settled.
- A static body with a floor collider makes a poor anchor: its jointed body
  falls through the floor. Use a separate static body without colliders.
- Both hinge stops share one impulse (`stop`): the rate the hinge would have
  without it is clamped to what the next move may turn. A speed set from
  outside gets one move before the stop sees it, so 100 rad/s can jump past.
- A motor that is not at its torque limit also takes back what the move strayed
  from `goal`, which adds up over substeps. Without that, or with a small `LEAD`,
  a loaded chain sinks. It stops when a contact blocks the hinge (`keeps_up`), or
  it would push the body through. A long loaded chain sags a little before it
  settles: 0.034 rad with 10 kg on four links.
- Motors and stops apply their twist together with the anchor push that goes
  with it (`grip`), and aim at the rate the hinge has once its anchor is closed
  (`closed_rate`). Aiming at the rate of now made two motors in series blow up.
- Contacts are solved after joints in each pass, so a motor cannot drive its arm
  through a floor. Give motors a real torque all the same: with 1e9 N m an arm
  that crushes a free box against a wall gets through after 3 to 4 s.
- A free slider gains 1 % energy in 2 s at 100 rad/s.
- Balls and welds have no limits. `joins` scans all joints for each close pair.
- `physics/simple/joints3d.spl` belongs to the Gen-1 world and is unrelated.
- Specs: `test/01_unit/lib/engine/physics/physics2/joints3d_spec.spl`, and the manual
  `test/03_system/engine/physics_3d/joint_chains3d_manual_spec.spl`.

## Heat

- `heat3d.spl`, `HeatGrid3D`: conduction in a block of box cells (finite volumes), each
  cell with its own conductivity, capacity and source; per side a held temperature, a film
  coefficient or a flux. `step(dt)` is implicit, second order with
  `implicit_part` 0.5, `settle()` gives the
  final state; both use conjugate gradients and answer false without changing anything.
- Independent of `PhysicsWorld3D`. No radiation, contact resistance, flow or
  temperature-dependent material.
- Spec and manual: `test/03_system/engine/physics_3d/heat3d_manual_spec.spl`, against exact
  solutions. Timing: `test/05_perf/physics_3d/bench_heat3d.spl`.

## Sleep (3D)

- `graph/sleep3d.spl`, `SleepIslands3D`, used with `config.sleep_enabled` (off by default):
  dynamic bodies that touch form a group, which falls asleep when all have stayed within
  1 mm and 2 mrad and under `sleep_threshold` for `sleep_time_required` s, and wakes as a
  whole. `is_sleeping(node)` tells. Speed alone is no test: it stops slow starters.
- `begin` compares places, speeds and forces with the last step, so direct writes into
  `world.bodies` wake a group too. Direct writes of mass or gravity scale do not. A change
  that no place shows needs `sleep.touch_body(body)`.
- `world.constraints` holds the contacts of awake bodies only; events go on for all.
- No sleep without the support of a static body, with a joint, under an applied force or on a moving static
  body. A 20 crate tower sways by more than 1 mm and stays awake.
- Spec: `test/01_unit/lib/engine/physics/physics2/sleep3d_spec.spl`,
  `sleep3d_wake_spec.spl`. The dry rig of
  `simple_simulation_reference_kit.zip` against exact solutions: `test/03_system/engine/physics_3d/reference_rig_manual_spec.spl`.

## Performance (3D)

- One substep without joints: `broadphase` (`broadphase/sweep3d.spl`), narrow phase
  (`narrowphase/manifold3d.spl`), depth beyond slop + `SPRING_REACH` taken back by moving
  bodies, `prepare` (bounce from the speed before gravity), gravity and forces,
  `solve_soft` (contacts as springs), bodies move, `solve` (takes out the spring's speed).
  With an active joint: `integrate` moves first and positions are corrected last.
  `baumgarte_factor` 0 turns the springs and the correction off. 20 boxes of 1 m stay
  upright for 40 s, 30 do not; a box carries 100 times its mass, 200 times needs more
  substeps; stacks in a world with a joint still lean. The stages
  write into arrays and objects that the world keeps; a settled scene reuses them
  (exception: capsule against box still returns tuples per pair). Keep it so: in a native build a returned `[f64]` or tuple costs about
  300 ns and is never freed.
- An `[f64]` field must start as `float_array()`, not `[]`; the bare literal stores
  boxed numbers in a native build. `Collider3D` is a class so that no pair copies it.
- The broadphase sweeps along x with the order kept from the last substep, and cuts y
  or z, whichever spreads wider, into lanes. `broadphase.compared_count` tells its work.
  One body far away along the other axis can flip the choice and cost about 4 times
  the comparisons (1,024 boxes on a floor, one body at y = -100); pairs stay correct.
- Effective masses and levers are computed once per substep in `ContactSolver3D.prepare`.
  The joint solver may change velocities between contact iterations, not positions.
- Contacts warm start from the impulses of the same collider pair and feature pair in
  the last substep (`ContactConstraint3DSoA.tag_last`), which relies on contacts being
  added in ascending pair order.
- Measured with a native `--release` build on a shared aarch64 machine, one thread:
  1,025 boxes at rest with 4,096 contact points take 15 to 24 ms per 1/120 s step
  (975 to 1,438 ms before). A native run still grows, about
  16 kB per step with 257 resting boxes (the per-step events are the likely cause, not
  profiled). Not there yet: SIMD, threads, and joints, see `physics_joints3d_allocates_per_row_2026_12_31`.
- Manual specs: `test/03_system/engine/physics_3d/` (use of the world, scene budgets),
  generated pages in `doc/06_spec/03_system/engine/physics_3d/`.

## Gotchas

- `sync_physics_to_scene_3d` (`core/game_loop3d.spl`) copies body poses to scene nodes. Demo:
  `examples/11_advanced/game3d/slider_arm/main.spl` (a directory argument writes frames
  without a display; no argument opens a window and needs a native build with SDL2).
- Write `as i64` when a float becomes an integer. A native build keeps the fraction in
  `val x: i64 = f`, see `native_float_into_declared_integer_keeps_fraction_2026_12_31`;
  interpreted specs do not show it.

- **STALE Gen-1 code exists in parallel — do not edit it by mistake.**
  [src/lib/nogc_sync_mut/engine/physics/simple/](../../../../src/lib/nogc_sync_mut/engine/physics/simple/)
  (`world.spl`, `world3d.spl`, `body2d.spl`, `body3d.spl`, `collision2d.spl`,
  `collision3d.spl`, etc.) is an OLDER, separate physics stack, not the
  active one. The maintained world is the TOP-LEVEL
  `src/lib/nogc_sync_mut/engine/physics/world2d.spl` /
  `world3d.spl` (SoA data, BVH broadphase, `CollisionMatrix`). Confirm the
  path before touching anything under `physics/simple/`.
- **`[C29]` fixed by `fd8e2e4b02a`**: before this change, `PhysicsWorld3D`'s
  solver only read/wrote `ang_vel_z`/`inv_inertia_z` — a 2D-shaped solver
  bolted onto 3D data — so z-axis linear/angular impulses were silently
  dropped for any contact not axis-aligned in the XY plane (the world was
  "3D" in name only). Any future edit to the 3D solver must verify all
  three axes (x/y/z) are threaded through impulse application end to end,
  not just present in the struct fields.
- **Default behavior is byte-identical.** `CollisionMatrix.all_collide()` +
  `CollisionFilter.all()` were chosen so this landing is additive/
  non-breaking for every existing physics2d caller — a regression here
  would show up as EVERY existing caller's contact set changing, which is
  the fast way to notice a `should_collide` wiring mistake.
- **Sensor/trigger contacts never reach the constraint solver.** The
  `ca.is_sensor or cb.is_sensor` check happens BEFORE `self.constraints.add`
  in both the BVH and bruteforce paths — a sensor pair only ever produces a
  `TriggerContactEvent` (2D) / is excluded from the impulse solve. A
  collider being a sensor says nothing about the other collider's
  mass/kinematic-ness — that's an orthogonal check (already present,
  `inv_mass == 0.0` on both sides skips the pair entirely).
- **3D contact events are step-buffered, never mid-solve callbacks.**
  `ContactPairTracker3D.diff` runs once per fixed step, after
  `detect_contacts()`, comparing the current step's deduped pair set
  against the previous step's — consume via `world.events()` after
  `step()` returns.

## Open Bugs

- `physics_joints3d_allocates_per_row_2026_12_31`: joints cost about 1 ms each per step.
- Compiler: `native_float_array_literal_in_constructor_is_boxed_2026_12_31`,
  `native_small_array_and_tuple_returns_leak_2026_12_31`.

None filed by either commit (`4c9697fa5d4`, `fd8e2e4b02a`) — both landed
with green specs/probes and no new `doc/08_tracking/bug/` entries. The
solver's 2D-shaped-3D-data class of bug ([C29]) is the one this feature
FIXED, not one it introduced.

## Update Rule

After research, requirements, architecture, design, implementation,
verification, or release work changes this feature area, add or refresh
links here BEFORE committing, so the next agent starts from the current
project state.

Template: `.spipe/spipe/doc/00_llm_process/template/feature_skill.md`

## Elastic parts (`elastic3d.spl`)

- Finite elements on a grid of equal box cells, small strains, one Poisson's ratio, a
  modulus per cell (0 is a hole). Deflection, stress and lowest natural frequency.
- The cells have Wilson's bending modes. Without them a beam one cell high is several times
  too stiff. Keep `elastic_cell` exact for constant stress: the rod and shear cases check it.
- Solved directly (`factor`, `find_line`) up to `MAX_BAND_WORK`, by conjugate gradients
  above it. Gradients alone called a hinged, swinging block solved and refused sheet metal.
  The number of negative pivots shows whether a lower frequency exists; inverse iteration
  alone found a wrong mode.
- `is_sound` refuses parts where rounding decides (swinging, very long or thin), by scattered
  forces and not by the answer: a moved support hides it there.
  A limit on single pivots was not enough: steel with a rubber end still swung.
- Gel and rubber under large strain need another material law; this solver does not do them.
- Manual and cases: `test/03_system/engine/physics_3d/elastic3d_manual_spec.spl`.

## Liquid (`liquid3d.spl`)

- Particles (weakly compressible SPH), flat or 3D. Walls are particles of a wall body, which
  can move and tells the force on it. Rigid bodies of `PhysicsWorld3D` do not take part.
- `WALL_DAMPING` keeps particles out of the walls. It acts along the wall normal only; along
  the line between two particles it also slowed liquid that slides past. Forces must not
  depend on the unit of length: a tank a thousand times smaller must behave the same, which
  the spec checks.
- Measured with 1 cm particles in 0.24 m of water: sloshing period 1.1% short, 8% of the
  height lost per period, waves from a paddle a tenth lower than linear theory. With a
  smoothing length of 1.3 spacings instead of 1.8 all three were much worse.
- `list_pairs` serves many steps (`LIST_MARGIN`) and never pairs wall with wall.
- Manual and cases: `test/03_system/engine/physics_3d/liquid3d_manual_spec.spl`. Against the
  measured dam break of Martin and Moyce (1952): `liquid3d_dam_break_manual_spec.spl`. Take their
  tables from the page images; the text layer mixes single runs with the means.
- `examples/11_advanced/game3d/water_tank/main.spl` writes a collapse as a scene file for
  `simple model3d view` or `render`; the viewer knows nothing about liquids.

## Gel and rubber (`gel3d.spl`)

- A block of box cells in motion, compressible neo-Hookean with viscosity, explicit steps
  (half a push, move, half a push). The volume change is taken per cell; taking it per point
  locks nearly incompressible gel.
- The viscosity acts on volume changes too: without that a block kept breathing for ever.
- Keep the steps equal (`pace`): steps that followed the wobble of undamped gel made it
  blow up. `safe_step` bounds the second derivative of the energy; cost about 4.5 microseconds per
  cell and step, native. `fit_gel` gets the shear modulus from a press test.
- Manual and cases: `test/03_system/engine/physics_3d/gel3d_manual_spec.spl`.
