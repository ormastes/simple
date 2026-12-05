# Engine2D compositor: Web damage revision API is called by specs but does not exist

- **ID:** engine2d_compositor_web_damage_revision_api_missing_2026-11-13
- **Status:** CLOSED (stale — already implemented at tip)
- **Severity:** P3
- **Found by:** UI batch B, while fixing the 8K frame-switch receipt
  (`web_draw_ir_8k_frame_switch_native_build_timeout_2026-08-11.md`)

## Evidence

`Engine2dCompositorBackend` (`src/os/compositor/compositor_engine2d.spl`) has
no method `render_web_draw_ir_composition_resources_revision` and no fields
`web_effective_damage_mode` / `web_effective_damage_reason`. `git grep` over
`src/` finds no definition of any of the three.

They are used by:

- `test/01_unit/os/compositor/engine2d_frame_switch_receipt_spec.spl:75-86`
  ("replaces prior LOCAL damage with NONE on an exact Web cache hit");
- `test/01_unit/os/compositor/host_external_content_damage_boundary_spec.spl:277-309`;
- `test/01_unit/check/web_8k_retained_surface_payload_contract_spec.spl:20`
  (as a source-text expectation).

Measured on release/1.0.0 `35144b7f5e93`, Rust seed: the receipt spec's fourth
example fails with `method render_web_draw_ir_composition_resources_revision
not found on type object (receiver value: Engine2dCompositorBackend(...))`.

## Expected

A Web-producer entry point that plans damage against the retained revision:
`DAMAGE_PLAN_LOCAL` with non-empty rects when content changes under a new
revision, and `DAMAGE_PLAN_NONE` with reason `web-revision-cache-hit` and no
rects on an exact repeat, as the spec states.

## Not done here

Implementing it means choosing how Web damage planning composes with the
existing `render_draw_ir_composition_resources_revision_damaged` path; that
is a design decision for the compositor owner, not a missing one-liner. The
failing example is left failing.

## Resolution 2026-11-29 (p3-wd, stale-closed)

- **Already fixed at tip** (`src/os/compositor/compositor_engine2d.spl` landed in `4477ab4a05a` / `0148238a793` / `0c8a7fe8da3`):
  - `Engine2dCompositorBackend` defines `web_effective_damage_mode`, `web_effective_damage_reason`, `web_effective_damage_valid`, and `web_effective_damage_rects` (`src/os/compositor/compositor_engine2d.spl:238-241`).
  - `Engine2dCompositorBackend.render_web_draw_ir_composition_resources_revision` is implemented at `src/os/compositor/compositor_engine2d.spl:773-927`.
- **Verification (`SIMPLE_LIB=C:/dev/lanes/p3-wd/src C:/dev/keep/seeds/simple-local-20261127l.exe test ...`):**
  - `test/01_unit/os/compositor/engine2d_frame_switch_receipt_spec.spl`: `outcome=OK declared>=5 executed=5 passed=5 failed=0`
  - `test/01_unit/os/compositor/host_external_content_damage_boundary_spec.spl`: `outcome=OK declared>=7 executed=7 passed=7 failed=0`
  - `test/01_unit/check/web_8k_retained_surface_payload_contract_spec.spl`: `outcome=OK declared>=2 executed=2 passed=2 failed=0`
- **Status:** `closed` (stale). Shard `doc/08_tracking/bug/db/engine2d_compositor_web_damage_revision_api_missing_2026-11-13.sdn` created and sealed.
