# Module path derivation breaks when the checkout root is named `src`

Status: OPEN. Found on 2026-12-01 in the Enrolled-Linux-Host guest run. Worked
around in `scripts/check/check-linux-orchestrator-host-qemu.shs`, which now
uses `/opt/simple/checkout` as the guest root.

## Observed

The guest source checkout was at `/opt/simple/src`, so stdlib files lived under
`/opt/simple/src/src/lib/...`. The binary was the P4 diagnostic, hand-packaged
by the Rust seed interpreter.

- `simple run test/fixtures/container/podman_live_launch_template_gen.spl` failed
  at parse with the error below.
- The `simple test` runs did not fail at parse. They completed HIR (288/288
  modules) under mis-derived names such as
  `build.scv.snapshots.<rev>.src.app.test_runner_new.test_db_lane_main`.
- In the same runs the runner's test-db lane failed with
  `Interpret error in build.scv.snapshots.<rev>.src.app.test_runner_new.test_db_lane_main: for loop over a non-ite…`.
  It is not yet known whether that error is a consequence of the mis-derived
  names.

```
entry-closure module surface error: module surface name disagrees with its path
derivation: path=/opt/simple/src/src/lib/common/build_manager/group_process_stream_protocol_v2.spl
module_name=lib.common.build_manager.group_process_stream_protocol_v2
derived=src.lib.common.build_mana...
```

## Cause (from source)

The check is in `ModuleSurfaceRegistry` admission,
`src/compiler/20.hir/hir_lowering/module_surface_registry.spl:277-299`. It
compares `module_name` with `module_logical_name_from_path(canonical_path)`. That
function calls `module_source_relative_path`
(`src/compiler/00.common/module_path_naming.spl:197`), which drops "everything
before an absolute `/src/`". On this path the first `/src/` is the checkout
root itself. So any absolute checkout path that contains a
directory named `src` above the repository root yields the name `src.lib.*`
instead of `lib.*`.

The `admit_path_rest` carve-out in the same function makes the same
first-occurrence assumption.

## Expected

The derivation should be relative to the source-inventory root, which is the git
root the SCV admission already knows. It should not depend on the first `/src/`
substring of an absolute path.
