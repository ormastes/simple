# engine2d_render_evidence_spec.spl fails to load: missing `os.kernel.arch.x86.render_capture_ack` module (2026-08-08)

**Status:** FIXED — projected from `bug_db.sdn` status `fixed` on 2026-12-11; this record had no Status line.
## RESOLVED 2026-11-25 — missing module now exists

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

## Resolution 2026-11-25

The unblock condition is met on release/1.0.0 (dfbd7c9d765):
`src/os/kernel/arch/x86/render_capture_ack.spl` exists and exports both
`render_capture_control_wire_byte_count()` (line 13) and
`render_capture_control_wire_byte_at(...)` (line 16) — exactly the two
symbols the spec imports at
`test/01_unit/os/compositor/engine2d_render_evidence_spec.spl:36-39`
(`use os.kernel.arch.x86.render_capture_ack.{...}`), so the
`Cannot resolve module` load failure no longer applies.

Verification limit: executing the spec at this HEAD is blocked by the
source/binary inconsistency — the pinned Rust seed rejects the
`@representation_boundary` decorator added by cfd89933699, so
`bin/simple.exe test` fails loading the test runner itself
(`test_runner_client.spl:9:1`) before any spec runs. Resolution verified by
code inspection (module present, export names match the spec's import).

## Summary

`test/01_unit/os/compositor/engine2d_render_evidence_spec.spl` fails at
module-load time, both in-container and on the host, with:

```
error: semantic: Cannot resolve module: os.kernel.arch.x86.render_capture_ack
error: test-runner: no examples executed
Results: 1 total, 0 passed, 1 failed
```

Found while running unit B3 (container-run verification of the existing 2D
suite,
`doc/03_plan/ui/testing/render_2d_vulkan_functional_coverage_plan_2026-08-07.md`).

## Evidence

Reproduces identically:
- In-container: `docker run ... simple test 'test/01_unit/os/compositor/engine2d_render_evidence_spec.spl' --no-session-daemon --sequential` — `Results: 1 total, 0 passed, 1 failed`.
- On host: `bin/release/x86_64-unknown-linux-gnu/simple test test/01_unit/os/compositor/engine2d_render_evidence_spec.spl --no-session-daemon --sequential` — same failure, same duration (~750ms-1.7s), confirming this is a PRODUCT defect, not a container-environment artifact.

The spec (`test/01_unit/os/compositor/engine2d_render_evidence_spec.spl:36-39`)
imports:

```
use os.kernel.arch.x86.render_capture_ack.{
    render_capture_control_wire_byte_at,
    render_capture_control_wire_byte_count
}
```

`find src/os/kernel/arch/x86*` shows only `x86_32/` and `x86_64/` — no bare
`x86/` directory, and `render_capture_control_wire_byte_at` /
`render_capture_control_wire_byte_count` do not appear anywhere in the tree
(`grep -rln "render_capture_control_wire_byte_at" src/` returns nothing). The
module this spec imports from was apparently never created — only the
neighbouring wire-encoding helper `backend_render_capture_control_line` in
`src/lib/common/renderdoc/backend_render_receipt_wire.spl` exists.

## Impact

The whole spec file (1 declared example) fails to load, so 0 examples
execute. This is the only red in the 14-spec B3 verification sweep of the
engine2d/render_opt/compositor/virtio surface; all 13 other specs pass
(151 examples, 0 failures across them).

## Unblock condition

Either create
`src/os/kernel/arch/x86/render_capture_ack.spl` exporting
`render_capture_control_wire_byte_at` and
`render_capture_control_wire_byte_count` (per-arch wire-byte accessors for
the capture-control line encoded by
`backend_render_capture_control_line`), or fix the spec's import path if the
functions were relocated/renamed elsewhere and the spec is simply stale.

## Filed by

Unit B3, `doc/03_plan/ui/testing/render_2d_vulkan_functional_coverage_plan_2026-08-07.md`,
2026-08-08. Out of scope to fix here — B3 is verification-only (collision
set: read-only, script file only).

