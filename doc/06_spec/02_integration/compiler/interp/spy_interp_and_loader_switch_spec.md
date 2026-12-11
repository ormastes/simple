# Selective Interpreter ExecIR Routing, 8-Slot Hot-Swap Pins & GPU Fences

- **Source Spec:** [spy_interp_and_loader_switch_spec.spl](../../../../test/02_integration/compiler/interp/spy_interp_and_loader_switch_spec.spl)
- **Source Hash (SHA-256):** `59a661415c6c4d79154e5666b43c92c1d65ce3ed9faa94cccc4e18b5e61f30fb`
- **Status:** Active

## Purpose & Audience

Documents selective per-function `ExecIR` vs `CheckedTreeWalk` interpreter dispatch, loader 8-slot hot-swap pin retention (`SMF-E-HOTSWAP-FULL`), and GPU multi-stream fence/adapter qualification for runtime, loader, and device engineers.

## Scope & Preconditions

- Modules covered: `compiler.interp.{mir_interpreter, spy_checked_dispatch_v1}`, `compiler.loader.spy_variant_switch_v1`.
- Preconditions: maximum 8 resident generations simultaneously pinned across live frames/fibers.

## Primary Workflow

1. Route Spy-selected functions through `CheckedTreeWalk` while leaving unrelated siblings on the fast `ExecIrFastPath`.
2. Switch prepared native code variants atomically, pinning active frames and surfacing `SMF-E-HOTSWAP-FULL` under 8-generation saturation until unwind releases a pin.
3. Validate GPU stream fences before buffer reuse and mark missing device adapters explicitly unsupported.

## Scenarios

- Step 1: Compare `ExecIrFastPath` vs `CheckedTreeWalk` routing across `enable`, `disable`, and epoch-2 `re-enable` transitions on sibling vs target functions.
- Step 2: Pin 8 generations, assert the 9th triggers `SMF-E-HOTSWAP-FULL`, confirm failed staging rolls back cleanly, unwind a frame to reclaim slot capacity, and refuse mismatched build manifests with `LOADER-E-STALE-MANIFEST`.
- Step 3: Verify unfinished GPU stream fences flag `premature_recycle=true` while missing device adapters return `unsupported_device=true`.

## Verification & Expected Outcomes

Unselected sibling functions remain eligible for `ExecIR`; pinned old code stays valid until frame exit; premature host buffer reuse on async GPU streams is caught cleanly.

## Evidence & Provenance

```text
selected=CheckedTreeWalk; sibling=ExecIrFastPath; disabled=ExecIrFastPath; epoch2=CheckedTreeWalk
slot_cap_err=SMF-E-HOTSWAP-FULL; failed_stage=RolledBackKeepPrevious; unwind_gen=9; stale=LOADER-E-STALE-MANIFEST
gpu_premature_recycle=true; gpu_no_device_unsupported=true
```

## Requirements Traceability

- `REQ-SAN-006` · `REQ-SAN-010` · `REQ-SAN-011` · `REQ-SAN-013` · `REQ-SAN-018` · `REQ-SAN-028` · `REQ-SPY-004` · `REQ-SPY-006` · `REQ-SPY-011`

## Unsupported Modes & Limitations

- Host-only runs lacking an instrumented device backend cannot claim device kernel execution coverage (`device_scope_covered=false`).

## Troubleshooting & Recovery

- On `SMF-E-HOTSWAP-FULL`, wait for suspended fibers holding older generations to unwind or cancel long-lived idle tasks before switching variants again.

## Generation History

- Generated and verified against SHA-256 `59a661415c6c4d79154e5666b43c92c1d65ce3ed9faa94cccc4e18b5e61f30fb` on 2026-12-11.
