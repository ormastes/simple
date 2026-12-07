# Async I/O capability owner imports are private

- **Status:** FIXED (P2) — `pub fn net_backend_capabilities` and `pub fn rdma_is_enabled` verified in tree with `capability_owner_imports_spec.spl` (2/2 PASS) and `capability_owner_imports_prevention_spec.spl` (2/2 PASS, seed interpreter)

The frozen Windows whole source-doctest campaign failed the `IoDriver` Usage example before execution because its explicit `std.io.net_backend.net_backend_capabilities` import was private. The capability owner also imports private `std.io.rdma.rdma_is_enabled`.

Both functions are implemented pure model boundaries. The first constructs capability flags from its explicit inputs and leaves packet I/O, SR-IOV and RDMA false. The second checks explicit enablement and a nonzero protection-domain identifier. Neither creates a network transport or supplies hardware evidence.

The narrow repair makes exactly these two intended owner imports public, preserving their signatures and bodies. Focused verification must execute the actual driver timeout example, check the constructor's flag mapping and false accelerator flags, and check disabled, missing-domain and enabled configuration predicates.

Do not infer RDMA hardware readiness from these pure configuration cases. Actual hardware/provider proof remains the separate `rdma_provider_hardware_ready` contract. No additional capability helper or transport should become public as part of this repair.

The first focused run passed both pure model scenarios, including all four enablement/domain combinations. Those scenario bodies were not changed or repeated. A stronger oracle on the driver example then exposed a separate timer wait/clock bug; that red scenario moved to `driver_timer_wait_spec.spl` and passed after its separately tracked repair. The timer run's real owner context also verifies that these two public import declarations are usable by the original driver example.

Evidence: `build/verify/windows-whole-tests-20261130/net-capability-imports/fixed-1.log` and `io-timer-wait/fixed-1.log`, producer SHA-256 `6a34e043d409575d97018a1909764863936f291dba75a9c1ebcaf518b7024c5b`, default canonical Simple runner on the explicitly selected P1 seed, no Rust runner override. No MC/DC or native/hardware qualification is claimed.
