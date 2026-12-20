# Simple Container cross-host qualification

Status: OPEN — reopened 2026-12-19/20 per canonical TODO DB unblock-wave (row 365, 0c09dc4b75b; no missing physical hardware; software/policy/verification work remains). Was: BLOCKED pending the selected no-admin policy, source-matched Simple runtime, and accessible Windows Server, Linux, FreeBSD, and macOS fixtures.

The shared `RuntimeIdentityV1`/`RuntimeOperationV1` lifecycle contract and SDN capability receipt must be used by the SimpleOS and hosted providers. The provider owns native mutable state; copied capability data is descriptive, never authorization. A workload result needs a real process/task exit, exact attempt identity, bounded output, cleanup, and fresh absence evidence. A host probe alone cannot pass this TODO.

Product/default follow-up: Simple Container is the API on every supported OS.
The current Linux OCI leaf defaults to Podman only as an interim engine. Add
and qualify an in-tree rootless Simple Linux provider, then change the Linux
default after lifecycle, isolation, resource, cancellation, recovery, and
exact-ID cleanup parity pass on a live host. Retain Podman as an explicit
fallback. Windows must use its native process-isolated HCS provider rather
than Podman or a Linux VM. Track this default switch here alongside the
platform qualifications; do not infer it from a successful Podman preflight.

Platform acceptance:

- Linux: rootless Podman user namespace with real create/start/wait/stop/destroy, delegated cgroup behavior where required, and a non-root caller.
- Windows Server: process-isolated Windows containers through an authorized HCS/containerd boundary, with host/image compatibility and an unprivileged client under the selected delegation policy. Reject Hyper-V/VM substitution.
- FreeBSD: OCI/Podman jail route with explicit root authority, or a selected delegated service/VM design. FreeBSD's current native jail route must never report rootless merely because the client has no administrator prompt.
- macOS: run macOS workloads directly on macOS through a qualified native App Sandbox provider. Record signature/entitlements, actual sandbox denial, native exit, and cleanup. SimpleOS workloads run only on SimpleOS.
- Build and container scripts: emit versioned, bounded SDN receipts with distinct schemas and reject malformed input. The distributed-build preflight receipt remains a prerequisite, not a live two-worker PASS.

Research, design, implementation ownership and proposed tests: [parallel plan](../../03_plan/agent_tasks/simple_container_cross_host_parallel_2026-09-26.md). A PR for the prior handoff has not been published because GitHub writes are blocked in this session; do not merge this larger feature before review and executable platform evidence.

The Linux lifecycle and non-root qualification have a separate [host TODO](simple_container_linux_rootless_qualification_2026-09-27.md) so they can be completed on a Linux machine without conflating a capability probe with a managed workload.

Windows Server [HCS qualification](simple_container_windows_server_qualification_2026-09-27.md), FreeBSD [jail qualification](simple_container_freebsd_jail_qualification_2026-09-27.md), and [native macOS qualification](native_macos_simple_container_2026-09-27.md) have separate host TODOs. Each requires a source-matched Simple runtime and live native identity, exit, authority, isolation, and cleanup evidence. SimpleOS remains a separate native kernel provider.

Knowledge routing is also pending: `doc/00_llm_process/knowledge_registry.sdn` has no exact feature route for this lane. Add its route and selection receipt only after coordinating ownership of that already-dirty registry.

## 2026-12-09 macOS Apple Silicon (M4) Host Qualification Update (TODO 365 macOS verified; cross-host Linux/FreeBSD remain host-pending)

- **macOS Host:** `Darwin Yoons-MacBook-Air.local 25.5.0` (`macOS 26.5` `25F71`, Apple M4 `aarch64-apple-darwin`, `RELEASE_ARM64_T8132`).
- **macOS Verification (`tmp/w2_darwin_live_verify_bin`, sha256 `49154ca306c61eda1b3c8f6837bd3f07664cd6677c366cb3d0cfc3702c895878`, `1m9s`, `FAILURES=0`):**
  - `ContainerHostCapabilityV1` SDN round-trip + cross-host admission/refusal (`macos` `native-sandbox` admitted; `macos-native-container-unsupported`; `virtual-machine-not-simple-container`) verified `PASS`.
  - Pure-Simple N3 Seatbelt (`SECTION_3_N3_SEATBELT_LIVE: PASS`, TODOs `472`/`867`), native App Sandbox (`SECTION_4_APPSANDBOX_CROSS_HOST: PASS`, TODO `362`), Caret Seatbelt (`SECTION_5_CARET_SEATBELT_LIVE: PASS`, TODO `1097`), and Caret + `simple_orchestrator` + `agy` (`SECTION_6_ORCH_AGY: PASS`, TODOs `888`/`1095`) all passed on Apple M4.
  - Note on `TODO 342` (`profile_switchable_container_algorithms`): remains blocked on shared `TODO 341` and Wave 5 Stage-4 CLI.
  - Cross-host status: macOS leg qualified here; Linux rootless (`348`), Windows HCS (`353` / already closed `#11946`/`#12541`), and FreeBSD jail (`354`) keep their separate host gates.
