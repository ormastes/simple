# Simple Orchestrator Network Boot CLI Workflow

Spec: `test/03_system/app/orchestrator/feature/orchestrator_netboot_spec.spl`
Requirements: `REQ-ORCH-NETBOOT-009` (plus unit/integration specs covering `REQ-ORCH-NETBOOT-001..008` and `NFR-ORCH-NETBOOT-001..006`).

## Scenario: End-to-end `netboot-*` CLI lifecycle
1. Run `netboot-help` and verify canonical SDN lists all provisioning commands including `netboot-plan`.
2. Run `netboot-init` against a clean temporary store root and verify `NetbootInitResult`.
3. Stage a SHA-256-verified OS image (`lab-linux-r1`) into the durable store chunk index.
4. Bind a UEFI host (`lab-guest-a`) via `netboot-host-bind` and add a `diskless_image` profile (`lab-diskless-a`) via `netboot-profile-add`.
5. Compute a deterministic dry-run plan via `netboot-plan` and verify `NetbootPlanResult` with `risk_class: network_state`.
6. Render an `#!ipxe` boot script via `netboot-ipxe-script` and verify the `#!ipxe` header and parameters.
7. Run `netboot-wol --dry-run=true` and confirm a 102-byte Wake-on-LAN Magic Packet plan.
8. Acquire a single-writer volume lease (`epoch=1`) for `lab-guest-a`, confirm a competing acquire for `lab-guest-b` fails with `LEASE_CONFLICT`, and fence the volume at `epoch=1`.
9. Inspect disposable cache state via `netboot-cache-inspect`.
10. Render Ubuntu NoCloud (`#cloud-config`) and FreeBSD `bsdinstall` (`ZFSBOOT_DISKS`) unattended installer configs with stable disk identities.

## Qualification Boundary
Local execution validates pure-Simple codecs, store durability, fencing epochs, cache quarantine, loopback UDP (`127.0.0.1:0`), and SDN CLI output. Physical bare-metal PXE, Redfish BMC, Windows WinPE, FreeBSD VM, and SimpleOS hardware provisioning remain separate hardware gates.
