# Feature Requirements — `orchestrator_netboot`

| ID | Requirement | Status |
|---|---|---|
| REQ-ORCH-NETBOOT-001 | Strict `orchestration.simple/v1` SDN contracts for `NetbootModeV1` (7 modes), `NetbootArchV1` (IANA Option 93 codes + SimpleOS targets), `HostInventoryV1`, `OsImageV1`, `BootProfileV1`, `HostVolumeV1`, `CacheProfileV1`, `ProvisionJobV1`, and `NetbootPlanV1`. Reject bare `/dev/sdX`/`disk0` IDs, install disks in diskless modes, missing cache profiles in cached modes, and path traversal/control characters. | Implemented |
| REQ-ORCH-NETBOOT-002 | RFC 2131 / RFC 4578 / IANA Option 93 DHCPv4 & ProxyDHCP wire codec supporting `DHCPDISCOVER`/`DHCPREQUEST` -> `DHCPOFFER`/`DHCPACK`/ProxyDHCP with Option 77 iPXE chainload-loop prevention. | Implemented |
| REQ-ORCH-NETBOOT-003 | RFC 1350 + RFC 2347/2348/2349 TFTP packet codec (`RRQ`, `DATA`, `ACK`, `OACK`, `ERROR`) with `blksize`/`tsize`/`timeout` negotiation; fail closed on `WRQ` (opcode 2) and path traversal. | Implemented |
| REQ-ORCH-NETBOOT-004 | `#!ipxe` script generator for Linux and SimpleOS with cmdline injection/secret rejection, UEFI HTTP Boot response builder, and 102-byte Wake-on-LAN Magic Packet builder. | Implemented |
| REQ-ORCH-NETBOOT-005 | Verified HTTP `206` chunk-range contract and chunk-manifest builder (1 MiB default), rejecting `200`/`412`/`416`, checked offset arithmetic, strong ETag pin, and SHA-256 verification; Ubuntu NoCloud and FreeBSD `bsdinstall` config generators with typed escaping. | Implemented |
| REQ-ORCH-NETBOOT-006 | Durable SDN store under `<root>/netboot/` with SHA-256 verified image staging and chunk indexing, single-writer `fencing_epoch` enforcement, and `UNKNOWN_EFFECT` fail-closed job recovery. | Implemented |
| REQ-ORCH-NETBOOT-007 | Disposable client SSD cache index with SHA-256 verification, quarantine on corruption, and clean origin fallback without losing host private state. | Implemented |
| REQ-ORCH-NETBOOT-008 | Live Pure-Simple UDP TFTP server, ProxyDHCP/DHCPv4 responder, and WoL sender over `std.nogc_sync_mut.io.udp.UdpSocket` supporting loopback `127.0.0.1:0` and bounded request/timeout limits. | Implemented |
| REQ-ORCH-NETBOOT-009 | `orchestrator_netboot_command_v1` CLI dispatcher returning canonical SDN for all 14 `netboot-*` commands, intercepted cleanly in non-frozen `src/app/cli/orchestrator_entry_v1.spl`. | Implemented |
