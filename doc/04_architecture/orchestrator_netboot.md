# Architecture — `orchestrator_netboot`

```mermaid
flowchart TB
  CLI["src/app/cli/orchestrator_entry_v1.spl (non-frozen)"] --> CMD["std.nogc_sync_mut.orchestration.netboot_command_v1"]
  CLI --> LEGACY["app.orchestrator.command.orchestrator_command_v1 (frozen, untouched)"]
  CMD --> STORE["std.nogc_sync_mut.orchestration.netboot_store_v1"]
  CMD --> SRV["std.nogc_sync_mut.orchestration.netboot_server_v1"]
  STORE --> C_PROF["std.common.contracts.orchestration.netboot_profile_v1"]
  STORE --> C_HTTP["std.common.contracts.orchestration.netboot_ipxe_http_v1"]
  SRV --> C_DHCP["std.common.contracts.orchestration.netboot_dhcp_pxe_v1"]
  SRV --> C_TFTP["std.common.contracts.orchestration.netboot_tftp_v1"]
  SRV --> C_HTTP
  SRV --> STORE
  SRV --> UDP["std.nogc_sync_mut.io.udp.UdpSocket"]
  STORE --> IO["std.nogc_sync_mut.io.{file_ops,dir_ops}"]
```

## Layering & Ownership
1. **Pure contracts (`src/lib/common/contracts/orchestration/netboot_*.spl`):** No sockets, no filesystem I/O. Strict validation, wire codecs, script/autoinstall rendering, and canonical SDN serialization.
2. **Runtime & durable store (`src/lib/nogc_sync_mut/orchestration/netboot_*.spl`):** Durable atomic SDN store under `<root>/netboot/`, SHA-256 verified chunk staging, single-writer `fencing_epoch` enforcement, disposable SSD cache quarantine, `UNKNOWN_EFFECT` job recovery, bounded UDP TFTP/ProxyDHCP/DHCPv4 servers, and WoL sender.
3. **CLI dispatch (`src/app/cli/orchestrator_entry_v1.spl`):** Intercepts `netboot-*` commands cleanly before falling through to frozen `orchestrator_command_v1`.
4. **Qualification boundary:** Local verification covers pure-Simple codecs, store durability, fencing, cache quarantine, and loopback UDP (`127.0.0.1:0`). Bare-metal PXE, Redfish BMC, Windows WinPE, FreeBSD VM, and SimpleOS hardware installs remain external hardware gates.
