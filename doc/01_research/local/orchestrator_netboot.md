# Local Research — `orchestrator_netboot`

- **Scope:** Plan 3 (`simple_orchestrator_network_boot_and_host_provisioning_plan.md`) pure-Simple network boot, provisioning contracts, DHCPv4/PXE/TFTP/iPXE/HTTP-206 codecs, durable SDN store with fencing & cache quarantine, loopback UDP server, and non-frozen CLI routing.
- **Frozen-source check:** `src/app/orchestrator/` and `src/os/` are `phase1_frozen` in `config/check/frozen_migrated_sources.sdn` and MUST NOT be edited.
- **Non-frozen integration point:** `src/app/cli/orchestrator_entry_v1.spl` intercepts `netboot-*` commands and delegates to `std.nogc_sync_mut.orchestration.netboot_command_v1.orchestrator_netboot_command_v1`.
- **Reused stdlib facades:**
  - `std.nogc_sync_mut.io.udp.UdpSocket` (loopback `127.0.0.1:0` tested with bounded timeouts)
  - `std.nogc_sync_mut.io.file_ops` (`file_atomic_write_text_durable`, `file_atomic_write_bytes_durable`, `file_read_regular_no_follow_bounded_bytes`)
  - `std.nogc_sync_mut.io.dir_ops` (`dir_create_all`, `dir_list`, `is_dir`, `dir_remove_all`)
  - `std.common.crypto.sha256` (`sha256_text`, `sha256_bytes`)
  - `std.common.sdn.{value,parser,encode}` (canonical SDN encode/decode)
  - `std.common.text_bytes` (`text_to_utf8_bytes`, `bytes_to_text`)
- **Gap closed:** No integrated pure-Simple PXE/ProxyDHCP/TFTP/iPXE/HTTP-206 chunk-verification/fencing/cache-quarantine contract or CLI lane previously existed outside frozen trees.
