# System Test Plan — `orchestrator_netboot`

| Spec | Layer | Focus |
|---|---|---|
| `test/01_unit/lib/common/contracts/orchestration/netboot_profile_v1_spec.spl` | Unit | Modes, IANA Option 93 codes, MAC/IPv4/disk/path validators, mode invariants, SDN round-trip, plan determinism |
| `test/01_unit/lib/common/contracts/orchestration/netboot_dhcp_pxe_v1_spec.spl` | Unit | DHCPv4/ProxyDHCP round-trip, Option 93/77 routing, iPXE loop prevention, legacy BIOS policy |
| `test/01_unit/lib/common/contracts/orchestration/netboot_tftp_v1_spec.spl` | Unit | TFTP RRQ/OACK/WRQ/DATA/ACK codec, RFC 2347/2348/2349 negotiation, traversal rejection |
| `test/01_unit/lib/common/contracts/orchestration/netboot_ipxe_http_v1_spec.spl` | Unit | HTTP 206 chunk verification (rejecting 200/ETag/tamper), `#!ipxe` generation & injection guard, NoCloud/bsdinstall, WoL 102-byte packet |
| `test/02_integration/lib/orchestration/netboot_udp_and_store_spec.spl` | Integration | Loopback UDP (`127.0.0.1:0`) TFTP RRQ/OACK/WRQ/DATA/ACK & DHCPDISCOVER->DHCPOFFER, chunk tamper rejection, fencing conflict, cache corruption quarantine/fallback, `UNKNOWN_EFFECT` recovery |
| `test/03_system/app/orchestrator/feature/orchestrator_netboot_spec.spl` | System | End-to-end 14-command CLI SDN workflow |
