# Detail Design — `orchestrator_netboot`

## Modules
| Module | Responsibility |
|---|---|
| `src/lib/common/contracts/orchestration/netboot_profile_v1.spl` | `orchestration.simple/v1` structs/enums, mode compatibility rules, MAC/IPv4/SHA-256/stable-disk-ID/path validators, deterministic `NetbootPlanV1` builder, canonical SDN encode/decode. |
| `src/lib/common/contracts/orchestration/netboot_dhcp_pxe_v1.spl` | RFC 2131 / RFC 4578 / IANA Option 93 DHCPv4 + ProxyDHCP packet codec, Option 77 iPXE loop prevention, UEFI HTTP Boot URL selection. |
| `src/lib/common/contracts/orchestration/netboot_tftp_v1.spl` | RFC 1350 + RFC 2347/2348/2349 TFTP packet codec (`RRQ`, `WRQ`, `DATA`, `ACK`, `OACK`, `ERROR`), strict filename validation, option negotiation, block slicing. |
| `src/lib/common/contracts/orchestration/netboot_ipxe_http_v1.spl` | `#!ipxe` generator (Linux + SimpleOS), verified HTTP `206` chunk-range contract (rejecting `200`/`412`/`416`), Ubuntu NoCloud & FreeBSD `bsdinstall` emitters, UEFI HTTP Boot response, 102-byte WoL magic packet. |
| `src/lib/nogc_sync_mut/orchestration/netboot_store_v1.spl` | Durable SDN store under `<root>/netboot/`, SHA-256 chunk staging, single-writer fencing epochs, cache quarantine, `UNKNOWN_EFFECT` job recovery, receipt writer. |
| `src/lib/nogc_sync_mut/orchestration/netboot_server_v1.spl` | Bounded UDP TFTP server/client, ProxyDHCP/DHCPv4 responder, WoL sender, verified chunk fetcher with disposable cache fallback. |
| `src/lib/nogc_sync_mut/orchestration/netboot_command_v1.spl` | 14 `netboot-*` CLI handlers returning canonical SDN `NetbootCommandReplyV1`. |

## Store Layout (`<root>/netboot/`)
- `profiles/<name>.sdn`, `hosts/<host_id>.sdn`, `images/<image_id>.sdn`
- `chunks/<image_sha256>/<index>.chunk`
- `volumes/<volume_id>.sdn`
- `cache/<cache_id>/<chunk_key>.bin`, `cache_quarantine/<cache_id>/<chunk_key>.sdn`
- `jobs/<job_id>.sdn`, `receipts/<receipt_id>.sdn`
- `boot/<filename>` (read-only TFTP root)

## Error & Recovery Semantics
- All writes to SDN records and chunks use `file_atomic_write_text_durable` / `file_atomic_write_bytes_durable`.
- A volume lease conflict returns `volume-fencing-conflict` without altering ownership until `netboot_store_volume_fence_v1` explicitly clears `active_writer` and increments `fencing_epoch`.
- A cache checksum mismatch deletes the corrupted `.bin`, writes a `CacheQuarantineRecord`, and triggers clean origin refetch.
- A job with `last_effect_id != ""` and empty `last_receipt_digest` recovers into `UNKNOWN_EFFECT`, blocking further effects until reconciled.
