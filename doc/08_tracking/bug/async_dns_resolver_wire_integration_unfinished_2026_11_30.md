# Async DNS resolver wire integration is unfinished

- **Status:** FIXED (P2)

The Windows whole source-doctest campaign at `edb548cd1500a2df847aafbea1ffa4b8c1c10e74` tried the resolver's Usage fence. It contained only commented calls, with no executed query or assertion, and failed on the private diagnostic builder import. That fence is not evidence that DNS works.

The substantive gap is visible in the implementation: `AsyncResolver.query_nameserver` obtains `dns_build_a_query(...).bytes()` and sends those bytes to UDP port 53. The builder's `dns_serialize_message` returns diagnostic text beginning `DNS-MESSAGE:`, followed by ID/FLAGS/Q fields. It is not a DNS wire packet. The companion parser uses the same diagnostic representation.

The source header now needs an explicit in-development status and an illustrative text fence. This corrects the documentation's evidence claim; it does not implement DNS or convert its earlier placeholder into a passing test. Track **one unfinished, not-run Usage example** in campaign reconciliation.

The existing `test/01_unit/lib/nogc_async_mut/dns/resolver_spec.spl` checks a byte-to-text conversion helper using literal diagnostic text. Preserve that helper test untagged; it does not qualify DNS wire interoperability.

Completion requires real DNS wire encoding/decoding, explicit legal provider boundaries, malformed-response checks and deterministic async UDP query/response integration. The private builder should not simply be made public to hide those missing contracts. The issue remains open after the documentation correction.

## Resolution (2026-12-07)

- Added binary-safe `[u8]` UDP send support to `IoDriver` (`submit_udp_send_bytes` / `_OP_UDP_SEND_BYTES` in `src/lib/nogc_async_mut/io/driver.spl`) and `AsyncUdpSocket.send_bytes_to` (`src/lib/nogc_async_mut/io/udp.spl`).
- Added RFC 1035 wire encoder/decoder in `src/lib/nogc_async_mut/dns/wire.spl` with `0xC0` pointer decompression, forward/loop jump bounds checks, truncated header/label/RR rejection, and full-byte `dns_int_to_byte`/`dns_byte_to_int` in `src/lib/nogc_async_mut/dns/utilities.spl`.
- Replaced `DNS-MESSAGE:` diagnostic builder/parser paths in `src/lib/nogc_async_mut/dns/build.spl` and `parse.spl`, modernized legacy `.size()`/`.get()`/`.append()` array/text calls and `val int_result` mutability across `query.spl`, `resolve.spl`, `parse.spl`, `utilities.spl`, and wired `AsyncResolver.query_nameserver` (`src/lib/nogc_async_mut/dns/resolver.spl`) to real `IoDriver` + `AsyncUdpSocket` send/recv polling.
- Verified with `test/01_unit/lib/nogc_async_mut/dns/resolver_spec.spl` (1/1 passed, preserved untagged), `test/01_unit/lib/nogc_async_mut/dns/wire_packet_repro_spec.spl` (4/4 passed), `test/02_integration/lib/nogc_async_mut/dns/async_resolver_loopback_prevention_spec.spl` (3/3 passed), and `bin/local/simple check src/lib/nogc_async_mut/dns/resolver.spl`.
