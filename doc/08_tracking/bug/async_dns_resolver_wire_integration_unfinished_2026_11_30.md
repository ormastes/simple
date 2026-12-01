# Async DNS resolver wire integration is unfinished

- **Status:** OPEN (P2)

The Windows whole source-doctest campaign at `edb548cd1500a2df847aafbea1ffa4b8c1c10e74` tried the resolver's Usage fence. It contained only commented calls, with no executed query or assertion, and failed on the private diagnostic builder import. That fence is not evidence that DNS works.

The substantive gap is visible in the implementation: `AsyncResolver.query_nameserver` obtains `dns_build_a_query(...).bytes()` and sends those bytes to UDP port 53. The builder's `dns_serialize_message` returns diagnostic text beginning `DNS-MESSAGE:`, followed by ID/FLAGS/Q fields. It is not a DNS wire packet. The companion parser uses the same diagnostic representation.

The source header now needs an explicit in-development status and an illustrative text fence. This corrects the documentation's evidence claim; it does not implement DNS or convert its earlier placeholder into a passing test. Track **one unfinished, not-run Usage example** in campaign reconciliation.

The existing `test/01_unit/lib/nogc_async_mut/dns/resolver_spec.spl` checks a byte-to-text conversion helper using literal diagnostic text. Preserve that helper test untagged; it does not qualify DNS wire interoperability.

Completion requires real DNS wire encoding/decoding, explicit legal provider boundaries, malformed-response checks and deterministic async UDP query/response integration. The private builder should not simply be made public to hide those missing contracts. The issue remains open after the documentation correction.
