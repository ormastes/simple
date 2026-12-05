# Signed offline package-ID search preview

Status: AUTHORED_UNRUN. No pkg main dispatch, hosted search or index cutover.

`search_offline_registry_packages(binding_path, snapshot_directory, registry,
query, kind)` supports explicit absolute trusted binding and imported signed
snapshot roots through existing bounded/no-follow owners. It verifies snapshot
Ed25519 scope, authenticated policy bytes, every advertised release shard and
every referenced sidecar before returning results, including entries that do not
match the query. Missing, malformed, truncated, expired, mismatched, duplicate or
over-budget metadata returns an error rather than a false empty result. No archive
object is opened and no package code executes. The imported snapshot is a signed
point-in-time view, not knowledge of unimported future moderation.

The profile caps at 256 canonical two-hex shards, 4,096 total releases and 16 MiB
aggregate metadata. Unknown shard lengths reserve the existing 1-MiB bounded
reader allowance before reading; exact sidecar lengths reserve their signed
budget. Individual metadata parsers retain their tighter current limits. State is
bounded to one decoded shard/sidecar at a time plus identity/result maps. Verify
all package identities match their hashed sparse shard and reject repeated exact
package/version identities. Small catalogs intentionally pay full scan cost; this
does not claim a scalable hosted full-catalog search implementation.

Search matches a bounded nonempty case-normalized package-ID substring, with an
optional exact package-kind filter. Results include every matching permitted
version, sorted lexically by canonical scoped package ID plus exact version; no
latest-version/target-compatibility claim is made. Package, publisher and exact
version denials hide releases; digest denials hide a release only when every
declared artifact is denied. Existing policy/snapshot/release bindings are checked
before applying moderation. This profile does not invent unsupported delist/yank
metadata or infer them from install denials.

Persistent registry rollback floors are reused and advanced after valid snapshot
and policy verification, even if a later advertised object is unavailable. Search
may write this authenticated freshness state; it does not write installations or
download caches. Before returning, require that no newer local snapshot/policy
floor superseded the scan and recheck actual clock against earliest observed
release/policy/snapshot expiry. The trusted root and ancestors remain stable under
the existing imported-snapshot filesystem contract. Public model helpers are not
an alternate authority path.

Focused unit spec covers real sidecar decoding, per-variant digest denial,
package/publisher/version bans, malformed/expired policy refusal and query bounds.
Before CLI qualification run against an independently OpenSSL-signed imported
fixture (existing test/fixtures/pkg/signed_registry.py exporter): correct match,
no-match and kind filter, deterministic shuffled shard order, no .spk present,
signature tampering, missing/truncated sidecar/shard, expired signed policy,
known newer rollback floor and all profile budgets. No execution is claimed here.

Remaining work: root-owned command adapter/output, real signed fixture execution,
hosted sparse/generated search-index protocol with authentication and moderation,
ranking/description fields, pagination and measured memory/performance. Existing
snpm placeholder search must not claim this profile until explicitly adapted.
