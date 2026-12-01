# Public GitHub Releases artifact provider boundary

The focused RC.71 diagnostic exercised the URL rules, signed selection
binding, query preservation, and rejection cases. Network qualification
depends on the transport integration below.

- `app.pkg.registry_github_artifact` binds an already verified release reference,
  sidecar/package identity and exact selected archive digest/length to a pinned
  public `github.com/<owner>/<repo>/releases/download/<tag>/<asset>` URL.
- `std.nogc_sync_mut.http_client.github_artifact_endpoint_v1` validates that origin
  and the one permitted redirect destination, exact
  `release-assets.githubusercontent.com` over HTTPS on port 443.

`GithubArtifactHttpTargetV1` is separate from the existing bounded general HTTP
target. The origin role and redirected CDN role are distinct. The immutable
request target preserves allowed query bytes verbatim, including percent escapes
and plus signs. The origin URL limit is 2,048 bytes and the redirect URL limit
is 8,192 bytes.
Foreign/suffix/userinfo authorities, explicit ports, relative URLs, fragments,
raw controls/spaces/backslashes, malformed escapes and percent-encoded control/
backslash bytes are refused with fixed error codes. Paths additionally refuse
encoded slash/percent/query/fragment delimiters and dot traversal. These narrow
profile choices intentionally exclude some otherwise legal URLs/tags. The public
provider accepts only bounded public IPv4 dial addresses; unsupported IPv6 and
non-public/reserved address ranges fail closed. It does not replace TLS hostname
and certificate verification. There is no wildcard CDN allowlist or implicit
support for API/private-auth/Enterprise GitHub/rename/latest routes.

The classifier does not prove publisher repository ownership. The registry's
signed admission authorizes its exact reviewed location. Caller-created public
structs do not establish signature/TLS/redirect-hop provenance. The transport
owner must obtain Location from the authenticated response to the original
signed origin, allow at most one HTTP 302 hop, close its origin handle before connecting
to the CDN, retain one absolute deadline, and never follow a redirect from CDN.
No bearer/cookie/referer headers should be forwarded. Query data must not enter
logs, diagnostics, receipts, lockfiles or persistent caches; errors never contain
the supplied URL. The wire request still necessarily contains the secret query.

The remaining transport integration will select this provider in `registry_spool`
from the signed release location. The artifact transport will read the bounded
response header and apply HTTP 302 handling before opening the CDN stream. The
final artifact response must use exact
signed Content-Length, accepted artifact MIME profile (octet-stream or gzip),
no transformed content, actual EOF, and the spool's exact SHA-256 verification.
Current shared artifact parser's strict octet-stream and Connection:close rules
need an artifact-provider-specific adaptation; `release/github.spl` uploads `.spk`
as application/gzip. Do not route downloads through privileged publishing SFFI.

Suggested retry policy: one operation-wide extra attempt, preserving the same
signed origin/digest/length and absolute deadline, at most one redirect per
attempt. Retry only classified transient transport/429/502/503/504 conditions;
close/reset the failed private spool first. Never retry malformed authority,
policy/hash/length/framing failure, permit registry substitution, or multiply
nested retries. No retry implementation is included by this policy slice.

Tests: focused SSpec plus executable
`test/diagnostic/package_github_artifact_provider_probe.spl` cover signed-location
length binding, exact query preservation,8192byte boundary, authority/URI/address
refusals and unchanged metadata strictness. The executable fixture passed via
the admitted rc.71 direct-run interpreter on2026-12-01 after correcting UTF-8 BOM
parse failures; log:`D:/t/package-github-artifact-provider-rc71-bomfix.log`, exit0.
The SSpec wrapper remains unrun; no live network behavior was tested. Required
transport tests remain fragmented302headers, bounded redirect-body discard,
onehop/handle/deadline/retry limits, final exact length/hash/trailing/truncation
and absence of raw query in all provider diagnostics.

Primary provider references checked2026-12-01:
[release asset API200/302behavior](https://docs.github.com/en/rest/releases/assets?apiVersion=2022-11-28)
and [GitHub runner domain reference](https://docs.github.com/en/actions/reference/runners/self-hosted-runners).
These document provider behavior/domains; they do not promise that this profile
covers every historical or future GitHub CDN route.
