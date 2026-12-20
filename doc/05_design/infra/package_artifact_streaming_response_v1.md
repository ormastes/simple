# Artifact-only streaming HTTP response increment

Date: 2026-12-01, Asia/Seoul. State: source authored; runtime qualification
incomplete. Worktree `D:/dev/simple-package-transport-20261130`, branch
`work/package-transport-20261130`, base `515ecb333b3`. This is one bounded
implementation increment of the registry/package distribution contract, not a
replacement registry, package format, storage root or release authority.

## Owner and behavior

- `std.nogc_sync_mut.http_client.bounded_response_v1` retains the existing
  3 MiB buffered metadata limit. Its header validator is factored into one
  shared strict implementation. The separate artifact header entrypoint binds
  the returned Content-Length to the exact caller-authenticated length and an
  explicit operator ceiling. Neither length comes from a permissive header.
- `artifact_response_v1.ArtifactHttpReadV1` retains only the header, bounded to
  16 KiB. `feed` emits just that call's body bytes, capped at 1 MiB per input
  chunk. It never retains the complete body. Failed framing poisons the reader;
  `finish` after actual EOF rejects truncation and returns byte counts only.
- `artifact_transport_v1.stream_http_artifact_exchange_v1` sends one bounded
  ASCII headers-only GET with partial-write handling, requests at most 8 KiB
  per read, and delivers each emitted body chunk to a synchronous sink. This
  provides backpressure rather than an unbounded response queue. Reads and
  receipts respect the explicit monotonic operation deadline.
- `stream_https_artifact_v1` validates an explicitly supplied TLS target,
  uses the existing separate-address/SNI TLS-stream owner, and attempts close
  on both success and failure. It has no whole-response WinHTTP fallback.
  Unsupported streaming providers fail closed.

Artifact framing has a 1 TiB maximum representable profile ceiling, but callers
must choose an explicit smaller budget where required. This is not a default
download size, an allocation, a supported package size claim, or a change to
the metadata cap. The package archive client still enforces its independent
format/decoder limits and is not rerouted through this new path by this change.

The strict HTTP profile still requires status 200, Content-Length, exact
`application/octet-stream`, Connection close and no transfer/content encoding,
Location or duplicate headers. One extra read byte detects trailing bytes.
Redirects, signed-query endpoint support, resumable downloads and connection
pools are not implemented here. GitHub asset redirect handling remains a gate.

## Authority and lifetime

Caller-selected target authority and authenticated expected length remain
external inputs. A framing receipt is not archive SHA-256 verification or
installation permission. The sink must write into a private, bounded retained
spool, update the pure incremental hash, preserve its state across calls, and
abort/retain cleanup authority on every error. Body chunks delivered before a
later trailer, timeout or hash failure are untrusted staged bytes.

The callback caller owns connection close; the HTTPS adapter owns its opened
TLS connection. All callers own sink cleanup. Final store publication requires
the exact signed digest/length, current policy, archive validation and the
existing atomic generation authority. Large gzip/USTAR decoding and Windows
streaming-provider/spool support remain separate work; no large-package
installation capability or public registry configuration is enabled.

## Behavioral fixtures and retained evidence

`test/01_unit/lib/http_client/artifact_response_v1_spec.spl` authors six cases:
fragmented delimiter/all-byte preservation; a 4 MiB-plus stream without retained
body; unchanged metadata cap/exact length; poisoned trailing-byte refusal;
truncated header/body distinction; header/chunk caps and legacy strict framing.
This larger matrix remains unrun.

`artifact_transport_v1_spec.spl` authors six cases for partial request writes,
binary callback delivery, later trailing data, sink-failure propagation,
EOF/provider-read contracts, invalid GET/deadline and HTTPS no-dial preflight.
The six cases are not reported passing:

1. rc.71 first attempt failed on compiler assurance imports omitted by the
   isolated sparse checkout; materializing `src/compiler` repaired that closure.
2. The next attempt completed HIR and failed on `header[20:]`, with an array
   slice-dispatch error at fixture line 71. The distinct recorded defect is
   [rc.71 colon-slice dispatch](../../08_tracking/bug/rc71_interpreter_array_colon_slice_unresolved_2026_12_01.md).
   Its marked fixture repair copies the same prefix/suffix bytes explicitly.
3. The third attempt completed HIR, then failed with `invalid operands for +`,
   without a source line or a reported test result. Its cause is not localized;
   it is not evidence that the transport or generic runtime is proven correct.

Executable: `D:/t/p4-msvc-rc/release/simple-stage4-1.0.0-rc.71-windows-x86_64-msvc.exe`,
SHA-256 `3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f`.
Environment: `SIMPLE_LIB=src/lib`. Direct-run target is the transport spec.
Retained logs: `D:/t/simple-artifact-transport-spec-20261130.log`,
`D:/t/simple-artifact-transport-spec-20261130-closure-fixed.log`, and
`D:/t/simple-artifact-transport-spec-20261201-fixture-fixed.log`.

Static primitive scanner: both new production modules report zero findings;
the modified shared response owner remains at eight, identical to its base.
No baseline changes, native builds, pushes, deployment or performance claims.
Next qualification needs a working admitted execution path for these fixtures,
controlled TLS transfer to the retained spool, hash/length failure recovery,
and measured memory independent of artifact size before installation cutover.
