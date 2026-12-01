# Optional SHA-256 accelerator nil result crashes before fallback

Status: implementation present, verification pending. Observed on Windows in
the hash-bound Phase 4 rc.71 full-CLI candidate used by the package-manager
decoder diagnostic; no production admission or general test PASS is claimed.

The direct script `test/diagnostic/scv_inventory_decode_smoke.spl` reached
`sha256_text` through the actual inventory decoder. The runtime's optional
`rt_tls13_sha256` returned nil; `sha256_u8_fast_hex` dereferenced it with `.len()`
before reaching its existing non-32-byte fallback. The native-only variant had
the same unchecked boundary.

Repair: a nil result selects the already implemented pure-Simple SHA-256 path
for the normal API, and an empty cache miss for the native-only API. Short or
otherwise non-32-byte arrays retain existing behavior. Digest verification is
never replaced by a fabricated constant. The direct diagnostic checks a known
SHA-256 value independently computed with .NET over its exact wire fixture.

The second attempt established that the optional text-byte conversion provider
also returned nil. The SHA text API validates its result before dereference,
using exact UTF-8 byte indexing when absent/mismatched; the native-only text
API returns a miss. Third-attempt execution stopped at an unlocated interpreter
integer-cast error. An independent small byte/cast/repeated-array probe ran
successfully, so no specific failing conversion is claimed from that message.

Evidence and bounded attempts are retained under
`build/pkg-decoder-fix-diagnostic/`, `build/pkg-decoder-fix-diagnostic-2/`, and
`build/pkg-decoder-fix-diagnostic-3/`.
An actual successful candidate regression, general crypto tests and required
core/MCP checks remain separate verification obligations.
