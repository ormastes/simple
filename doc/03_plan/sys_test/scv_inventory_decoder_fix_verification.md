# Inventory decoder and SHA provider-boundary verification

STATUS: FAIL — implementation present, production qualification incomplete.

Scope: canonical inventory row allocation reduction; nil optional SHA/text-byte
provider handling. Existing snapshot authority APIs, generation/hash validation
and final pointer verification are preserved. No measured speedup is claimed.

Source review confirms fixed-width row slicing plus legacy malformed-layout
fallback. Seven unit cases exercise roundtrip/facets/maximum size, Unicode,
invalid widths/decimals/delimiters, invalid hex/duplicate identities and error
precedence. These cases are authored, not passing execution evidence.

Candidate-only direct diagnostics used the hash-bound rc.71 Phase 4 artifact:

| Attempt | Actual result |
|---|---|
| Decoder smoke 1 | Reached execution after 92 HIR modules; nil SHA accelerator dereferenced before fallback; no PASS; exit unavailable due observation-wrapper failure |
| Changed-source smoke 2 | Exit 1, 23.54 s; nil text-byte provider input reached pure SHA fallback; no PASS |
| Changed-source smoke 3 | Exit 1, 22.42 s; unlocated `cannot cast unknown to an integer`; no PASS |
| Small byte/cast probe | Exit 0; observed correct ASCII byte length/index/casts and repeated-array first value; not a decoder/hash acceptance result |

The smoke includes independent empty/abc FIPS, Unicode and exact-wire SHA-256
oracles. The observed interpreter failure does not justify weakening an oracle
or claiming which conversion failed. Retain logs/source hashes under
`build/pkg-decoder-fix-diagnostic{,-2,-3}/`. No unchanged full smoke retry.

Blocked/unverified: seven decoder unit cases, SHA audit parity spec,
same-mechanism integration/system reproducer success, branch coverage,
`check src/compiler`, `check src/lib`, `check src/app/mcp`,
`check src/app/simple_lsp_mcp`, MCP stdio integration, qualified native producer
rebuild and startup measurement, package-manual execution/docgen/maintenance.
The original broad startup/package reproducer remains unpassed.

Working/staged env-runtime authority checks and whitespace checks pass. They
do not replace the obligations above. No release, merge readiness, deployment,
coverage or whole-goal completion is authorized by this report.
