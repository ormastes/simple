# Hosted raw-i64 decimal leaf: verified A10 generator improvement

**Date:** 2026-12-06. The existing hosted `rt_raw_i64_to_string` owner used
`snprintf("%lld")` on a fixed stack buffer. The A10 phase-isolation evidence
showed three emitted calls to that leaf per generator source body (static sites),
and a large generation-phase gap. The independent pure-Simple
`src/runtime/simple_core/core_string.spl` provider already extracts signed
base-ten digits on the negative side to avoid negating INT64_MIN. This change
uses the same mathematical algorithm in the existing hosted C leaf, writing
digits backwards into a bounded 20-byte stack buffer, then calling the same
`rt_string_new` owner with the exact byte count. It changes no public ABI,
representation, allocation lifetime, pure or seed provider, or compiler
emission. It does not alter the matched benchmark.

The largest signed i64 magnitude fits nineteen decimal digits, plus a negative
sign. Conversion of nonnegative i64 to its nonpositive counterpart is safe,
negative values including INT64_MIN are never negated, and division and
remainder by positive 10 are defined. Neither locale grouping nor width nor
precision is used by the old integral conversion. `rt_string_new` remains
responsible for copy/cache/allocation/failure; the local byte slice need not be
NUL terminated because the API is counted. No intermediate negative overflow or
new allocation is introduced.

## Symmetric retained-object A/B

The unchanged A10 generator is the exact captured normal application object
SHA-256 `5202db47f7dca2e98cd204aa9dd2e8d189bad545a63e9e7636ecd8828aadb80b`
from retained rejected Stage2 producer ef38c164... at source
`676eb35feeaf2c7c35576942681accd2d67ea7b5`, run 47627857821, not product admission.
Both A and B use the same 52 other captured final C objects. Both compile the
exact frozen `runtime_native.c` with the same canonical owner flags; the only
source delta is the leaf above. The first diagnostic compile lacked the
explicit standalone memory/dynload owner macros and failed on duplicate
definitions before any sample. The one material recovery used the exact
runtime_compiler.spl ownership/ABI flags, not suppression of duplicate symbols.
The recovered baseline runtime_native object is **byte-identical** to the
actual normal captured runtime_native object. All input identities were checked.

| Lane | Runtime object SHA-256 | Diagnostic ELF SHA-256 | ELF bytes |
|---|---|---|---:|
| base | `7f3171588364e6d3d734a13339cb0a70e11eb02c7c15dc6223d7d444b4ee706e` | `00afb834887fe38207189b88f9663005e27715a1c043e120feb8b415c21727e7` | 58568 |
| changed | `0e3762a2488a31d06f2799b6f34261740ace758509d4effe6fc826cb316f6037` | `7e22bae68ab15ca9fdaf90321ffd96802dc9259dd1519c911d609b2506789966` | 58568 |

Each leaf passes 50,125 exact byte/NUL/count/ownership controls against the
platform C decimal oracle: zero, both signs, signed extremes, nineteen
power-of-ten boundaries and fifty thousand deterministic full-width integer
inputs. All timed retained Simple generator calls independently validate the
entire returned byte sequence using Python-generated compact JSON; release and
verification are outside the clock. No parser or digest is measured in this
A/B. For each size, three independently launched processes per lane have one
warmup and five timed invocations; lane order alternates AB/BA/AB. CPU 49, 90
measured observations total. Diagnostic executable file size is unchanged.

| Records | Old median ms | New median ms | Pooled reduction | Process-pair median reductions |
|---:|---:|---:|---:|---|
| 1000 | 3.3474 | 3.1868 | 4.80% | 0.64%, 1.97%, 6.79% |
| 10000 | 36.3948 | 33.3359 | 8.40% | 10.05%, 6.59%, 5.90% |
| 100000 | 434.7302 | 396.1172 | 8.88% | 13.28%, 7.09%, 9.29% |

The larger two workloads improve in all six independent process pairs. Small
case dispersion is broad, with overlap; no universal speedup is claimed.
These intervals support a local generator improvement, not a fresh CLI
startup, whole-parser, full application, or current release performance claim.
Application memory and deployment/other target behavior are unmeasured.

## Exact integrated-source acceptance

The staged leaf was reapplied on the integrated A16 release base
`3ba1ce4afe5b457411f8391279c800cc0d585cb0`, preserving unrelated source changes.
The native selfcheck was compiled with the exact changed current
runtime_native.c and two genuine same-source legacy/core-intrinsics TUs using
Clang section GC and the required system libraries. It returned 0 and
`50125 decimal controls PASS
` with empty stderr. No old runtime object or
stub was used for this final-source correctness control.

| Identity | SHA-256 |
|---|---|
| source_archive_sha256 | `e625d78649a1759b745a696da20072c8a6dd633aef1cc97fbd0f1bc40e31f0fb` |
| runtime_native_sha256 | `0ccf2c33b9edd691fb198a8a44edcda65302fe10fbfb4420a14925df113d9907` |
| runtime_legacy_core_sha256 | `4df93956b3a6d4fa18d7c5148e738fd4eb020e685ef65d61c9727dfbfbd8f4f5` |
| runtime_core_intrinsics_sha256 | `1ba6fb0e275782d925024a8bf4df1ec4560b4f1824fe60e184b1c15160a49929` |
| selfcheck_sha256 | `5c307a930252e767be391e819c56c317ef4e4e87e77338f674cfe1ca6ca88dfa` |
| artifact_sha256 | `7634329b9a0330097888213ec15c6556b02a887cf63f1e14b46b683b9bbfdd73` |

The executable modern SSpec
`test/01_unit/runtime/runtime_raw_i64_decimal_spec.spl` covers the ordinary
typed interpolation path, sign, zero, decimal transitions and both i64 limits.
Its integrated self-hosted SSpec run remains pending the admitted compiler
rebuild; the native standalone C ABI control is actual executed evidence, not
a relabeled SSpec test result. The test source
`test/01_unit/runtime/runtime_native_raw_i64_decimal_selfcheck.c` retains the
50,125 native checks. No current integrated compiler/CLI release qualification
or cross-platform verification is implied.

Original host receipts:
`C:/dev/wt-perf/a10-matching-capsule-20261206/decimal-ab/`:
`run.py`, original/candidate leaf, `control.c`,
`base-link.log.attempt1`, `provenance.json`, exact runtime objects/ELFs,
`timing.tsv`, `medians.json`, `exact-current.py`,
`exact-current-receipt.json` and exact-current selfcheck logs/ELF.
