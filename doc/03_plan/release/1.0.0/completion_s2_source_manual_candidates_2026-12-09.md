# S2 source-guard subset: library manual candidate ledger

**Review pin:** `1457d1fb6a96f44b5af63c9c6bb22f08aa1c4d36`. **Input:** existing [API surface guard](../../../08_tracking/api_surface/README.md), baseline SHA-256 `1f1d6e04b17d779cf61ab6cdf49e38edf2940f48ee6f3ffb88ad64eab863c76d`. **Output:** [candidate rows](completion_s2_source_manual_candidates_2026-12-09.sdn), SHA-256 `5d7af0877fa5e78ef9ad2f1a3d5801559e4174a3a7318aad2c9e522e815cf82e`.

The existing guard covers 639 unique module/name pairs across 41 export-bearing files. Of those, 376 rows are CLI/application exports in 31 files; 263 are library rows in ten files. The latter is the denominator for this preliminary S2 review, **not** the installed SDK export denominator. This guard is name-only and intentionally scoped; it does not enumerate all public declarations, overloads, re-export chains, profiles or runtime implementations.

| Source rows | Count | Direct physical-module lexical candidates | Parallel default-tier lexical candidates |
|---|---:|---:|---:|
| Database hub | 163 | 0 | 0 |
| Database bug | 30 | 0 | 6 |
| Database atomic, close gate, feature rows, WAL and segmented WAL | 27 | 0 | 0 |
| HTTP1, limits and path security | 43 | 0 | 0 |
| **Total** | **263** | **0** | **6** |

The six parallel-tier candidates (14 distinct symbol/document/line matches across seven unique document/line sites) are `Bug`, `BugDatabase`, `BugSeverity`, `BugStatus`, `create_bug_database` and `load_bug_database`, all physically guarded in the synchronous bug module. The default-tier counterpart exists and those spellings occur in it. The [library guide](../../../07_guide/lib/database/simple_db.md) and linked candidate lines are review starting points, not proof that the synchronous and default variants share signatures or behavior. **257 rows have no candidate under this explicit search rule; all 263 remain unverified for normative coverage.** A zero means this search found no eligible lexical match, not that an API lacks documentation anywhere in the repository.

## Reproduction method

Read the pinned baseline using Git blob contents; each `[module]` path plus `symbol = ` line yields one row. Reject duplicate rows; select only paths beginning `src/lib/`. Enumerate pinned Markdown blobs from `doc/06_spec/{01_unit,02_integration,03_system}/lib/`, `doc/07_guide/lib/` and `doc/07_guide/library/`: 2,313 documents. Do not scan generated external dependencies or infer a symbol from a filename.

For each physical module, the exact context tokens are its source path and the dotted relative module name (with and without `std.`), dropping a trailing `/__init__`. Match standalone module tokens including an immediately following `.{` or `.*`; do not match them merely because they prefix a different dotted module. In each document with exact context, count distinct 1-based line sites with an exact symbol token (identifier/dot boundaries). Separately, if the corresponding `nogc_async_mut` source file exists at the pin and literally contains the same symbol token, search the default-tier physical/dotted context and its `std.<module>` spelling. These are explicitly *parallel* candidates, never inferred resolved aliases. Store distinct sorted document/line pairs and at most the first three pointers per class, plus full counts. Sort module paths and then symbol names, emit canonical text rows, and use no host dates or paths in the SDN.

The source review used a one-off analysis script, not a release-owned runtime or installer dependency. Local rerun source: `/tmp/simple-s2-source-manual-candidates.py`. The stable source and document pins and the rule above permit independent replay.

## Next owner disposition

Review each candidate against actual resolved imports, the owning implementation and a normative reference section; disambiguate tier-specific semantics. For unresolved rows, locate reference material or author the missing section. Derive the complete installed manifest from SDK exports plus edition/profile-selected implementations, and verify both directions independently. Signatures, ownership, allocation, blocking/cancellation, failure behavior, compatibility, callable examples and exact conformance results remain S2/S4/S5 requirements. This artifact qualifies no API, generated manual, installed package or whole edition.
