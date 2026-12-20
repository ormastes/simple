# Documentation-only nominal layouts in module TLDR summaries

Status: FIXED — verified via SSpec and Stage-3 native-build (module_tldr_lexical_sections_spec.spl 7/7 PASS, module_tldr_scan_state_v1_spec.spl 7/7 PASS, module_tldr_sections_v1_spec.spl 7/7 PASS, Stage-3 native-build probe_tldr secs=1).

Claim: `module_tldr_docstring_phantom_layout_2026_11_30`, owned by
`root-coff-writer/tldr-layout-20261130`. P1; source candidate, execution UNRUN.

Windows P2 run `46314451239`, job `141508023076`, source
`e51101709aa35c581717f81f271b915494f99c78`, failed first with
`E-UNIT-TLDR-PROVIDER-METADATA`: required `class FileStream` unavailable from
`src/lib/common/io/traits.spl`. Its retained `std/io/traits.tldrs` has verified
source SHA256 `ac48e9492f9f6138b91620dbf3d7a11f30ed6bdcead846fd7fff6f802bcc755b`,
four real trait declarations, phantom FileStream and StringReader layout
sections, and no fallback section. Both classes occur only in the opening
triple-quoted module documentation. The documentation and provider gate stay
unchanged.

`module_tldr_sections_of_source_v1` previously collected top-level-looking
lines without multiline-string state. `tldr_summary_entries_v1` pre-seeded
those section rows before its separate, already string-aware scalar loop.
The accepted-summary requirements fix `c47ab417d6c86206272a23f5ae8b82ebefddb08e`
does not remove phantom layouts from an otherwise accepted summary.

The candidate shares the existing scalar loop's triple-string scanner with
the canonical section collector, visits body lines to preserve lexical state,
and respects that state at block boundaries and impl member headers. The
scalar fallback policy is retained. Summary magic changes from 1.3 to 1.4 so
same-source verified old layouts are regenerated through the existing cache
publisher. No cache deletion or unrelated format bump is needed. Companion
header 7 remains: the production companion producer uses AST-anchored sections;
the raw-source companion helper has no compiler call sites.

Seven new executable SSpecs exercise generated rows from the actual I/O source,
same-name active declarations, unindented literal contents and block successors,
comment/ordinary-string delimiters, impl doc members, unclosed documentation,
and real publication/regeneration of a prior-version same-source cache. All
seven are UNRUN pending a qualified Simple runtime; source inspection is not
native proof.

Evidence correction: the initial claim seed said the direct traits provider HIR
was not retained. That was incorrect. Retained
`d06426ce8cb71c788e1168cc4ef8b3676b6f472f6678d4628131ecdefd241b9b.parser-v4.hir`
(33,656 bytes; SHA256
`51500004f5a74b3bc7088103fe938acdd853b6fdd185f9751cec72a2365bd2b9`)
has the exact traits provider module/header path and no FileStream/StringReader
byte strings. These are header/byte observations, not a native decoded HIR
inventory. No matching path-key sidecar was retained; this does not prove that
publication never happened. The worker stderr middles were omitted, so neither
a full hit/miss sequence nor an unrelated parser crash is inferred. An
append-only correction was published through the canonical owned global
lease/write with heartbeat `2026-11-29T23:09:38Z` (terminal exit 0). Description
line 2 corrects line 1 while preserving the initial description and claim
history. Publication matched the prepared correction, and canonical cleanup
removed the owned token and global lease. Receipts are retained under
`C:/dev/phase4-checker-evidence/tldr-phantom-layout-amendment-20261130/`.

Raw evidence remains outside sparse worktrees under
`C:/dev/lanes/phase4-bootstrap-8012-evidence-20261130/run46314451239/`;
claim receipts remain under
`C:/dev/phase4-checker-evidence/tldr-phantom-layout-claim-20261130/`.
