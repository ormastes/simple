# Unit TLDR required nominal metadata admission

Status: implementation and executable regression source only. All new Simple
regressions, native compilation and SJ execution are UNRUN. This is not a claim
that the RC68 native producer has been repaired or newly qualified.

## Actual evidence and limits

SJ diagnostic `46282022349`, source `7e856bb123f7`, retained and hash-verified
the full worker stderr (70,046 bytes) and stdout (43,342 bytes). The stdout
reports two `import interface-hir miss reason=no-sidecar` observations for
`windows_process_owner.spl`, followed by absent class metadata for
`WindowsProcessLeaseV1` and absent struct layout for `WindowsProcessRequestV1`.
Both declarations exist and use supported trailing exports. No crash dump was
observed, and the per-executable WER registry restoration succeeded.

`no-sidecar` means the reader returned no admitted key: it also covers
unreadable, malformed or legacy key records. Neither the sidecar nor the TLDR
rows were retained, so physical absence, aggregate field transport failure,
the planner's picked-path exemption and a publication race remain unproven.
The source generator retains non-pub class/struct declarations; the surface
builder has no method-count filter. A visibility change or std/lib rename has
no evidence-backed justification.

## Owner contract

The planner extracts class/struct names from scalar `layout|` headers and
`decl|type ... sig=` headers of the already module/source/digest-verified TLDR
rows. It persists these facts only after `module_surface_from_tldr_v1` accepts
the summary surface, then deduplicates them once per provider path. These facts supplement
the existing surface aggregate and impl footprint; they do not weaken summary
identity checks or replace the full parser.

Target-neutral TLDR rows can describe declarations that are inactive in the
configured source. A rejected summary therefore contributes no nominal
requirements: its source fallback owns the configured HIR declarations. This
does not suppress validation for an accepted summary. If an accepted surface
requires class/struct metadata but its interface key is unavailable, its nominal
requirements remain attached while that provider falls back to source parsing.

A required owner without an admitted interface key is added to `parse_paths`
once. An already-picked path no longer exempts required metadata from this
decision. Unrelated inventory modules remain unparsed. Existing constant,
enum, trait and impl admission decisions retain their existing surface checks.

The requirement map is carried in the plan and copied into the compiler
driver's retained unit state. At the end of unit HIR loading, before MIR can
run, one in-memory path index matches required providers to actual HIR modules.
Each provider must match the physical source and contain every required class
or struct declaration with its declaration symbol. A guarded direct symbol-table
read verifies the row ID, exact Class/Struct kind, nominal name and canonical
`defining_module` owner, using the existing HIR owner normalizer. Mere numeric
ID presence cannot prove ownership. Interface-only HIR is valid;
requiring declarations does not require executable method bodies. A key/cache
loss after planning, a placeholder or a decoded provider missing a declaration
produces `E-UNIT-TLDR-PROVIDER-METADATA` naming the path and missing declaration.
It cannot continue as summary-only MIR. The existing HIR error/terminal path
then records the deterministic failure.

No filesystem traversal, database lookup, repeated per-constructor full scan,
unbounded wait, production policy exception or parse-all fallback is added.
The checks cost one pass over the unit's held HIR and one pass over each
required owner's declaration tables and deduplicated requirement list.

## Multiline sections and same-source cache identity

`module_tldr_sections_of_source_v1` shares the existing triple-string scanner
with summary production. Documentation and multiline-string contents cannot
create top-level layout/declaration sections or terminate a real section. A
real declaration remains present when documentation uses the same name. This
is lexical ownership of section input, not a visibility change or a reason to
remove documentation examples.

The summary magic is `tldr-summary-v1.4`. Earlier same-source summaries may have
valid source/body digests while containing phantom layouts; their older magic
is rejected and the existing ensure/publish owner regenerates that summary.
No global cache purge, forced object key, source exclusion or blanket
missing-nominal exemption is introduced. Other cache layers retain their own
producer/schema/input validation.

The changed-source failure boundaries are Linux P2's inactive
`WindowsRedirectedImage` requirement and Windows P2's documentation-only
`FileStream` requirement. Both reported ordinary worker exit1 before attributed
current-module ICE labels. Retained Windows provider-HIR header/byte evidence
does not establish a decoded HIR inventory, and omitted worker stderr middles
cannot establish an unrelated parser crash. The repaired bootstrap and the new
Simple regressions remain unqualified until matching execution receipts exist.

See the [rejected-summary repair](../08_tracking/bug/rejected_tldr_nominal_requirements_2026_11_30.md)
and [phantom-layout repair](../08_tracking/bug/tldr_docstring_phantom_layout_2026-11-30.md).

## Regression matrix

All cases below are executable Simple specs and currently UNRUN:

| Case | Required observation |
|---|---|
| Real generated non-pub class with zero methods plus struct and trailing exports | Both scalar requirements survive; parsed surface contains both |
| Aggregate counts empty, verified scalar declarations present | Metadata remains required |
| Missing interface key | Only the imported owner is added to full source parse |
| Owner already in picked paths | No duplicate parse, but requirement still needs actual HIR |
| Malformed key / directory in place of key | Targeted owner fallback, no summary-only grant |
| Actual parser-bound cache publication and interface-only load | Cache hit count increments; no owner reparse; both real HIR declarations admitted |
| Key deleted after planning | Interface load misses and the same pre-MIR gate fails closed |
| Actual lowered HIR with class or struct removed | Missing declaration is named; no MIR admission |
| Actual lowered HIR with class/struct references swapped | Both declarations remain, but wrong symbol kind/name is rejected |
| Referenced row ID, kind, name or owner mutated | Each nominal must fail admission rather than borrow an unrelated symbol |
| Rejected conditional/target-neutral summary | Source fallback carries no nominal requirements from the rejected surface |
| Accepted summary with missing interface HIR | Targeted source fallback preserves its required nominal guards |
| Real I/O trait documentation names FileStream/StringReader | Generated rows contain the real trait and no documentation-only layouts |
| Active class/struct shares a name with documentation | Actual declaration is retained, including multiline content inside a real section |
| Valid old-magic summary for unchanged source | Old summary is rejected and regenerated with v1.4; no unrelated cache deletion |
| Generic class/struct and canonical std owner alias | Existing nominal kind and owner normalization remain valid |

The tests use generated TLDR rows, real filesystem sidecars and a real
parser-bound HIR cache store/load. They do not substitute a fake compiler or
claim native SJ success. The lexical-section cases live in
`test/01_unit/compiler/driver/module_tldr_lexical_sections_spec.spl`; planner and
HIR-admission cases live in `unit_tldr_metadata_admission_spec.spl`. Actual
validation requires an admitted producer containing the source change and the
normal qualification gates. New changed-input attempts follow the current
campaign authorization and its limits. Preserve matching green evidence;
changing branches or worktrees does not reset per-cause limits or permit
unchanged retries.

Public helper docstrings include pure empty-requirement/scalar examples and
examples using actual generated TLDR rows or `lower_hir_checked`, rather than
invented HIR constructors. Doctest execution remains UNRUN until matching
admitted-runtime evidence is available.

The driver's existing canonical-source reuse publishes the same `HirModule`
under its logical aliases (`canonical_lowered_modules` in streaming HIR).
The path index consumes that existing contract; this patch does not invent a
new winner policy for inconsistent alias HIR. Admission of independently
constructed contradictory alias modules remains a separate contract question.
