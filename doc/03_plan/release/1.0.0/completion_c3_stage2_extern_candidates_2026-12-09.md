# C3 — frozen/current literal extern candidate join

Continuation of the [actual Stage 2 ELF/archive census](completion_c3_stage2_linked_symbols_2026-12-09.md). Frozen source `d6e1edd777d2dba6f9c88d1170b7b8fcaa72ab3e`; current source pin `bac660a6254cdfd33b96c38ffd31ef5091d3134c`. The actual ELF is the admitted attempt-six Stage2 binary with SHA-256 `11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464`; this is not an installed SDK or full release qualification.

The [SDN join](completion_c3_stage2_extern_candidates_2026-12-09.sdn) retains every actual defined `rt_` name and every name with a matching lexical `extern fn rt_...` declaration in the two source pins, with individual source path and line. It adds a source-declaration dimension to the earlier actual archive candidate investigation. It does **not** identify resolved call sites, owning C definitions, link provenance or required platform/profile exports.

| Population | Frozen producer source | Current source |
|---|---:|---:|
| Distinct literal `rt_` declaration names | 2,824 | 2,824 |
| Declaration sites | 5,033 | 5,033 |
| Actual ELF names matching one or more literal declarations | 1,304 | 1,304 |
| Literal declaration names absent from that ELF | 1,520 | 1,520 |
| Actual ELF names with no matching literal declaration | 1,111 | 1,111 |
| Pinned runtime registry rows | 4,203 | 4,203 |

The union contains 3,935 distinct names. The source pins share all 5,030 distinct symbol/path pairs, but 17 location coordinates disappeared and 17 appeared; a matching location does not assert identical signatures or bodies. Both registry blobs have SHA-256 `d4bfdb98c7848a6ed556750d6b42d2ee324cfde8249de466367c2e30ffdc5211`, byte-for-byte equal at the two pins.

## Prioritize registry and provider follow-up

Of the 553 actual ELF names absent from the frozen registry, 468 are code-symbol names. 349 names have a literal source declaration (all 349 are code); the same 349 have a declaration at the current pin. None of the 553 became registered by this current pin. 83 unregistered code names have an archive-member name candidate from the prior real archive census; **69** of these also have a literal frozen declaration. Those 69 form a bounded owner-review candidate list, not a C replacement list or a verified set of executed FFI calls.

For the missing-registry population, the largest frozen declaration-site groups are `src/lib/nogc_sync_mut/io` (112), `src/lib/nogc_sync_mut/sffi` (109), `src/lib/nogc_sync_mut/gpu` (62), `src/compiler/20.hir/hir_lowering` (24), and `src/compiler/80.driver/driver_build` (11). These are site counts, not unique symbols, calls or implementation owners. Diagnostics, host/platform wrappers and provider-specific GPU declarations require different disposition and support matrices; no duplicate or unused code is inferred from names.

## Reproduction and limitations

- Read the `linked_rt` table from the retained ELF census (SHA-256 `3e8b65649d9f4efe8f72b036716c29a05fc87e62fefc1b340cc9d31494766eba`); use its actual symbol kind and archive-candidate count. Read each pinned `config/api/api_registry.sdn` `api_symbols` table, retaining distinct `rt` rows by exact name.
- At each source pin run `git grep -n -E '^[[:space:]]*(pub[[:space:]]+)?extern[[:space:]]+fn[[:space:]]+rt_[A-Za-z0-9_]+'` over `src/compiler src/app src/lib`, retaining tracked `.spl` paths; record the exact token and line, deduplicated by name/path/line. This line-shaped scan can include docstring examples and misses declarations split across lines, renamed foreign symbols, aliases and non-`rt_` declarations. No source C body is inferred. Sort by exact name and site.
- Join the two source populations, actual ELF names and registry by exact token. The SDN SHA-256 is `ba1b66457176d36789df71fd6e9bdcaa0743d1dfeb912d674c05975efd496e51`. Reproduction needs Git object access and the previous retained census, not a release runtime scripting dependency.

The admitted Stage2 executable's actual `--help` reports that core commands are unavailable because the generated CLI surface is stale. No installed resolved-HIR inventory was executed here. The next gate remains the existing [resolved call owner](../../../../src/compiler/90.tools/sffi_audit/hir_inventory.spl), linked to exact source-to-object and linker evidence, then matched ABI/semantic tests and controlled C-vs-Simple benchmarks. Preserve the original non-`rt_` archive evidence and do not automatically register or remove a symbol from this lexical join.
