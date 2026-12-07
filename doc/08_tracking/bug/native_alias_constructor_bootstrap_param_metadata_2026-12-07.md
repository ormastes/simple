# Native builds fail with `named call lacks bootstrap parameter metadata` on constructor calls through a type alias

- **Date:** 2026-12-07
- **Status:** fixed (PR #15033, merge a44b9f73001; commits 0b4000cda93 + aa24fff96c2)
- **Blocks:** native builds of `src/app/llm_caret/main.spl` on release/1.0.0
  (bootstrap-profile MIR native lowering), and with them the Caret controller
  CLI acceptance lane on any pure-Simple binary.

## Symptom

`simple native-build src/app/llm_caret/main.spl` fails at MIR native lowering:

```
named call lacks bootstrap parameter metadata: SeatbeltCanaryPlanV1
```

at `src/lib/nogc_async_mut/container/providers/macos/seatbelt_capabilities_v1.spl:49`
(same pattern in the `nogc_sync_mut` copy).

## Root cause

The bootstrap-profile MIR native lowering lacks parameter metadata for
constructor calls made through a **type alias**. The seatbelt capability
module declares aliases

```
pub type SeatbeltCanaryPlanV1 = SandboxCanaryPlanV1
pub type SeatbeltQualificationV1 = SandboxCanaryStatusV1
```

and constructs values via the alias names (`SeatbeltCanaryPlanV1(id: ..., ...)`,
`SeatbeltCanaryResultV1(...)`, `SeatbeltQualificationV1(...)`). The canonical
struct constructors carry the metadata; the alias names do not, so native
lowering rejects the call. Interpreted/seed runs resolve aliases before
codegen and never hit the gap, so the sites were latent until the first
pure-compiler native build of the llm_caret closure (p4rel lane, 2026-12-06).

## Fix (PR #15033)

The four alias-constructor sites in `seatbelt_capabilities_v1.spl` (both
`nogc_async_mut` and `nogc_sync_mut` copies) construct via the imported
canonical names (`SandboxCanaryPlanV1`, `SandboxCanaryResultV1`,
`SandboxCanaryStatusV1`). The alias types remain in all *type* positions —
only construction goes through the canonical name. Behavior is unchanged:
aliases are transparent, so the constructed values are identical.

The same PR swept the remaining bare `min()`/`max()` sites missed by #14833
(`src/lib/nogc_sync_mut/src/table.spl` head/tail, `src/lib/common/diagnostics/
formatters/text_formatter.spl` line-number width), rewritten as
if-expressions — same builtin-lowering gap as
`native_hir_unresolved_builtin_min_2026-12-06.md`.

## Tests

- Red: llm_caret native build fails with `named call lacks bootstrap parameter
  metadata: SeatbeltCanaryPlanV1` (p4rel lane log, 2026-12-06).
- Green: `container_execution_v2_spec` 8/8 on the seed; text_formatter specs
  3/3 and 2/2 on the seed; llm_caret native build proceeds past the site
  (subsequent blockers were the unrelated B9/B10 link issues, fixed by
  #15010/#15026).

## Follow-up (not in this change)

Teach bootstrap-profile MIR native lowering to resolve constructors through
type aliases (alias expansion before metadata lookup), or lint against
alias-name construction so new code cannot reintroduce the gap.
