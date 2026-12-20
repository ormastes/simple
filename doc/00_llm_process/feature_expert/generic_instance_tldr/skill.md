# Feature Expert: Generic instance traceability through TLDR

## What this is
Full monomorphization as an async, on-demand query: a generic instance is a
compile task keyed by `ConcreteTldrKey`, and every request is a TLDR fact.
Stages S3-F0..F10 of `doc/03_plan/language/type_system/no_any_inference_plan.md`.
Landed so far: the data contracts of the early-start set (S3-F0 substitution
model, S3-F1 provider, S3-F2 consumer). **No instance is requested, built or
linked yet**: the async engine steps that gate S3-F3 onward are not in `src`.

## Source of truth
- Design: `doc/05_design/compiler/cache/generic_instance_tldr_trace.md` (TLDR beside it)
- Plan: `doc/03_plan/language/type_system/no_any_inference_plan.md` (S3-F rows, critical path table)

## Code map
| File | Role |
|---|---|
| `src/compiler/00.common/cache_contract/generic_open_need_v1.spl` | Leaf. `GenericOpenNeedV1` row (slot schema v2: callee module + symbol, admission), canonical order, identity digest, `GenericOpenNeedsSlotV1` (`Absent` / `Filled`), type-key recogniser (`generic_open_need_key_check_v1`, `generic_closed_need_key_check_v1`), byte-framed nested frame codec |
| `src/compiler/00.common/cache_contract/generic_template_section_v3.spl` | S3-F1. `generic-template-section/v3` = sealed v2 section as one frame + one open-needs slot per entry; set-once `generic_template_fill_open_needs_v1`; `GenericTemplateSectionV3` carries the v3 seal |
| `src/compiler/00.common/cache_contract/generic_tldr_view_v1.spl` | Entry struct; `open_needs` is its trailing field (no logic added there) |
| `src/compiler/00.common/cache_contract/needed_instance_v1.spl` | S3-F2. `needed-instance|` section (wire v2): rows by `ConcreteTldrKey` with merged origins, replay data (template module + symbol, parameter kinds, three roots), `Complete` / `Incomplete`, sealed codec, linear decode check. Sees no view |
| `src/compiler/30.types/generic_subst/generic_concrete_view_v1.spl` | S3-F2. `acquire_concrete_tldr_v1` (Concrete / Partial / Unresolved), `produce_needed_instance_set_v1`, `generic_resolved_needs_v1`; the only importer of `generic_subst_model` (S3-F0, #12428, `c715b7d9aff`) on this path |

Specs: `test/01_unit/compiler/cache/{generic_open_need_v1,generic_template_section_v3,needed_instance_v1}_spec.spl`,
`test/01_unit/compiler/30.types/generic_subst/generic_concrete_view_v1_spec.spl`.

## Rules that are easy to break
- `open_needs` is in NO template fingerprint and not in the v1/v2 wire form.
  v3 bumps the section magic only; `language_schema` stays v2, so no
  TemplateId or `ConcreteTldrKey` moves.
- Two digests everywhere: the identity / invalidation digest excludes spans,
  causes, admissions and requesting modules; the
  section seal covers them. For a v3 section, `section.digest` is the v2 table
  digest (templates only) and `seal` also covers the open needs.
- Canonical order is the bytewise order of UTF-8 text and is part of every
  sealed section. Only the seed interpreter is verified; the native text `<`
  must agree before a native build reads or writes these sections.
- Decoders are strict inverses: the bytes must equal what the encoder writes.
  Whatever the encoder accepts the decoder must accept (span offsets are capped
  at twelve digits, sections at 16 MiB seal included, on both sides; key depth
  at 32, checked iteratively before `mt_from_key`).
- Admission (owner rule: `any` only in unsafe and script code): every need and
  every origin is `safe`, `unsafe` or `script`; a key that mentions `any` is
  refused from a safe origin at encode and at decode. A need written in safe
  template code becomes unsafe (one fixed admission, never the requester's) only
  when its resolved keys hold `any`; otherwise it stays safe, so one
  ConcreteTldrKey resolves to the same bytes whoever asked. The projector keys
  `any`, `Any` and `__any` (alone or nested) as `c3:Any`.
- A Concrete view is made only by acquisition and no pub function takes a
  view: the producer and resolved needs start from the request. Only a
  Concrete acquisition becomes a `needed-instance|` row; Partial and
  Unresolved mark the set `Incomplete`, which is never a cache hit.
- A needed-instance row must be replayable: its key is recomputed from its
  template id, args id and roots by the row check, and its args id from its
  stored parameter kinds and argument keys (wire v2, eleven-frame row); the
  three roots must be admissible digests (`needed_instance_root_check_v1`,
  shared with acquisition). Two `needed-instance|` entries in one companion
  are not a hit.
- `00.common` only RECOGNISES type keys (shape, closed, `any`). Do not build
  type terms or substitute there: that is `generic_subst_model` (S3-F0).

## Landmines
- `text.len()` counts characters; `byte_len` / `byte_at` / `substring` are the
  byte family. The frame codec is byte-framed throughout.
- `generic_tldr_view_v1.spl` is far below the 95 % decision/condition gate and
  its MC/DC spec is red on the seed (S3-F10 owns that). Keep new logic out of it.
- New pub API must not add bare primitives (`check-primitive-api-added.shs`):
  use enums, newtypes (`GenericSourceOffsetV1`) and `Result`.
- The `.tldr` emit (`_module_artifacts_emit_impl_v1`) runs its own transient
  scope. A process-lived owner that its parse or projection grows has to be
  promoted at pause; see the promoter list there. If you add one and forget the
  promote, the result is a dangling global, not a leak.
  `native_build_worker_rss_growth_tip_builder_2026-12-07.md` §0.

## Not wired yet
- No typed-HIR producer fills `open_needs` or writes `needed-instance|`
  (needs plan S2-C write-back); `module_artifacts_v1.spl` still writes the v1
  template section.
- Per-instance key record (S3-F5), request / slot table (S3-F3), reverse
  reference rows (S3-F6), coverage gate script (S3-F10).

Status 2026-11-29: S3-F0 (#12428) and S3-F1 (#12420) landed; S3-F2 in review (BLOCK, fixing); engine S1-1..S2-1 in review. See doc/03_plan/compiler/cache/pseudo_immutable_cache_impl_plan.md section 6.
- Open-need rows carry the callee module and symbol but no roots: the
  constraint root of a callee instance is only known when its bounds are
  resolved (S3-F3 / S3-F5).
