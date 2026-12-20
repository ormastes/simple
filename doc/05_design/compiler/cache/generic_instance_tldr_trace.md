# Generic instance traceability through TLDR (full monomorphization, fully async)

Status: design, 2026-11-28. Docs only; no code in this lane. Base
`origin/release/1.0.0` @ `6b0b52f6f43`. TLDR: `generic_instance_tldr_trace_tldr.md`.

Inputs: owner decision D1 (full monomorphization,
`doc/05_design/language/type_system/no_any_inference_generics.md` §6, §13.1);
owner directives of 2026-11-28: instances are traceable through TLDR; generics
are **fully async on the pseudo-immutable cache + async build architecture**
(`pseudo_immutable_cache_async_build_design.md`, same directory); invalidation
and coverage are first-class.

This is an addendum to that design, not a fork of it (R01: one engine, one cache
protocol, one scheduler core). It adds **no** monomorphizer pass, cache
authority, scheduler or registry. An earlier draft of this lane had a
synchronous collector fixpoint; the owner directive supersedes it: there is no
synchronous collector step.

Markers: **[OBS]** read in the tree at the base commit; **[PROP]** proposed here.

## 1. Model in one paragraph

A generic instance is a **compile task** like a file: `InstanceTask(key)` runs
substitute -> MIR -> object inside the same scheduler and `CompileInvoker`
(fiber or process) as `CompileTask(file)`. Nothing collects instances up front.
A task that meets `Template<Args>` **requests** the instance through the
single-flight reader; the first request creates the set-once slots and starts the
task, later requests share it. An instance task requests the instances its own
body needs, and a cache hit replays its stored requests. The needed set of a build is whatever slots exist when the
scheduler is quiescent. Every request is recorded as a TLDR fact with its origin
span, so "who needs `Pair<i64,f64>`, why, from where" is a read, not a rebuild.

## 2. Census: where instances are needed today

### 2.1 Stages that would produce or consume a needed-instance set

| Stage | Site [OBS] | Today | Under this design |
|---|---|---|---|
| Frontend projector | `10.frontend/cache_artifact/generic_tldr_projector.spl:164` (`_project_generic_template_framed_v2`), inputs `GenericDeclInputV1` `:22-38` | projects struct/class/fn templates to `GenericTemplateEntryV1`; `body_digest` is an optional input | provider side (§3) |
| TLDR companion writer | `80.driver/cache/module_artifacts_v1.spl:258-269` (`generic-template\|` section, `generic\|` / `inline\|` body sections); decls from `module_public_summary_facts_v1.spl:157-207` | template section + body text sections written; **no per-module used-instance section** | provider + consumer sections (§3, §4) |
| HIR | `HirExprKind.Call(callee, args, type_args)` (`20.hir/generated/hir_codec.spl:3824-3848`) | explicit type args are kept on the call | request point for explicit instances |
| Types | `30.types/type_infer/generic_calls.spl` (HM fresh variables, substitution and bounds for direct calls; header read only), `generalization.spl` (not inspected) | type vectors are inferred; no instance key is persisted (0 uses of `concrete_tldr_key_v1` outside its module) | request point for inferred instances (needs plan S2-C write-back) |
| MIR lowering | `50.mir/_MirLowering/function_lowering.spl:1947-1957` | `TypeParam` -> `MirType.i64()` (one erased body) | lowers instance bodies; no `TypeParam` allowed in |
| Driver / incremental | `80.driver/driver_build/incremental.spl:1521-1537` | a private-body edit already selects family `generic-specialization` | unchanged selection; rows now exist (§7) |
| Reverse refs | `00.common/cache/reverse_reference_facts.spl:418-422`, `reverse_reference_key.spl:46`, `80.driver/cache/reverse_reference_projection_v2.spl:80`, `reverse_reference_receipt.spl:39,56`, `cache/reference/reverse_reference_coordinator_v1.spl:809-841` | family, key and exact planner exist; `reverse_reference_register_generic_specialization_v1` has **no caller in `src`** (specs only) | first real producer (§7) |
| Object keys | `80.driver/driver_build/hir_variant_object_key_v1.spl` (module + variant digest + target id + toolchain) | per module variant; no per-instance key | per-instance key of the same shape (§6) |

### 2.2 Places that assume erasure

| Site [OBS] | Assumption |
|---|---|
| `src/compiler/50.mir/_MirLowering/function_lowering.spl:1947-1957` | "ONE ERASED BODY per generic fn"; `T` is the tagged runtime word; also `:453`, `:948`, `:1264`, `:2511` and `local_needs_erased_decode` |
| `src/compiler_rust/compiler/src/hir/lower/type_resolver.rs:314-319`, `:320-322` | active generic params, and any single uppercase letter, resolve to `TypeId::ANY` |
| `src/compiler_rust/compiler/src/pipeline_parallel.rs:39,413-415` | `PipelineStage::Monomorphize` is a label; no pass |
| `src/compiler/00.common/cache_contract/generic_tldr_view_v1.spl:44-47`, `:90` | header and `body_digest` comment: "single erased body", caller consumes signature + bound only |
| same file `:283-289` | `generic_caller_consumed_facets_v1` = [bound, signature]; `generic_template_consumed_facets_v1` = the template's **own object action** |
| `doc/04_architecture/generic_rr_hir_variant_obj.md` §2 (lines 27-38), `doc/05_design/generic_rr_hir_variant_obj.md` §1 | "erased model, one body"; body edit affects the template object only |
| `.claude/rules/language.md`, the 2026-10-31 generics plan | "Generics are erased" (plan S3-H owns these) |

Erasure wording by layer (`grep -rli 'erased\|erasure'`, files / lines):
`50.mir` 30 / 677, `35.semantics` 11 / 105, `20.hir` 20 / 83, `10.frontend`
9 / 21, `80.driver` 15 / 20, `00.common` 4 / 14, `70.backend` 8 / 13,
`95.interp` 1 / 2, `30.types` 0.

### 2.3 Stale documents found

`doc/05_design/compiler/incremental_build/generic_instance_prelink_v1.md`
describes `GenericSpecializationListV1`, `module_tldr_update_generic_spec_from_mono_v1`,
`generic_instance_build_plan_v1`, `run_file_worker_instances_v1` and
`run_monomorphization*`. **None of these symbols exists in `src`** at the base
commit (`git grep`: 0 `.spl` files; two specs still name the list type). They
went with `40.mono` (`200a05f5bc8`). Its ideas that survive here: the instance
key is `ConcreteTldrKey`; needed minus present is built before link; an
incomplete set fails closed.

Named in docs but absent in `src` (0 `.spl` files): `acquire_concrete_tldr`,
`concrete_tldr_key_for_v1`, `TraceViewProjection`, and a `generic_subst_model`
module (only the Lean model `src/verification/type_inference_compile/src/GenericSubstModel.lean`
and the `mt_key_type` key encoding used by the projector exist).

### 2.4 Counts (grep heuristics)

Method: `git grep -E` over `src/compiler`, `src/lib`, `src/app` `*.spl`.

| Measure | Count | Regex / method |
|---|---|---|
| Generic `fn` declarations | 1,067 (compiler 245, lib 745, app 77); 1,379 over all `src/**` | `^\s*(pub \|export \|static \|async \|extern \|me \|unsafe )*fn NAME<` |
| Generic type declarations | 173 lines, 146 distinct names (compiler 14, lib 143, app 16) | `^\s*(pub \|export )*(struct\|class\|enum\|trait\|union) NAME<` |
| `impl<` headers | 15 | `^\s*impl<` |
| Cross-file uses of a declared generic type, concrete args, excluding `Result` | **1,698 sites, 206 distinct `Name<args>`, 40 templates** | `NAME<...>` for the 146 names, minus uses in a declaring file, minus arg lists holding a 1-2 char uppercase binder |
| same, `Result<...>` alone | 16,918 sites, 4,018 distinct | `Result` is declared as a generic enum in `src`, so it dominates |
| Builtin-shaped (`Option\|Result\|List\|Dict\|Array\|Set\|Map\|Vec`) | 26,525 sites, 5,325 distinct | same shape; top: `Result<text,text>` 3,428 |
| Explicit type-arg calls `name<Type>(` | 251 sites, 82 distinct | declaration lines and binder-only args removed |

The plan's 1,208 [est] for explicit generic functions sits between the two
`fn` counts; the difference is scope and regex, not a disagreement.

Limits. Matching is by name, not by resolution: same-named templates in two
modules merge, aliases and re-exports are missed. "Cross-file" is not
"cross-module". The dominant case is invisible to grep: a generic function
called with inferred arguments (1,067 declarations against 251 explicit-arg call
sites), constructor calls, and `T?` / `[T]` sugar. Nested arguments count once
per outer spelling. These numbers size the problem; the instance count is still
unknown until plan S3-C's collector runs.

## 3. Provider side: the template entry

Reuse `GenericTemplateEntryV1` and the `generic-template|` section [OBS]. Two
changes, both by trailing defaulted field (the seed fills positionally) [PROP]:

1. `body_digest` keeps its field and changes meaning: digest of the template
   body that instances are built from (comment edit, plan S3-H).
2. `open_needs: [GenericOpenNeedV1]`: the instances this template's body
   requires **as a function of its own binders**. A row is
   `(callee TemplateId, [arg key], origin span, cause)`, where each arg key is
   the existing structural key (`mt_key_type` encoding) and may mention binder
   variables (`v<symbol>#<index>`). `cause` is one of `field`, `call`,
   `construct`, `bound-dispatch`. Sorted by `(TemplateId, arg keys, span)`,
   unique. `open_needs` is **not** part of any template fingerprint (it is filled
   after the entry's digests exist); it enters each instance's key instead (§6).
   The field rides in section schema `generic-template-section/v2`'s successor (v3):
   older readers fail the decode and miss, as for every schema extension here.

Substituting an instance's arguments into `open_needs` yields its concrete
needs **without opening the body**. Bodies are opened only by the instance task
that emits code.

`open_needs` is not known at parse time for inferred uses. It is a
**write-once slot** on the entry (pseudo-immutable plan C4 / S3-1): absent after
parse, filled once by the defining module's typed-HIR stage, then immutable.
"Absent" is a data state; a reader that needs it awaits the slot.

The body itself keeps travelling in the companion's `generic|` section [OBS]
(source text today; the template's `.sphb` HIR blob once S3-4 lands). An
exported generic body is therefore part of what an importer depends on
(plan S3-F), through the `generic.body` facet only.

## 4. Consumer side: the needed-instance section

New TLDR companion section `needed-instance|` per module [PROP], encoded with
the same length-framed, sorted, sealed codec as `generic-template|`:

```text
NeededInstanceV1 {
  concrete_key       # ConcreteTldrKey (concrete_tldr_key_v1) -- identity
  template_id        # TemplateId
  args_id            # ArgsId = generic_args_id_v1(param_kinds, arg_keys)
  template_module    # module whose TLDR holds the template (replay)
  template_symbol    # its module-qualified symbol; the module must own it
  constraint_root    # \
  profile_digest     #  > the roots the key was built from (replay)
  active_guard_root  # /
  param_kinds        # positional parameter kinds (type | const)
  arg_keys           # positional structural keys, closed (no binder variable)
  origins            # sorted, unique [(module_id, span, cause, admission)]
}
NeededInstanceSetV1 { rows sorted by concrete_key, unique; completeness; digest }
```

**Wire v2 (S3-F2 review, 2026-11-29).** `<seal> "needed-instance-section/v2"
<state> <digest> <row>*`, an eleven-frame row (the ten v1 frames plus the
kind list) and a five-frame origin `(module, start, end, cause, admission)`.
The invalidation digest domain is `needed-instance-set/v2`. A v1 section misses
on its magic. A row is self-checking, at encode and at decode alike:

- `args_id == generic_args_id_v1(param_kinds, arg_keys)` (kinds and keys of
  equal length, each kind `type` or `const`), so an args id that names
  `Box<any>` over keys that say `i64` is refused even when its key matches;
- each of the three roots is an admissible digest (`<algo>:<hex>` of a
  registered algorithm, `needed_instance_root_check_v1`); acquisition applies
  the same check to a request, so a Concrete view always makes a valid row;
- the key is recomputed from template id, args id and the roots;
- every argument key is a closed type key no deeper than the instantiation
  depth limit, checked iteratively (a crafted deep key is refused after the
  limit's worth of headers, before any recursive reader sees it).

The 16 MiB bound covers seal frame plus body on encode and decode (and in the
`generic-template|` v3 section, on its seal as well). Decode checks the row and
origin order in one pass instead of rebuilding the set. A companion holding two
`needed-instance|` entries is not a hit.

Only a module's **direct** needs are stored in its section, so a row has no
parent. Needs that come from a template's `open_needs` are stored once, on the
instance that has them (`resolved_needs`, §5), and the `via` chain of the trace
(§8) is read from the reverse-reference rows whose requester is an instance.

Rules: a row is admitted only when its view is `GENERIC_CLOSURE_CONCRETE`.
`Partial` and `Unresolved` views are IDE-only and never enter the set. A module
whose direct needs cannot all be resolved writes `complete: false`, and any
build that needs codegen from it fails closed (no silent erased fallback in
safe code). Display spellings never enter identity; spans are presentation and
trace data, outside the row digest used for invalidation.

**`any` as a type argument.** `any` exists only in `unsafe` and script code. It
is keyed explicitly as the constant `Any`: the projector keys every spelling the
type system lowers to `any` (`any`, `Any`, the flat-parser `__any`) as `c3:Any`,
alone or nested (`[any]`, `any?`, `Dict<text, any>`), and refuses `any<...>`
with arguments. The key checks also recognise those spellings as constants or
constructors, so a damaged key spelled `c3:any` is not a way around them. So
`Box<any>` is one ordinary instance whose `T` slots hold the tagged word.

**Admission markers.** Every open-need row, every needed-instance origin and
every acquisition request carries where it was written: `safe`, `unsafe` or
`script`. A key that mentions `any` is refused from a `safe` origin at encode
and at decode; a needed-instance row with one safe origin refuses its `any`
keys. From safe code an `any` request is a diagnostic at its span, never a row.

**Inheritance rule (resolved needs).** A need written in unsafe or script
template code keeps its own admission. A need written in safe template code
becomes `unsafe` **only when its resolved keys mention `any`** (an `any` can
only have reached it through the instance's unsafe or script arguments);
otherwise it stays `safe`. The admission is one fixed value, never the
requester's: a `ConcreteTldrKey` carries no admission, so the resolved needs
of one key, and their bytes, are the same whoever requested the instance.

The section is written by the consumer module's typed-HIR stage (a second
write-once slot on the module's TLDR record), not by a text scan.

## 5. Closure by async demand

There is one mechanism, the reader's single-flight slot table [OBS:
`TldrTableV1.request_async`, `tldr_table_fill_async_v1`, `CacheSingleFlightV1`].
A key has **staged** set-once slots, not one future, and every consumer names
the stage it awaits:

| Stage slot | Holds | Awaits |
|---|---|---|
| `view` | concrete TLDR view: field and signature type keys, no layout | the template's TLDR entry (a file-level read) |
| `layout` | size, alignment, field offsets | `view` of this key; `layout` of every by-value field type |
| `mir0` | specialized body before cross-instance inlining; `resolved_needs` (admission per §4 "Admission markers") | `view` + `layout` of this key, `view` of each callee, the body section |
| `mir1` | body after inlining | own `mir0`; `mir0` of each inlined callee |
| `obj` | object for one target | own `mir1` |

| Consumer | Awaits |
|---|---|
| `CompileTask(file)` typing or lowering a use | callee `view` (and `layout` when it stores the type by value); `mir0` only when it inlines |
| `InstanceTask` | the rows of the table above |
| Link | `obj` of every key in the set, after quiescence |

```text
request_instance(concrete_key, origin):
  slots = single_flight(kind = "tldr.concrete", key = concrete_key)   # set once per stage
  record origin on the requester (section row, or resolved_needs)
  first requester only -> scheduler.submit(InstanceTask(concrete_key))
  return slots

InstanceTask(key):
  entry  = await read_tldr(template module) -> template entry (+ open_needs slot)
  view   = publish concrete view; must be Concrete
  needs  = substitute(entry.open_needs, view.arg_keys)        # generic_subst_model
  for need in needs: request_instance(need.key, origin = (template module, need.span, need.cause))
  layout = publish after awaiting by-value field layouts
  mir0   = substitute + lower the body; publish with resolved_needs = needs
           (no TypeParam / Infer may remain; no Any unless the key carries one)
  mir1   = inline; obj = emit; publish each by temp + rename
```

- **Requesters.** `CompileTask(file)` at its typed-HIR stage (one request per
  distinct direct need) and `InstanceTask` (its substituted open needs). No
  other path creates an instance.
- **Cache hits replay requests.** A slot table built only by tasks that ran
  would miss everything behind a hit, and the link set would be incomplete. So
  a hit still requests: a `CompileTask(file)` whose object is valid replays the
  rows of its stored `needed-instance|` section (a TLDR read, no HIR), and an
  instance whose stages are cache hits replays its stored `resolved_needs`. A
  module section with `complete: false`, or an instance record without
  `resolved_needs`, is not a hit. The set at quiescence is therefore the same
  set whether zero or all artifacts were cached.
- **No await cycle (argument).** Order the stages `view < layout < mir0 < mir1 <
  obj`. A `view` awaits only file-level TLDR reads, which await no instance.
  `mir0`, `mir1` and `obj` await only strictly lower stages, of any key.
  `layout` awaits `view`s and, the one same-stage edge, the `layout` of its
  by-value fields. So a cycle can only be a by-value layout cycle (`A<T>` holds
  `B<T>` by value and `B<T>` holds `A<T>` by value), which is an infinitely
  sized type. It is found **before** any layout await, by walking by-value
  fields over `view`s (acyclic by the first sentence), and reported as a
  diagnostic naming the cycle's keys in sorted order. Mutually recursive
  **functions** (`A<T>` calls `B<T>` calls `A<T>`) await each other's `view`
  only, and link by symbol.
- **Inlining.** A consumer that inlines embeds a body: it awaits the callee's
  `mir0` and records that read (§7). Reading `mir0`, never `mir1`, is what keeps
  instance-to-instance inlining acyclic. The decision to inline is a function of
  the callee's attributes in its template entry and of its `mir0` (always
  awaited once the attributes make it a candidate); it never depends on whether
  an artifact happens to be available, so two builds inline the same calls.
- **Termination.** Each key has one slot set, so a key is processed once. Keys
  grow only through `open_needs`. Both limits are properties of the **key**, so
  the same key passes or fails whoever asks: argument nesting depth at most
  `GENERIC_INSTANTIATION_DEPTH_LIMIT` (32; S3-F2 acquisition checks it on every
  argument and field key, iteratively before `mt_from_key`, and passes it to
  `mt_instantiate_key`; `generic_need_key_check_v1` mirrors it as
  `GENERIC_NEED_KEY_DEPTH_LIMIT` in `00.common`), and at most
  `GENERIC_INSTANTIATION_NODE_LIMIT` type-term nodes over all argument keys
  [PROP, 4,096]: `f<T>` needing `f<(T, T)>` doubles the nodes each step and
  would otherwise reach 2^32 nodes at depth 32. Polymorphic recursion hits one
  of the two.
- **Budget.** The session instance budget (count and bytes, existing cache
  limits) is a build-level verdict. When it is crossed no further instance task
  is admitted and the build fails. The report is computed from stored data that
  does not depend on scheduling: per-template counts of **direct** needs over
  the modules' sections, sorted by count then TemplateId.
- **Determinism.** The needed set is the least fixed point of a monotone
  function of (direct needs, `open_needs`); it does not depend on request order
  or on which requester arrived first. Three rules make the artifacts
  deterministic too: (1) the instance set of a session is **the slot table at
  quiescence, sorted by `ConcreteTldrKey`**; (2) origins are sorted, so the
  "first requester" never appears in any artifact; (3) quiescence is the
  scheduler's own rule: no runnable or parked task and zero outstanding
  `CompileTask` / `InstanceTask`. Link starts only after quiescence.
- **Failure.** A failed stage slot is terminal for all its waiters (the
  `tldr_async_owner_integration` "required terminal failure" rule). One failed
  instance fails the link; there is no partial link set.

The closure needs bodies of nothing: template entries, `open_needs` and
argument keys are enough. That is what "through TLDR" means here.

## 6. Ownership, dedup, keys, artifacts

**Owner (decided 2026-11-28: one object per instance).** An instance is owned
by **itself**: one `InstanceTask`, one object per target, named by its key. No
consumer module is "the" owner. A consumer object embeds an instance body only
by inlining (§5), and then it still links against nothing but symbols. The
single-flight slot is the cross-module dedup; two modules, or two processes
through the daemon reader, that request the same key share one task. Linking
takes the sorted instance objects as ordinary inputs, so no COMDAT trick is
needed for correctness. Where a symbol must be named, its name derives from
`ConcreteTldrKey`, never from a requester.

**Keys.** Three levels, following the four artifact levels of the semantic
cache plan §4.3:

| Artifact | Key | Target in key? |
|---|---|---|
| Concrete TLDR view | `ConcreteTldrKey` = (TemplateId, ArgsId, constraint root, profile digest, active-guard root) [OBS] | no: target-neutral |
| Instance HIR / `mir0` blob (`.sphb`) | `ConcreteTldrKey` + `generic.body` fingerprint + digest of the substituted `open_needs` keys + callee signature digests + **argument definition digests** + **impl coherence digest** | no after P-1; until then the A-1 target fold applies (hazard C1) |
| Instance `mir1` / object (`.spmb`, object) | the above + `mir0` digests of inlined callees + `hir_variant_target_id_v1` + toolchain / compiler identity (the `hir_variant_object_key_v1` shape) + lane scope | yes |

Argument keys are **names**: a nominal type is `Named:<module>.<Name>`
(`generic_tldr_projector.spl:6-8`), so `ArgsId` does not move when a struct used
as `T` gains a field. Two digests close that hole [PROP], both below the view
level so a view stays shareable:

- **argument definition digest:** for every nominal type named in the argument
  keys, transitively through by-value fields, the layout / interface digest of
  its declaration (from its module's TLDR summary);
- **impl coherence digest:** for every bound of the template and every method
  the body resolves on a parameter, the identity of the chosen impl plus the
  digest of the impl set it was chosen from for that (trait, argument type), so
  adding or removing an impl that changes or could change the choice moves the
  key. The view-level `constraint_root` carries the chosen impl identities.

Each key is one key record with at most three algorithm-tagged digests; xxh3 is
a lookup hint only; compact 16/32-bit ids are session handles, never identity.

**Artifacts.** Packed pseudo-immutable blobs read in place by mmap, published
once by temp + rename, counted by the daemon usage ledger against the
per-source limits (the "source" of an instance is its template's module).
`BuildSession` frees an instance's HIR and MIR after its object is emitted; no
GC. No lock is taken anywhere: slots are set-once, publication is
compare-and-rename, coordination is the scheduler's message passing
(`doc/04_architecture/language/concurrency/concurrency_architecture.md`).

## 7. Reverse references and invalidation

One family, `generic-specialization` [OBS], gains its first rows for instances.
The route already exists: a recorded read whose producer kind is `tldr.concrete`
or `generic.body` projects into this family (`reverse_reference_projection_v2.spl:80`),
and `semantic_query_read_manifest_v1.spl:207` admits both kinds. Tasks record reads
through that route; `reverse_reference_register_generic_specialization_v1` (no caller
in `src`) is the direct form of the same row:

| Row (definition -> consumer) | Written by | Meaning |
|---|---|---|
| template facet `generic.body` -> instance key | `InstanceTask` | the instance was built from this body |
| template facets `generic.signature`, `generic.bound` -> instance key | `InstanceTask` | |
| template facets `generic.signature`, `generic.bound` -> consumer module object action | `CompileTask` | unchanged from the erased design |
| argument type declaration (layout / interface) -> instance key | `InstanceTask` | the instance embeds that type's layout |
| impl set of (trait, argument type) -> instance key | `InstanceTask` | the instance's dispatch was resolved against it |
| instance `mir0` -> inlining consumer (module object action or instance key) | the inliner | the consumer embeds this body |
| instance key -> requester (module object action, or parent instance key) | requester | the trace edge; also "who links this symbol" |

Under erasure a body edit dirtied one template object. Now `generic.body` is
consumed by N instance actions. A consumer **module** still does not read the
body (`generic_caller_consumed_facets_v1` stays [bound, signature]) unless it
inlines; otherwise it reads the instance's symbol. So the exact dirty sets are:

| Change | Dirty | Not dirty (negative control) |
|---|---|---|
| nothing | nothing: zero instance compiles, zero links (hits only replay requests) | every instance object |
| nothing in source, but some module objects are cache hits and others rebuild | only the rebuilt modules; the link set still holds every instance, through replayed requests | instances needed only by the hit modules are neither rebuilt nor dropped |
| template body (same `open_needs`) | all instance objects of that template, for the targets built; relink | consumer module objects that only call the symbol; instances of other templates |
| template body, `open_needs` changed | the above + newly needed instances built; instances no longer needed leave the link set | their cached blobs stay valid until evicted |
| template body, where a consumer **inlined** the instance (default for `FfiCodec<T>`) | additionally every inlining consumer's object (module or instance), through the `mir0` row | consumers that only call the symbol |
| template signature or bound | instances of that template + every consumer module with that edge (a signature change moves TemplateId and so every `ConcreteTldrKey`; a bound change moves the bound facet and the constraint root, not TemplateId) | unrelated templates |
| a consumer changes an argument (`Box<i64>` -> `Box<f64>`) | that consumer's object; the new key built on a miss, shared on a hit | the old instance object stays valid for other consumers |
| needed set of a module changes, no template change | only instances whose key is new to the build; relink | every existing instance object |
| target, toolchain or lane changes | `mir1` / object level of every instance | concrete views and (after P-1) `mir0` blobs |
| a struct used as `T` gains a field (its name, and so `ArgsId`, unchanged) | every instance whose argument definition digest covers it, and their inliners | instances over other arguments; the concrete view key |
| an impl of a trait is added, removed or changed for an argument type | instances whose impl coherence digest covers that (trait, type) | instances bound to other traits or types |
| private non-generic body in the template's module | nothing generic | all instances (plan S3-F acceptance) |

Planning reuses `plan_generic_invalidation_v1` [OBS]; only the consumer
population changes. An RR shard that is incomplete or fails to decode gives the
existing fail-closed fallback (rebuild the affected module set), never a
narrower guess. `incremental.spl:1536` already selects this family on a
private-body edit; with rows present that selection becomes exact.

## 8. Traceability queries

Facts, all already in the section and the RR rows: template, arguments, origin
`(module, span, cause)`, `via` chain, instance object key per target.

| Query | Answer from |
|---|---|
| who needs `Pair<i64,f64>` | RR rows instance -> requester |
| why | `cause` + `via` chain up to a direct use in source |
| from where | origin spans |
| what does this template cost | instances per TemplateId, with object bytes from the ledger (feeds plan S3-C / S3-G reports) |
| what does an edit to this body rebuild | `plan_generic_invalidation_v1` dry run |

Surface: these are attributable facts for the single `TraceViewProjection` of
`doc/04_architecture/extreme_typing_traceability.md`, which serves CLI, LSP, MCP
and reports. **That projection is not implemented** (0 `.spl` files). Until it
is, the facts are readable only through the RR receipt and the section codec;
this design adds no CLI or second query authority of its own.

## 9. Guards

- No `TypeParam`, `Infer` or `Any` reaches MIR from safe code: checked on every
  instance body after substitution (plan S3-D verifier), failing the slot.
- `Partial` / `Unresolved` views are never codegen input; an `Unresolved`
  request is a diagnostic at its origin span.
- Per key: argument nesting depth 32 and the node limit (§5); per session: the instance budget; the T3 cap (plan S3-A) applies to
  implicit generics before a request is made.
- An unknown digest algorithm, a foreign slot reference, or a corrupt section is
  a miss or a terminal failure, never a hit.
- Polymorphic recursion is refused by plan S3-B; the depth limit is the backstop.

## 10. Remote execution

An `InstanceTask` is a content-keyed build action in the sense of
`doc/04_architecture/dist_build_scheduler.md`: its action key is the instance
object key of §6 and excludes node, attempt, priority and scratch path. The
async local runner or the distributed scheduler may run it remotely under the
existing attempt lease and monotonic publication fence; a delayed worker cannot
publish against an old fence.

Inputs a remote worker needs (`InputManifest`), all immutable and digest-named:
the template's TLDR entry with `open_needs`; the template body section (or its
`.sphb`); the closed argument keys; the TLDR entries the body reads (callee
signatures, argument type layouts, the impl sets behind its bounds); target context; toolchain manifest. **No
full source tree.** Discovery (requests) stays on the scheduler side: a remote
worker returns its substituted needs in the result candidate and the parent
submits them, so slots are created by one authority.

Acceptance: the same instance built locally and remotely yields byte-identical
objects.

## 11. Seed scope

Per D4 and open Q13 the Rust seed is syntactic only. It keeps
`type_resolver.rs:314-322` and one erased body, writes no `open_needs` and no
`needed-instance|` section, runs no `InstanceTask`, and does not read these
sections. Seed-built stage 1 is therefore erased; instances exist from the
first self-hosted build on. If Q13 is later answered "the seed monomorphizes"
(plan S3-E), it must produce the same `ConcreteTldrKey`s; nothing else here
changes.

## 12. What is landed and what this design needs

Verified by `git grep` over `src/**/*.spl` at the base commit, not from
document status.

| Needed piece | In `src`? | Step (ids `S1-n`, `S2-n`, `S3-n`, `A-n`, `B-n`, `P-n` are those of `pseudo_immutable_cache_async_build_design.md` §19) |
|---|---|---|
| Template entry, section codec v1 / v2, `ConcreteTldrKey`, facets | yes | - |
| `TldrTableV1.request_async`, `tldr_table_fill_async_v1`, `SourceReader.read_src_async` | yes | - |
| `CacheSingleFlightV1` | yes: daemon (`cache_daemon_main.spl`), AOP match cache, `directory_tldr_store_v2.spl`, `macro_expansion_cache_v1.spl`; not on the per-file compile path | S1-5 |
| `mir_cfg_select_arm`, `hir_variant_object_key_v1` | yes | P-1 |
| `plan_generic_invalidation_v1`, RR family and receipt | yes; register helper uncalled | - |
| `parse_async` / `lower_hir_async` / `lower_mir_async` / `emit_object_async` | **no** | S1-1, S1-2 |
| `read_tldr_async` | **no** | S1-3 |
| `trait CompileInvoker`, `FiberInvoker` | **no** | S2-1 |
| `KeyRecordV2` | **no** | S2-6 |
| Write-once slot type | **not found** as a type (a grep for set_once, write_once or SetOnce matches one file, `10.frontend/core/flat_pool_packed_v1.spl`); `TldrTableV1` entries are set-once | S3-1 |
| `.sphb` | **no** (`.spab` only) | S3-2..S3-4 |
| `.spmb` (instance MIR) | **no**; proposed in that design §8 but **no §19 step owns it** (S3-4 is HIR only): a gap to assign before S3-F5 | none |
| Daemon usage ledger | **no** | S3-5 |
| Concrete-view acquisition (`acquire_concrete_tldr_v1`), needed-instance section | yes, data only: no producer or reader on the compile path | S3-F2 |
| `TraceViewProjection` | **no** (doc only) | extreme-typing lane |
| `generic_subst_model` (the one substitution implementation) | **no**: it was `40.mono/model/generic_subst_model.spl` (706 lines, pure, no HIR dependency), deleted with the stage; its Lean model and the `mt_key_type` encoding remain | S3-F0 restores that file and its three specs from `200a05f5bc8^` (owner decision), not the stage |
| Instance naming, per-task output invariant | **no** | S3-F4 |

Conflicts to resolve before implementation:

1. `doc/03_plan/compiler/cache/tldr_async_owner_integration_2026-10-30.md`
   forbids editing "mono semantics" in that slice and its runtime evidence is
   UNRUN. Instance requests extend that table's key space. **Decided 2026-11-28:**
   the exclusion stays; S3-F3 and S3-F4 wait until the engine's async steps land.
2. `tldr_caller_async_prerequisites_2026-10-30.md` lists five blocking
   prerequisites for any real async caller (carrier token adapter, cumulative
   bounds, terminal shutdown, preserved result, worker retention). Instance
   tasks are such a caller, so they inherit all five.
3. Flag name drift: the design says `SIMPLE_HIR_TARGET_NEUTRAL`; the code uses
   `SIMPLE_HIR_CFG_SELECT` (6 `.spl` files).
4. The pseudo-immutable plan marks packed HIR/MIR blobs as work to do; until
   S3-4, instance artifacts can only be objects plus the concrete view.

Obligations S3-F2 leaves on S3-F3 (replay of a cached `needed-instance|` row):

1. Replay re-acquires the instance from the loaded template: `template_id`
   and `param_kinds` are recomputed from the template entry it loads, and a
   row whose stored values differ is a miss, never trusted as written.
2. Replay refuses a stale root: a row whose constraint root, profile digest
   or active guard root is not the current one for its template is a miss,
   even though each root is an admissible digest on its own.
3. A type alias to `any` (`type Dyn = any`) is not seen by the text-level
   `any` check of the projector; the S2-C typed-HIR producer must check
   resolved types. Filed:
   `doc/08_tracking/bug/generic_need_any_alias_bypasses_text_check_2026-11-30.md`.

## 13. Sub-stages

Listed with dependencies and acceptance in
`doc/03_plan/language/type_system/no_any_inference_plan.md` (S3-F0..F10, with the early-start set and the engine steps that gate each stage) and
slotted into the waves of
`doc/03_plan/compiler/cache/pseudo_immutable_cache_impl_plan.md` §5.

## 14. Coverage gates

Targets (owner, 2026-11-28): **>= 95 %** per touched unit module from its unit
specs; **>= 70 %** over the module set (generic instance, async, TLDR trace,
invalidation) from unit + integration + system specs.

Measured on this host, 2026-11-28, seed
`C:/dev/keep/seeds/simple-local-20261128f.exe` (40,430,592 bytes),
`SIMPLE_COVERAGE=1 SIMPLE_COVERAGE_OUTPUT=<file> SIMPLE_EXECUTION_MODE=interpreter
<seed> run test/01_unit/compiler/cache/coverage/generic_tldr_view_v1_mcdc_spec.spl`:
the run works and writes an SDN report. Findings:

- **Line percentage per module cannot be computed from the report.** The
  `lines |file, line, hit_count|` table lists hit lines only (375 rows, 0 with
  hit count 0; summary `total_lines` = `covered_lines` = 375). There is no line
  denominator. The `functions` table has the same shape.
- **Decision and condition tables do have a per-file denominator** (every site
  is registered at load): for `generic_tldr_view_v1.spl` this run shows 130
  decisions (24 covered) and 87 conditions (19 covered), with 131 hit lines.
- The spec itself is **red under this seed: 26 of 59 examples fail** (for
  example "expected unsupported entry schema to equal bad bound"), so the covered
  counts above are not that spec's real reach. Cause not diagnosed here (spec,
  seed or source); F10 starts by finding out.
- `bin/simple test --coverage` cannot be used under the seed (needs the
  self-hosted child APK receipt, `doc/07_guide/infra/testing/coverage.md`).

Gate (owner decision 2026-11-28: decision and condition coverage now, line %
later): one script modelled on
`scripts/check/check-hash-algos-coverage.shs` that runs the listed specs with
`SIMPLE_COVERAGE=1`, and per target file computes **decision and condition coverage** from the
SDN (`covered / total`, both-outcomes rule), failing below 95 % for a unit
module and below 70 % for the set total; a spec failure or an empty denominator
is an ERROR, not a pass. This is a **different** measure from line coverage, not a
stricter one: a branch-free function that is never called has no decision and
passes. The gate therefore also requires every exported function of a touched
module to appear in the report's `functions` table. Line % becomes possible when the interpreter
registers line sites with zero counts at module load, as it already does
for decisions (`interpreter/coverage_sites.rs`); that is deferred.
The script and the module list are shared with the sibling
aspect lane; neither lane forks them.
