# 199 lib specs fail on 133 `std.*` modules that exist nowhere in the tree
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Status:** OPEN (reopened 2026-12-23, vpclean-l1). Modules that five specs import are still absent. See `doc/08_tracking/evidence/vpclean_l1_2026-12-23.md`.

**Previous status:** OPEN
**Found:** 2026-08-04
**Correction 2026-12-23:** "code that was never written" is not true for most of them. The census of 2026-11-30 below
found that `fcbec1c3b62` and `e9da588ee61` set the modules aside (its date 2026-08-30 is wrong, the commits are from
2026-08-27). The commits, the refs that keep them and the full list for all of `test/` are in
`specs_import_modules_missing_from_tree_2026-12-23.md`.
**Severity:** medium — these are not broken tests, they are tests for code that
was never written; they cost a red suite and hide the specs that fail for a
real reason

## Symptom

A spec whose only problem is a missing import fails as a single opaque failure,
because the file never loads:

```sh
$ SIMPLE_TIMEOUT_SECONDS=0 bin/simple test --no-cache test/01_unit/lib/math/bignum/bignat_spec.spl
  FAIL  test/01_unit/lib/math/bignum/bignat_spec.spl (0 passed, 1 failed)
        Error: error: semantic: Cannot resolve module: std.math.bignum.limb
Results: 1 total, 0 passed, 1 failed
```

Expected: 36 examples run. Actual: `1 failed`. The failure count understates
the loss by a factor of 36, and the message names the module rather than the
feature, so the cluster does not read as a cluster.

## Root cause

133 distinct `std.*` module paths imported by specs under `test/01_unit/lib/`
and `test/unit/lib/` resolve to no file or directory anywhere under `src/`.

Method (both passes are in the session scratchpad and rerunnable):

1. Collect every `^use std.<path>` from all 5,168 specs in scope — 1,758
   distinct module paths.
2. For each, strip a trailing Capitalized segment (that is a symbol import, not
   a module) and search all of `src/` for a matching `.spl` file **or**
   directory. 133 match nothing.
3. Grep the scope for specs importing any of the 133: **199 spec files**.

Confirmation the method is not over-reporting: the pass flagged
`math.bignum.limb`, `math.bignum.bignat`, `math.bignum.fixed`, and
`common.math.field.fe25519`, and all four were in fact absent. Implementing
them this session took `test/01_unit/lib/math/` from

```
Results: 9 total, 3 passed, 6 failed      # before
Results: 94 total, 92 passed, 2 failed    # after
```

— 85 examples that had never run. Both remaining failures are
`common.math.field.fe_p256`, also on this list. Note the "total" column: it
counts 9 before and 94 after, because a spec that fails to load contributes 1,
not its example count.

Distribution by feature area (module count, not spec count):

| area | missing modules |
|---|---|
| game2d | 20 |
| blink (browser) | 19 |
| hardware (rv64gc_rtl / soc_rtl) | 11 |
| database (sql, vector) | 11 |
| editor | 10 |
| fs / fs_driver (nvfs) | 11 |
| cc (compositor) | 7 |
| game3d | 5 |
| compression (brotli/gzip/lz4/zlib) | 5 |
| common (incl. `math.field.fe_p256`) | 5 |
| others (io, dap, debug, tls, ml, skia, signature, …) | 29 |

The shape is not scattered rot: it is whole feature areas specced ahead of
implementation. `game2d`, `blink`, `nvfs`, and the RV64 RTL model each account
for a double-digit block, and within a block the specs are internally
consistent — they were written against a design, not against code.

## Why not fixed now

Each block is a feature to implement, not a defect to repair, and they are
independent of each other — so this wants to be triaged into per-area lanes
(with the owning team deciding whether the spec or the plan is still current)
rather than fixed as one change. Several blocks are also in areas under active
development by other sessions right now (blink html_tree_builder, the GPU/
DrawIR renderer, editor), where landing a competing implementation would
conflict.

Two things would make the cluster visible without implementing anything, and
are worth doing first:

- **Report the loss honestly.** A load failure counts as `1 failed` no matter
  how many examples the file holds. The runner knows the example count from the
  manifest; reporting "0 of 36 ran" instead of "1 failed" would stop 199 files
  from looking like 199 small problems.
- **Fail the import at the right altitude.** `Cannot resolve module:
  std.math.bignum.limb` names a leaf. Naming the spec's whole unresolved import
  set at once would have made the 133/199 shape obvious from a single run.

## The same gap one level down: 347 symbols, in modules that DO exist

The module-level count is the floor, not the total. Repeating the scan at
symbol granularity — every `use std.<module>.{a, b, c}` in scope, flattened
across multi-line import blocks — gives 7,897 module/symbol pairs. Cross-
checking each name against every top-level declaration anywhere in `src/`
(155,828 distinct `fn`/`struct`/`enum`/`class`/`trait`/`val`/… names):

**347 distinct symbols are declared nowhere in `src/`**, spread over **432
module/symbol pairs in 191 modules that exist and load fine.** By grep, 279
spec files in `test/01_unit/lib/` name at least one of them (an upper bound —
a symbol name can appear coincidentally).

Worked examples, both verified by hand:

- `common.compress.utilities` — 21 absent symbols. The module is real
  (`src/lib/common/compress/utilities.spl`, 166 lines) but holds only option
  constructors and a CRC helper. The specs import a whole SIMD copy layer from
  it — `append_bytes_range`, `append_literal_copy`,
  `append_self_overlap_copy_{scalar,avx2,neon,for_tier}` — and
  `grep -rn 'fn append_self_overlap_copy_scalar' src/` returns nothing.
- `common.yaml` — `yaml_spec.spl` imports `yaml_get_scalar_content`,
  `is_yaml_null`, `is_yaml_boolean`, `is_yaml_sequence`, `is_yaml_mapping`,
  `yaml_get_sequence_items`, `yaml_get_mapping_pairs` from it. None exist, and
  neither does that module path (the real one is `std.common.encoding.yaml`).
  The seven names imply a *node*-based YAML model; the module that does exist
  is text-based (`yaml_parse -> (text, any)`, `yaml_parse_mapping -> list`).
  This is not a missing accessor set, it is a second YAML representation that
  was specced and never built — hence filed, not implemented.

This granularity matters for triage: a missing *module* reads as "that feature
does not exist yet", whereas a missing *symbol in a live module* looks like a
small gap and is repeatedly mistaken for one. Some genuinely are small — the
`chacha20_poly1305_seal`/`_open` pair fixed this session was exactly this
shape and took a thin wrapper over the existing verified core. Most are not.

## Re-verification 2026-08-09

Status confirmed **ARCHITECTURAL-OPEN** (this is a feature-completeness gap,
not a defect with a code fix).

- The doc's own headline "Symptom" repro module,
  `src/lib/common/math/bignum/{limb,bignat,fixed}.spl`, already exists on
  disk — it was implemented in the same original 2026-08-04 session per the
  doc's own "Root cause" section, and this pass confirms the files are
  present (this worktree has no deployed `bin/simple` to re-run the spec
  suite directly, per known worktree-isolation limits, so re-execution was
  not attempted; file presence is the honest check available here).
- The remaining claim — 133 distinct `std.*` module paths across whole
  feature areas (game2d, blink, hardware RTL, database, editor, nvfs, etc.)
  that were specced ahead of implementation — is not something this pass can
  responsibly reduce: each block is an independent feature (some actively
  owned by other concurrent sessions per the doc's own "Why not fixed now"),
  and building any of them out is out of scope for a bug-doc verification
  pass. No new code written against this doc this pass; it correctly remains
  OPEN and triaged as "implement per-feature-area", not "fix".

## Related

- `doc/08_tracking/bug/fe_p256_field_module_missing_2026-08-04.md` — the one
  entry on this list with a written-up API and a performance constraint.
- `doc/08_tracking/bug/app_modules_referenced_by_specs_exist_nowhere_2026-08-04.md`
  and `doc/08_tracking/bug/c_parser_library_specced_but_never_implemented_2026-08-04.md`
  — the same failure mode under `test/01_unit/app/`, found independently the
  same day. The pattern is tree-wide, not a `lib/` quirk.

## Re-check 2026-09-13 (BUGFIX-10 fanout) — named example spec now green

Re-ran the doc's own named symptom example, the shard's assigned primary
file for this row:

```
$ bin/simple test test/01_unit/lib/math/bignum/bignat_spec.spl
SPEC FILE VERDICT: ... declared>=36 executed=36 passed=36 failed=0 skipped=0 dropped=0
Results: 36 total, 36 passed, 0 failed
```

36/36 PASS — `std.math.bignum.limb` and friends now exist and resolve; this
is no longer `Cannot resolve module` / `1 failed` understating a 36-example
loss. At least this module family (`math.bignum.*`) has been implemented
since 2026-08-04. The broader claim of "133 distinct missing modules across
199 spec files" was NOT re-swept in full this pass (that census is itself a
multi-hour undertaking per the record's own method section) — do not read
this entry as closing the whole finding, only as confirming the specific
named symptom example is resolved. Left OPEN for the remaining, unswept
portion of the census; re-running the full census to get a current count is
recommended follow-up, not attempted here.
## Triage 2026-09-13

199 lib specs fail on 133 std.* modules that were never implemented --
a feature-completeness gap (tests for code that doesn't exist yet),
not a bug fixable by editing tests or a small module. Implementing
133 missing modules is far beyond this lane's per-item budget. Leaving
OPEN.

## Update 2026-11-29

Re-verified **OPEN** on `origin/release/1.0.0` (Linux aarch64):
- Named exemplar `SIMPLE_LIB=src bin/simple test test/01_unit/lib/math/bignum/bignat_spec.spl --mode=interpreter` passes (`36 total, 36 passed, 0 failed`, `outcome=OK`).
- Re-ran static `use std.<path>` census across 4,898 specs under `test/01_unit/lib/` and `test/unit/lib/` against `src/lib/{,common,nogc_sync_mut,nogc_async_mut,gc_async_mut,pure}/`: **80** missing `std.*` module paths remain across **69** lib specs (reduced from 133 modules / 199 specs on 2026-08-04, including `std.database.postgres_mimic.*`, `std.actor_snapshot`, `std.atom`, `std.baremetal.*`, `std.combinators.*`, `std.common.math.field.fe25519`).
- Remains `open` (feature-completeness gap across unwritten `std.*` modules; prior `p2_23` `fixing` claim was source-assessment-only with `runtime_not_run`).




## Update 2026-11-30 — lane p3-x2 (Windows): census redone, imports fixed, never-landed specs tagged

Binary: `C:/dev/keep/seeds/simple-local-20261127l.exe test <spec> --mode=interpreter`,
`SIMPLE_LIB=<worktree>/src`, on `work/p3-x2-20261129` (from `origin/release/1.0.0` @ `60ad9721034`).

**Census method.** Every `use std.<path>` in `test/01_unit/lib/**` and `test/00_unit/**`
(17,147 imports, `.spipe_*` scratch excluded), checked against `git ls-files src/lib` with
all family roots (`common`, `nogc_*`, `gc_*`, `pure`) and with numbered-layer prefixes
stripped (`editor/00.common/x.spl` resolves as `std.editor.common.x`). A path that ends in
`.{` or `.*` must be a module. A bare `use std.a.b.c` may name symbol `c` of module `a.b`.
Stripping the numbered prefixes removed the 14 `editor.common.*` / `editor.backend.*`
false positives. **Result: 59 module paths across 45 specs** (Linux count today: 80/69,
which did not strip numbered prefixes). Runner checks then removed `std.file` and
`std.core.dsl`: both resolve, `file_io_spec` passes 4/4, and `dsl_spec` loads (3/8; its
red examples are not import failures).

**Where the modules went.** `git log --all --diff-filter=D` shows most of them were never
missing by design. They were **set aside** from `src/lib` by `fcbec1c3b62` and
`e9da588ee61` (2026-08-30, "restore src/compiler and src/lib to origin for phase 1
bootstrap" and the share-history parse repair). Those commits say the work "remains in the
merge commits and the wtsync/* branches, and can be re-merged once a modern compiler is
deployed". The specs stayed in `test/`, so they were orphaned.

Dispositions:

| bucket | specs | action |
|---|---|---|
| moved/renamed | 10 `gc_async_mut/svllm/**` (`svllm` -> `slang`), `viz/canonical_typed_surface_composition_spec` (`AggregatorEntry` now lives in `std.viz.feature.aggregator`), `postgres_mimic_scalar_worker_config_contract_spec` (`std.testing.sspec` -> `std.spec`) | imports fixed |
| set aside 2026-08-30, re-merge pending | 25 specs (postgres_mimic x6, pure_sql debug_query_v1, fat32_cache, file_block_device, browser_http_transport, ssr_* x3, cuda_web_layout, placement_backends, hosted_volatile u8/u16, hal_device_callback_capsule, rt_hal x4, component_resolver_kernel, bootstrap_stage_split, viz canonical typed surface) | `# @tag:in-development` plus a `# Tracks:` line naming the missing module(s) and the set-aside commits |
| never in any branch history | t32_version_detect, gc_async_mut driver facade, gc_async_mut fs_driver facade, game_engine effects, ml tracking run_spec | `# @tag:in-development` (+ `# Tracks:`) |
| deleted, owner decision | `gc_async_mut/gpu/session/adapter_honesty_spec` (4 `backend_*_adapter` modules deleted by `88aac2ffe28`, 2026-10-01 release transplant); `engine/signal_spec` (`common.engine.signal.event_bus`) and `math/field/fe25519_spec` (`common.math.field.fe25519`), whose newest non-merge deletion is `2cca0bc59c4` (2026-05-13). `--diff-filter=D` skips merge commits, so a later merge-side loss of the 2026-08-04 implementation is not ruled out | **left red, not tagged.** A deleted module is not in-development. Restore it or delete the spec (owner) |

Update 2026-12-22: `std.fs_driver.file_block_device` is back and `file_block_device_spec` is no
longer tagged (14/14 on the seed interpreter). `file_block_device_owner_contract_spec` stays red:
it pins an authority table and a no-follow open mode that the new module does not use.

Notes:
- `web_ui` `EventBus` (`create()`/listeners) and `common/crypto/ed25519_field.spl`
  (`fe_invert` but no `fe_inv`, `fe_pow`, `fe_eq`, `fe_is_zero` or `fe_cond_*`) were not
  used as repoint targets, because their shapes differ from what the specs import.
- The svllm specs are older copies of `test/01_unit/lib/gc_async_mut/slang/**`. After the
  rename, 7 of 10 pass (`weight_utils` 8/8, `tensor_pack` 13/13, `model_loader_manifest`
  7/7, `streaming_readiness` 5/5, `stream_plan` 3/3, `transport` 5/5, `tensor_bytes` 4/4).
  The other 3 are pre-implementation snapshots whose assertions predate the current API:
  `manifest_spec` 8/9 (`TODO:` example), `safetensors_spec` 8/10 (old `Dtype` field shape),
  `std_fs_spec` 9/10. They are **not** rewritten and **not** tagged. Correction: `std_fs_spec` is
  not a snapshot. The maintained `slang/nvfs_client/std_fs_spec.spl` fails the same example on this
  host (`renames staging path to final path via rt_file_move`: `expected false to equal true`, 9/10),
  so it is a live Windows `publish_atomic` failure. It is not triaged here.
  Owner question: delete the `svllm/` copies in favour of `slang/`?
- The viz canonical spec now loads. It is 0/13 because `FrameBuilder.add_surface_quad` is
  `(rect, i64) -> ()` and the spec uses the typed `(rect, SurfaceId, opacity) -> bool`
  form, so it is tagged with the specs whose code was set aside.

- Assertion-text disclosure: the svllm rename also changed one expected string in
  `model_loader_streaming_readiness_spec`, from `"svllm_streaming_readiness"` to
  `"slang_streaming_readiness"`, the event name the product now emits. The assertion is
  just as strict.

**Verification of the tags (one batch, same binary).** Each tagged spec fails on the module
its `Tracks:` line names:
- 22 fail with `Cannot resolve module: <it>` or `Module "<parent>" does not export '<it>'`.
- `rt_hal_exact_type_id_spec` and `postgres_mimic_scalar_worker_config_contract_spec` print
  `IN-DEVELOPMENT EXPLICIT ...` on an explicit-path run.
- 4 fail earlier, at **parse**: `cuda_web_layout_receipt_spec:62`,
  `gpu_mmu_placement_backends_spec:47`, `rt_hal_exact_byte_codec_owner_spec:63` and
  `rt_hal_process_task_arena_spec:89`. This is share-history merge damage; their modules are
  absent too. They need a syntax repair as well as the re-merge.
- `viz/canonical_typed_surface_composition_spec` loads and goes 0/13 on the typed-surface API.
- `hal_device_callback_capsule_spec` had already been tagged by an earlier lane, so this pass
  added 29 new tags.

Judgement call for the lead: the modules **set aside** by `fcbec1c3b62`/`e9da588ee61` are
absent from the tree, and those commits say they are pending re-merge. I treated them as
in-development (the code is missing and the re-merge owns it), not as regressions, because
origin never shipped them. Modules **deleted** outright (`88aac2ffe28`, `2cca0bc59c4`) were
not tagged.

Status stays **open**. Remaining work: re-merge the set-aside modules, then promote and
untag them. Owner decisions are needed on the 3 deleted-module specs and the svllm duplicates.

## Re-census 2026-11-30 (lane p3-z1, Windows) — only owner-decision specs remain untagged

Static census on `origin/release/1.0.0` @`c307391b76f`: every `use std.<path>` in
git-tracked `test/01_unit/lib/**` + `test/00_unit/**` resolved against
`git ls-files src/lib` (family roots and numbered-layer prefixes stripped,
`__init__` folded, bare `use std.a.b.c` may name a symbol of `a.b`).
Result: **47 unresolved module paths across 33 specs**. Every spec carrying
`@tag:in-development` was already tagged by p3-x2. The untagged rest:

- `std.file`, `std.core.dsl` — static false positives; the runner resolves both
  (p3-x2: `file_io_spec` 4/4, `dsl_spec` loads).
- `engine/signal_spec` (`common.engine.signal.event_bus`),
  `math/field/fe25519_spec` (`common.math.field.fe25519`),
  `gc_async_mut/gpu/session/adapter_honesty_spec` (4 `backend_*_adapter`) —
  the three deleted-module specs. No repoint target exists: `git ls-files src`
  has no `fe25519` file and no `backend_*_adapter`; the only `event_bus`
  modules are `web_ui/event_bus.spl` (different API, already rejected by
  p3-x2) and `editor/typed_event_bus.spl` (typed editor bus, not the
  `signal` API).

No spec edits this pass: nothing left that can be repointed. **Blocked on owner
decision** (restore the deleted modules from `2cca0bc59c4~1` / `88aac2ffe28~1`
or delete the 3 specs), plus the re-merge of the set-aside modules. Status
stays `open`.


## Update 2026-12-08 (ARM64 Linux, lane a3-2)

- Re-verified on ARM64 Linux (`thor`, HEAD `4892c7549c3`, seed `f900ca27a8 --mode=interpreter`):
  - `test/01_unit/lib/math/bignum/bignat_spec.spl` -> `36 total, 36 passed, 0 failed`.
  - Deleted-module owner-decision specs resolved in commit `d2661bbc004`: `test/01_unit/lib/math/field/fe25519_spec.spl` (`23 total, 23 passed, 0 failed`), `test/01_unit/lib/engine/signal_spec.spl` (`6 total, 6 passed, 0 failed`), `adapter_honesty_spec.spl` deleted.
- Remaining `@tag:in-development` specs stay `open` pending re-merge of modules set aside in `fcbec1c3b62`/`e9da588ee61`.

## Exact Census Update 2026-12-08 (`fix-p3-zstd-crypto`)

- Static census over all `5313` git-tracked specs in `test/01_unit/lib`, `test/00_unit`, and `test/unit/lib` against `git ls-files src/lib` (with all 11 family roots, numbered-layer stripping, and `__init__.spl` folding):
  - **0 untagged specs** have missing `std.*` imports.
  - **39 missing `std.*` module paths across 28 `@tag:in-development` specs** remain pending re-merge of set-aside modules or unwritten features.
  - Note: two non-`std.` `use common.*` specs (`test/01_unit/lib/common/wine_rtl_string_spec.spl` and `test/01_unit/lib/spec/evidence/ui_step_render_spec.spl`) reference modules absent from `src/`.
- Inspected candidate directories (`placement_backends`, `rt_hal`, `postgres_mimic`, `driver`, `fs_driver`): none match the APIs imported by the 28 `@tag:in-development` specs (not import-fixable).
- Verified sample specs via `bin/local/simple test --mode=interpreter`:
  - `test/01_unit/lib/math/bignum/bignat_spec.spl`: `36 total, 36 passed, 0 failed`
  - `test/01_unit/lib/math/field/fe25519_spec.spl`: `23 total, 23 passed, 0 failed`
  - `test/01_unit/lib/engine/signal_spec.spl`: `6 total, 6 passed, 0 failed`
- Status remains `open`.

## Update 2026-12-11 (Linux x86-64, release/1.0.0 @ ba39f22f819, seed built from this commit)

Re-verified the two non-`std.` stragglers from the 2026-12-08 census through the real runner:
- `test/01_unit/lib/common/wine_rtl_string_spec.spl` -> `error: runtime: Module "common" does not export 'wine_rtl_string'` (module exists nowhere under `src/`).
- `test/01_unit/lib/spec/evidence/ui_step_render_spec.spl` -> `error: semantic: Cannot resolve module: common.spec.evidence.ui_step_render` (module exists nowhere under `src/`).

Both specs are for never-written modules, matching this record's premise. They were UNTAGGED, so their file-load failu
## Update 2026-12-11 (Linux x86-64, subsystem-3 session, seed built from ba39f22f819+merge f368759)

Closed out the last two UNTAGGED specs with missing imports (the 2026-12-08 census
left exactly these two non-`std.*` cases open):

- `test/01_unit/lib/common/wine_rtl_string_spec.spl` — `use common.wine_rtl_string.{...}`;
  module absent from all of `src/` (verified `git ls-files src | grep wine_rtl` empty).
  Runner: `error: runtime: Module "common" does not export 'wine_rtl_string'`.
- `test/01_unit/lib/spec/evidence/ui_step_render_spec.spl` — `use common.spec.evidence.ui_step_render.{...}`;
  module absent from all of `src/`. Runner: `Cannot resolve module`.

Both tagged `# @tag:in-development` at line 1 (the convention applied to the other
28 specs in the 2026-12-08 pass), with a comment naming this record. Verified the
runner honours the tag: explicit-path run prints "IN-DEVELOPMENT EXPLICIT ... the
suite would neutralise it". No untagged spec with a missing import remains in the
census scope; the record stays `open` for the 39 missing `std.*` module paths
across the 28 already-tagged `@tag:in-development` specs (blocked on re-merge of
modules set aside in fcbec1c3b62/e9da588ee61 or first implementation).

## 2026-12-13 Wine RTL string bridge

Restored the bounded Wine startup model from 7676f37e14c after its removal
with the other Wine modules in 2cca0bc59c4. Prefixed private helpers to
avoid collisions with sibling modules. The catalog still exports the RTL
string dispatch gate. Reactivated wine_rtl_string_spec.spl and added empty
and truncated sequence coverage. A direct compiler library probe loaded the
real imports and evaluated all 29 comparisons from five examples. The
standalone self-hosted test runner was unavailable. Other imports remain open.

## 2026-12-13 PostgreSQL wire protocol session limits

Restored linux_limits and scalar_limits from the parent of fcbec1c3b62.
The resource configuration retains the original 8 MiB response limit
locally because the historical wire encoder is absent. Reactivated
postgres_mimic_scalar_limits_spec.spl. Direct compiler library evaluation
loaded the two std imports and passed nine comparisons across five examples,
including source mutation, invalid buffer size and negative capacity. The
self-hosted suite was unavailable. Other missing library imports remain open.

## 2026-12-13 UI step projection

Recovered common.spec.evidence.ui_step_render from 56c0324a706 and restored
the spec to the active suite. The current Markdown renderer splits table
cells before escaping them, so the projection encodes captured separators
and line breaks before assembling state rows. Direct compiler library
evaluation passed 25 comparisons in five examples, including audience
filtering, then reproduced and fixed the two-comparison delimiter example.
The self-hosted runner was unavailable. Other library imports remain open.

## PostgreSQL scalar control registry

Recovered the parent-owned registry from 4c1b300a837 at its original
nogc_async_mut path and returned its spec to the active suite. Invalid
namespaces previously fell back to namespace 1. They now construct an
empty registry that cannot issue handles. The public operations remain
local to the parent. No worker or network integration was added.

Direct compiler-library evaluation resolved the original std import and
passed the existing 40 comparisons in five examples. The new invalid
namespace case failed before the correction. All 11 added comparisons
then passed, including generation reuse in the last valid namespace.
The full self-hosted suite remains unrun. Other library imports remain open.

## Stage 4 tooling contracts

Recovered nogc_sync_mut.tooling.bootstrap_stage_split from 4c1b300a837
and reactivated its tooling spec. The restored duplicate check accepted
both src/app and ./src/app spellings for one source with different
object paths. The check now compares a shared relative key. Source
paths also reject empty, dot and parent segments after the optional
leading ./ prefix.

Direct compiler-library evaluation resolved the tooling and SHA-256
imports and passed nine historical comparisons in four examples.
The new alias check failed before the change. All seven additional
comparisons passed afterward. Full self-hosted suite execution remains
outstanding. Other missing library imports remain open.
