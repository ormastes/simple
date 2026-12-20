# `.?` yields `T?`, but 25 `-> bool` functions return it directly

Status: closed (P2) — verified 2026-12-14 on simple-bootstrap-1.0.0-rc.74-linux-aarch64
Earlier status: RESOLVED 2026-11-25; FIX PR #6980 — "wait verification" (host-side native verification pending)
Status re-verified 2026-08-17 by source inspection (triage shard 01).

**Filed:** 2026-08-09 (stream F3)
**Found via:** `feature/usage/wasm_compile` — row 27 of
`gated_specs_are_tautology_shells_2026-08-09.md` (P15, `1bc53420716`)
**Fixed here:** 1 of 25 sites (`wasm_backend.spl`). The other 24 are UNFIXED.

## The defect

`.?` (`EXPR_EXISTS_CHECK`) is **not** a boolean predicate. It is a
value-or-nil operator. Both the AST definition and the interpreter say so:

```
src/compiler/10.frontend/core/_AstExpr/nodes.spl:63
const EXPR_EXISTS_CHECK = 49  # .? existence check (returns T? — value if present, nil if absent)
```

```
src/compiler/10.frontend/core/interpreter/eval.spl:436-444
if tag == EXPR_EXISTS_CHECK:
    ...
    val normalized_vid = eval_option_binding_value(base_vid)
    if val_exists(normalized_vid):
        return normalized_vid          # <-- the PAYLOAD, not `true`
    else:
        return val_make_nil()          # <-- nil, not `false`
```

Nevertheless **every** tail-position use of `.?` in the repo sits in a
function declared `-> bool` and returns it unconverted. A census of
`^\s*<expr>\.\?\s*$` in tail position finds **25 sites, and 25 of 25 declare
`-> bool`**. Each leaks `nil` or the raw payload to its callers.

The `-> bool` return type is **not enforced** — the type checker accepts a
`text?` body in a `-> bool` function without a diagnostic. That is a second,
separable defect and is why this survived so long.

## Why it stayed invisible

Callers almost always use these predicates in truthy position (`if
x.has_errors():`), where payload-vs-`true` and `nil`-vs-`false` behave
identically. It only breaks on **strict** comparison. `expect(...).to_equal(true)`
is strict; `== true` is not — a `== true` probe on the same broken code returns
`true` for a text payload, so an over-casual repro will report the bug as fixed
when it is not. Use `to_equal`, not `==`, when confirming this family.

## Reproduction (before the fix)

```bash
SIMPLE_MODULE_LIMIT=4000 SIMPLE_TIMEOUT_SECONDS=3600 SIMPLE_WASM_TEST=1 \
  bin/simple test test/03_system/feature/usage/wasm_compile_spec.spl
```

```
expected nil to equal false            # js_glue absent  -> leaked nil
expected const x = 1; to equal true    # js_glue present -> leaked the payload
SPEC FILE VERDICT: ... declared>=36 executed=36 passed=34 failed=2 dropped=0
```

After the one-line fix in `wasm_backend.spl`: `passed=36 failed=0`.
Sabotage check (`!= nil` -> `== nil`) flips both cases
(`expected true to equal false`, `expected false to equal true`), so the spec
genuinely covers both directions.

## The 25 sites

Fixed:

| file:line | function |
|---|---|
| `src/compiler/70.backend/backend/wasm_backend.spl:692` | `has_js_glue()` — **FIXED (F3)** |

Unfixed — same defect, one per line:

| file:line | function | body |
|---|---|---|
| `src/app/interpreter/collections/persistent_dict/dict.spl:75` | `contains()` | `self.get(key).?` |
| `src/app/interpreter/core/symbol.spl:120` | `contains()` | `self.map[s].?` |
| `src/app/interpreter/lazy/lazy_seq.spl:415` | `any()` | `self.find(predicate).?` |
| `src/app/interpreter/lazy/lazy_seq_fixed.spl:413` | `any()` | `self.find(predicate).?` |
| `src/app/package.registry/auth.spl:44` | `save_credentials()` | `write_result.ok.?` |
| `src/app/pkg/lock.spl:47` | `has_entry()` | `self.find_entry(name).?` |
| `src/compiler/00.common/effects_cache.spl:55` | `has_violations()` | `self.violations.?` |
| `src/compiler/20.hir/inference/infer.spl:215` | `has_errors()` | `self.errors.?` |
| `src/compiler/25.traits/associated_types.spl:42` | `is_resolved()` | `self.resolved.?` |
| `src/compiler/25.traits/trait_def.spl:58` | `has_default()` | `self.default.?` |
| `src/compiler/30.types/type_system/checker.spl:277` | `has_errors()` | `self.errors.?` |
| `src/compiler/35.semantics/verification_checker.spl:143` | `has_violations()` | `self.violations.?` |
| `src/compiler/40.mono/monomorphize/binding_specializer.spl:40` | `has_bindings()` | `self.bindings.?` |
| `src/compiler/70.backend/backend/llvm_backend.spl:344` | `has_object_code()` | `self.object_code.?` |
| `src/compiler/70.backend/linker/macho_inspect.spl:204` | `macho_has_uuid()` | `lc.?` |
| `src/compiler/70.backend/linker/pe_parser.spl:299` | `pe_has_codeview()` | `obj.codeview.?` |
| `src/compiler/99.loader/jit_instantiator.spl:200` | `can_jit_instantiate()` | `self.find_possible(symbol).?` |
| `src/compiler_rust/lib/std/src/verification/lean/runner.spl:102` | `is_environment_error()` | `self.environment_error.?` |
| `src/lib/gc_async_mut/cli/simple_parser_api.spl:61` | `has_subcommand()` | `self.subcommand.?` |
| `src/lib/nogc_async_mut/actor/mailbox.spl:47` | `expects_reply()` | `self.reply_id.?` |
| `src/lib/nogc_async_mut/cli/simple_parser_api.spl:61` | `has_subcommand()` | `self.subcommand.?` |
| `src/lib/nogc_sync_mut/cli/simple_parser_api.spl:64` | `has_subcommand()` | `self.subcommand.?` |
| `src/lib/nogc_sync_mut/conf.spl:70` | `conf_has()` | `c.entries.get(key).?` |
| `src/lib/nogc_sync_mut/database/server/durability.spl:353` | `durable_file_loads()` | `SdnDatabase.load(path).?` |
| `src/os/services/vfs/vfs.spl:142` | `in_container()` | `self.container_view.?` |

Note the ones over **lists**, not options — `self.errors.?`,
`self.violations.?`, `self.bindings.?`. There `.?` returns the list itself or
nil, so `has_errors()` hands callers a list. Whether `.?` is even meant to
apply to a list is a separate open question.

## Why only one was fixed here

F3's assigned scope was the single `wasm_compile` row. `llvm_backend.spl:344`
is owned by stream F2 (LLVM backend) and was deliberately left alone —
**that is a cross-stream overlap, not an oversight.** The remaining 23 sit in
`20.hir`, `25.traits`, `30.types`, `35.semantics`, `40.mono`, `99.loader`,
`src/lib/**` and `src/os/**`; each needs its own caller audit, because a
predicate that has always returned a truthy payload may have callers depending
on the payload. A blind sweep of all 24 is exactly the kind of speculative
bulk edit that should not ride along with a one-row fix.

## Open questions

1. **Which side is wrong — the operator or the 25 call sites?** 25 of 25 uses
   treat `.?` as a predicate. Either the language intends a predicate and
   `nodes.spl:63` + `eval.spl:436` are the defect (in which case one compiler
   fix repairs all 25), or the operator is right and 25 sites are wrong. This
   needs a language-owner ruling before the sweep. **Do not sweep first.**
2. **Why is `-> bool` not enforced?** A `text?` body in a `-> bool` function
   draws no diagnostic. Fixing that turns this whole family into compile
   errors, which is the durable fix regardless of how (1) is decided.
3. Only the interpreter path was measured. The native/JIT lowering of
   `EXPR_EXISTS_CHECK` (`convert_nodes.spl:1002`,
   `compile_c_entry.spl:221`) was **not** checked and may diverge again.

## STILL_PRESENT — re-verified 2026-08-17 (P2 triage, compiler lane)

Re-measured at HEAD 2026-08-17: the site count has GROWN, not shrunk. A census
over all `src/**/*.spl` for a tail-position `.?` inside a function whose
signature contains `-> bool` finds **29 sites** (doc recorded 24 remaining);
about 22 are a bare `X.?` tail, the rest are `a.? and b.?` style compounds.
Representative live sites:

- `src/lib/nogc_sync_mut/ffi/llvm_loader.spl:41` — `return _llvm_lib.?`
- `src/compiler/70.backend/backend/llvm_backend.spl:344` — `self.object_code.?`
- `src/compiler/25.traits/trait_def.spl:58` — `self.default.?`
- `src/app/pkg/lock.spl:47` — `self.find_entry(name).?`
- `src/compiler_rust/lib/std/src/core/regex_api.spl:458` — `return search(...).?`

`wasm_backend.spl` no longer appears, i.e. exactly one site was fixed. This is a
shared root cause with
`dot_question_truthy_op_returns_payload_as_call_arg_2026-07-20.md` -- both are
the same `EXPR_EXISTS_CHECK` payload leak at
`src/compiler/10.frontend/core/interpreter/eval.spl:443-450`, seen in return
position and in argument position respectively. Fixing that one site retires
both docs; patching the 29 call sites individually does not.

NOT FIXED by this lane (interpreter path owned by a concurrent P1 lane).

## Fix 2026-09-13 (BUGFIX-6 lane) — `has_subcommand()` (3 mirrored sites)

Since this doc was last updated, several of the 24 unfixed sites were already
fixed by other lanes without this doc being updated (re-checked by content:
`symbol.spl`, `lazy_seq.spl`, `lazy_seq_fixed.spl`, `auth.spl`, `infer.spl`,
`checker.spl`, `verification_checker.spl`, `binding_specializer.spl`,
`conf.spl`, `mailbox.spl` no longer use tail-position `.?` in a `-> bool`
function). Of the remaining live sites, two
(`src/compiler/25.traits/trait_def.spl`, `src/compiler/99.loader/jit_instantiator.spl`)
are fenced for this fan-out and were not touched.

Fixed here, per the doc's own caution against a blind bulk sweep — one
caller-audited site (present as 3 near-identical mirrors across the
`nogc_sync_mut`/`gc_async_mut`/`nogc_async_mut` GC-variant families, all part
of the same `ParsedResult.has_subcommand()` API):

- `src/lib/nogc_sync_mut/cli/simple_parser_api.spl:63`
- `src/lib/gc_async_mut/cli/simple_parser_api.spl:60`
- `src/lib/nogc_async_mut/cli/simple_parser_api.spl:60`

`has_subcommand() -> bool` returned `self.subcommand.?` where
`subcommand: text?`. Caller audit: `grep -rn '\.has_subcommand(' src/ test/`
found only test callers, all using strict `to_equal` assertions
(`test/03_system/feature/usage/cli_args_default_spec.spl`,
`cli_args_subcommand_spec.spl`) — no truthy-position caller depends on the
old payload/nil leak, so converging to a real bool is safe.

RED (base `a6450c9d6f5`): `bin/simple test
test/03_system/feature/usage/cli_args_default_spec.spl` ->
`Results: 4 total, 1 passed, 3 failed` — 2 examples hit `semantic: nil is
forbidden by the non-optional return contract of 'has_subcommand'` (the
no-subcommand case, where `.?` returns nil) and 1 hit `expected build to
equal true` (the subcommand-present case, where `.?` returns the payload
text `"build"`).

Fix: `self.subcommand != nil` in all three mirrors.

GREEN: `cli_args_default_spec.spl` `Results: 4 total, 4 passed, 0 failed`.
Regression check: `cli_args_subcommand_spec.spl` (which also exercises
`has_subcommand()`) `Results: 10 total, 10 passed, 0 failed`.

Remaining unfixed, non-fenced sites (10) still need their own caller audits
per this doc's standing caution and are left for a future pass:
`dict.spl:94`, `lock.spl:47`, `associated_types.spl:42`, `llvm_backend.spl:344`
(cross-stream, owned by F2 per this doc), `macho_inspect.spl:204`,
`pe_parser.spl:299`, `lean/runner.spl:102`, `durability.spl:483`,
`vfs.spl:147`.

## Triage note 2026-09-19 (suite-2026-09-18 shard3 lane)

`test/system/features/serialization_system_spec.spl` and
`test/system/features/runtime_system_spec.spl` (identical wave-6 template
bodies from `dd5b3c98e1b`) each failed two examples under the Rust seed
(`simple.exe test --mode=interpreter`): `verify(error.? == true)` (workflow 2)
and `verify(dict.get("b").? == false)` (error 5), both
`expected false to equal true`.

Classification: STALE SPEC PIN, not a new seed finding. The pins assumed `.?`
yields `bool`; the documented contract is `.?` returns `T?`
(`doc/07_guide/quick_reference/syntax_quick_reference.md:537-549`,
`src/compiler/10.frontend/core/_AstExpr/nodes.spl:63`). Run-mode probe
confirmed seed behavior matches the `T?` contract (`dict.get("b") == nil` is
true, `nil.?` is nil, the if-body assignment persists) — no run-vs-test
divergence. Re-pinned to `verify(error != nil)` and
`verify(dict.get("b") == nil)`, the same `!= nil` idiom recorded for BUGFIX-6
above; both specs then went 33/33 green. Recorded here so a future pass does
not read the removed pins as fresh evidence that the operator must yield
bool; the operator-vs-call-sites ruling question above is unchanged.

## Triage 2026-11-04 (c28-w4)

Census 2026-11-04 (multiline grep, non-exhaustive) of tail .? in -> bool fns still live: src/compiler/25.traits/trait_def.spl:62 has_default; src/compiler/20.hir/hir_codec_key_order.spl:70 return right.?; src/compiler/35.semantics/const_keys.spl:174 has_suggestion and :299 can_validate (self.is_const and self.schema.?); src/lib/nogc_sync_mut/database/bug.spl:155 and src/lib/nogc_async_mut/database/bug.spl:151 is_split_table_db; src/app/interpreter/lazy/lazy_val.spl:390 and lazy_val_fixed.spl:388 contains; src/app/pkg/manifest.spl:108 has_dep; src/compiler/70.backend/backend/vhdl/vhdl_call_lowering.spl:292 and :855; src/compiler/60.mir_opt/mir_opt/pattern/rule_engine.spl:276. Earlier-listed unfixed: lock.spl:47 dict.spl:94 llvm_backend.spl:344 llvm_loader.spl:41 macho_inspect.spl:204 pe_parser.spl:299 lean/runner.spl:102 durability.spl:483 vfs.spl:147 (not re-read). No code change in this PR: several sit in lint/compiler lanes and each needs a caller audit. QUESTION (still blocking): operator-vs-call-sites ruling; contract doc says .? returns T? so sites should become != nil.

## Fix 2026-11-05 (wasm-fixes lane) — implicit-tail diagnostic + last two live sites

Census re-run at this branch tip (scanner over every `fn`/`me` signature
containing `-> bool`, body scanned to first dedent): all sites listed in the
2026-11-04 triage note above are ALREADY converged except two, and the two
remaining tail-shape hits (`rule_engine.spl:276` `provider.enabled and not
...missing_fact(...).?` and `hir_lowering/types.spl:1645` `not
self.symbols.lookup(name).?`) are type-honest — `not (X.?)` is a real bool.

Checker gap closed here: `infer_return_expr` (explicit `return`) already
rejected the optional payload, but the IMPLICIT tail body flowed through
body-vs-return-type `subsume` and surfaced only as a span-0:0 generic
`type mismatch` (or subsume silently, depending on the producer). The
implicit-tail path in `infer_function`
(src/compiler/30.types/type_infer/inference_control.spl) now emits the same
targeted diagnostic ("optional value of type ... cannot satisfy the
non-optional return type ... of function ... ('.?' yields T?)") for any
optional-typed bare tail body in a concrete non-optional-return function.
New pinning example in
test/01_unit/compiler/type_infer/non_optional_return_optional_payload_spec.spl
(RED before: no targeted diagnostic; GREEN after). Full spec: 8/8.

Last two live call sites fixed (caller-audited):
- src/compiler/20.hir/hir_codec_key_order.spl
  `hc_symbol_id_key_before_v1`: `if not left.?: return right.?` → the
  nil-ordering shape of its sibling `_hc_symbol_id_index_before_v1`
  (`left == nil` / `right != nil` / `left.id < right.id`). Behavior pinned by
  test/01_unit/compiler/hir/hir_codec_key_order_v1_spec.spl (its two
  `fail("MissingEvidence: ...")` examples are pre-existing intentional REDs).
  The `@workaround a174_struct_nil_comparison_dispatch_2026_10_16` marker was
  dropped: the workaround justified the `.?` shape; the sibling already uses
  struct `== nil` in the same file.
- src/compiler/95.interp/interpreter/operators.spl
  `TruthinessRules.is_truthy_string`: `v.?` → `v != ""` (semantically
  identical: `.?` on text yields the string when non-empty, nil when "").

Guard spec test/01_unit/compiler/semantics/bool_fn_tail_exists_check_spec.spl
extended with both sites (10/10).

## HB2 sweep 2026-11-05

Census missed two shapes: a multi-line call whose tail line is `...).?`
(`retained_binary_cas_verify_v1`, `src/app/build/scheduler/retained_binary_cas.spl`, `[u8]?`)
and a `.?` as the last operand of an `and` chain
(`_environment_variant_frontend_binding_live_v1`, `src/compiler/99.loader/`). Both now
`!= nil`; guard spec extended (RED 2/2 before, GREEN 2/2 after). Still open, out of the
bootstrap focus: `src/os/apps/simple_browser/main.spl:81` (`text_out.?`) and
`src/os/kernel/loader/installed_artifact_catalog_v1.spl:339` (`i64?` `.?` — also treats
0 alias bytes as false).

## hbhd leftovers 2026-11-06

Last two src/os sites fixed: `installed_artifact_catalog_v1.spl` record gate now
`installed_artifact_alias_text_bytes_bounded_v1(aliases) != nil` (0 alias bytes is valid,
was falsy under `.?`); `simple_browser/main.spl` `_read_file_via_vfs -> text?` now returns
`nil` for empty text instead of a bool. Guard spec
`test/01_unit/compiler/semantics/bool_fn_tail_exists_check_spec.spl` RED 2/3 -> GREEN 15/15;
helper now stops at `pub fn`/`class`/`struct`. Verification pending: SimpleOS native build of
both modules (stage3).

## Verification 2026-11-25 (p2w2-ab lane, release/1.0.0 @ eb3c9c25f74) — RESOLVED

Verified by code inspection on Windows host (pinned seed
`bin/simple.exe` v1.0.0-rc.1; full spec runs are environment-blocked at HEAD
because the pinned binary rejects the `@representation_boundary` annotations
added by cfd89933699 — the known source/binary inconsistency, so the two
pinning specs could not be executed here):

- Repo-wide census re-run (`\.?\s*$` over all `src/**/*.spl`, vendor
  excluded): **zero** bare tail-position `.?` statement lines remain. The 174
  remaining `.?`-at-EOL lines are all `val x = expr.?` bindings (payload
  binding, correct) or truthy-position `assert x.?` uses — not the defect
  shape.
- Spot-checked every site named in the 2026-11-04/05/06 notes:
  `src/os/apps/simple_browser/main.spl`,
  `src/os/kernel/loader/installed_artifact_catalog_v1.spl`,
  `src/compiler/25.traits/trait_def.spl`, `src/app/pkg/lock.spl`,
  `src/compiler/70.backend/backend/llvm_backend.spl`,
  `src/compiler/20.hir/hir_codec_key_order.spl`,
  `src/compiler/35.semantics/const_keys.spl` — none contain a tail `.?`.
- Durable fix confirmed in place: the implicit-tail diagnostic in
  `src/compiler/30.types/type_infer/inference_control.spl:756-759` rejects an
  optional-typed bare tail body in a concrete non-optional-return function
  ("optional value of type ... cannot satisfy the non-optional return type ...
  ('.?' yields T?)"), which converts this whole family into compile errors
  (open question 2 — closed).
- Pinning specs exist:
  `test/01_unit/compiler/semantics/bool_fn_tail_exists_check_spec.spl` and
  `test/01_unit/compiler/type_infer/non_optional_return_optional_payload_spec.spl`
  (15/15 and 8/8 green per the 2026-11-05/06 lane notes; not re-runnable on
  this host for the reason above).

The `.?`-yields-`T?` contract ruling the doc asked for is effectively settled:
all call sites were converged to `!= nil` / explicit comparisons and the
checker now enforces the contract at the tail position. Marking RESOLVED.

## Wave 6 Lane 3 Verification Receipt (2026-12-14, rc-74)

- Status: `closed` (`P2`).
- Fix ancestor check: `66424b654831` (`inference_control.spl:1074-1085`) and `88aac2ffe286` (`inference_expr.spl:614-618`) are ancestors of `da3618d33f3e1bd44482cfab9abe8398bf0c1505` (`rc-74` digest `ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`).
- Source `@workaround` check: zero active workarounds in `src/`; all 9 `src/` lines referencing this bug ID (`hir_codec_key_order.spl`, `inference_control.spl`, `inference_expr.spl`, `type_infer_types.spl`, `operators.spl`, and the 3 `simple_parser_api.spl` copies) are settled `.?`-returns-`T?` contract comments.
- Native `rc-74` probes:
  - Positive LLVM `--entry-closure` probe (`probe_bug2_pos.spl`, `.?` yielding `T?` and `!= nil` in `-> bool` fns): PASS (`exit=0`, `bug2 positive native probe ok`, build `52.72s` / peak RSS `633464 KiB`, run `0.00s` / peak RSS `1100 KiB`).
  - Negative `rc-74` compile probe (`probe_bug2_neg.spl`, `fn bad(x: i64?) -> bool: x.?`) via `$RC74_SIMPLE compile --format=smf` with `SIMPLE_TYPECHECK_PROFILE=critical`: PASS (`exit=1`, `0.77s` / peak RSS `25952 KiB`, emits `[ERROR] [typecheck] ... optional value of type '' cannot satisfy the non-optional return type '' of function 'bad' ('.?' yields T? -- the payload if present, nil if absent)`).
- Interpreter specs (`SIMPLE_BIN=$RC74_SIMPLE`, `--mode=interpreter`):
  - `reproducer=test/01_unit/compiler/semantics/bool_fn_tail_exists_check_spec.spl`: PASS (`14/14`, after updating `nogc_async_mut/database/bug.spl` check to match its `export use std.nogc_sync_mut.database.bug` facade).
  - `prevention=test/01_unit/compiler/type_infer/non_optional_return_optional_payload_spec.spl`: PASS (`8/8`).
