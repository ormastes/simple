# Member visibility policy exists but HIR lowering never enforces it

**Status:** FIXED — projected from `bug_db.sdn` status `fixed` on 2026-12-11; this record had no Status line.

- Date: 2026-10-26 | Owner area: src/compiler/20.hir/hir_lowering + 00.common/dependency | Size: M
- Symptom: test/01_unit/compiler/hir/member_visibility_enforcement_spec.spl 11/17 fail, all "compile-rejects ..."
  (`expected false to equal true` from `messages_contain(errors, "field \`secret\` is not visible")`,
  "aggregate constructor \`Vault\` is not visible", etc.). The "compile-allows" cases pass trivially.
- Evidence: policy helpers `member_visibility_allows`, `aggregate_constructor_visibility_allows`,
  `member_access_scope_for_modules` (src/compiler/00.common/dependency/member_visibility.spl:71,106,122) are only
  exported (dependency/__init__.spl:74-76) and used by test/01_unit/compiler/dependency/member_visibility_spec.spl.
  No caller in src/compiler/20.hir. No source anywhere emits the diagnostic text "is not visible" for fields
  or aggregate ctors (only a stale comment at 20.hir/hir_lowering/_Expressions/expression_support.spl:241).
  Same on origin/main and origin/release/1.0.0. Field typing (expression_support.spl:225 field_type_for_owner_raw)
  never consults visibility.
- Secondary: peer/up-field tests synthesize sources under `src/compiler/20.hir/...`; log shows
  `[parser_error] ... 1:14: expected Ident, got IntLit '10'` (numbered layer dir `20.hir` lexed as number in a
  generated import path), so layer-path normalization (member_layer_and_tail, member_visibility.spl:47) must not feed
  `20.hir` into source text.
- Repro: `bin/simple.exe test test/01_unit/compiler/hir/member_visibility_enforcement_spec.spl --no-session-daemon`
- Fix: call the policy from field-read lowering and aggregate-constructor lowering, emit the diagnostics the spec expects.

## Resolution (2026-10-27) - NOT FIXED; blocked on a parser/flat-AST prerequisite. Implementation plan

Baseline 6/17. A prototype HIR wiring reached 9/17 (all code reverted; nothing from it is committed), then was
withdrawn because it is unsound without the prerequisite below.

### Blocking root cause (cross-layer, outside 20.hir)
Field visibility never reaches HIR. `ModuleSurfaceField.visibility` is copied from `ParserField.visibility`, but
the flat-AST bridge hardcodes it: `10.frontend/_FlatAstBridge/module_assembly.spl` builds fields through
`flat_parser_field_from_nodes(...)` which sets `Visibility.Private, is_public: false` (lines ~252-282), and the core
parser records no per-field modifier at all (`decl_struct_def` in `10.frontend/core/_Ast/decl_nodes.spl:612` carries
only names/types/defaults/bits). So `pub value`, `pub(up) value`, `pub(package)`, `pub(friend)` all look private.
Measured with the prototype: `pub struct Record: pub value: i64` + `Record(value: 7)` is rejected as
"aggregate constructor `Record` is not visible". Also, parser default is Private and the compiler's own sources
declare most cross-module fields without `pub` (e.g. `ModuleSurfaceField` read in module_import_registration.spl),
so enabling enforcement unconditionally will reject self-hosted sources; needs a migration/ratchet decision first.

### Plan
1. Parser: record per-field visibility in `parse_struct_decl`/class/actor (accept `pub`, `pub(up|peer|package|friend)`),
   add parallel `decl_field_visibility: [[text]]` in `core/_Ast/decl_nodes.spl` (+ `flat_pool_enc/dec`, copy/reset sites,
   `decl_get_field_visibility`), consumed by `flat_parser_field_from_nodes` via `convert_decl_visibility`-style mapping
   (`friend` -> `Visibility.Internal`). Bumps the flat-pool/SPAB cache format version.
2. HIR registration (`20.hir/hir_lowering/_Items/module_import_registration.spl`, right after
   `struct_field_types_by_name[canonical_composite_name] = ...`): compute once per imported composite
   `member_access_scope_for_modules(self.module_filename, pkg(module_logical_name_from_path(self.module_filename)),
   imported_mod.canonical_path, imported_mod.package_name, imported_mod.friends, imported_mod.internal_exports.contains(imported_name))`
   and store scalar verdicts in two new `HirLowering` dicts (`types.spl`, reset in `context_helpers.spl`):
   `member_field_access_allowed: {text: bool}` keyed `"<module>.<Type>#<field>"` and `member_ctor_allowed: {text: bool}`
   keyed `"<module>.<Type>"` (via `member_visibility_allows` / `aggregate_constructor_visibility_allows`). Use string
   interpolation for keys, not 3-operand `+`.
3. Enforcement, in `_Expressions/expression_support.spl`: `check_member_field_visible(base, field, span)` (owner via
   `owner_type_id_for_base_raw` then `field_owner_for_hir_expr`; key via defining_module + "." + name) called in
   `expression_core.spl` Field arm just before `field_type_for_hir_base`; `check_aggregate_constructor_visible(callee,
   spelling, span)` called in the `ExprKind.Call` arm on the lowered callee (spelling = Ident name or last Field
   segment, so aliases report `AliasVault`). Emit via `self.error("field `x` is not visible from this module", span)` /
   `"aggregate constructor `X` is not visible from this module"`. Prototype result: private imported field read, ctor,
   alias ctor, call-result `.secret`, non-parent `pub(up)`, un-exported friend field, re-export owner all passed.
4. Remaining spec gaps independent of the above:
   - "stored nominal call result" (`val v = make_vault(); v.secret`): local `val` bound to a call needs its return type
     recorded in `local_struct_types` (statements.spl ~134-180 only handles `StructName(...)`).
   - "qualified private ctor" (`vault.provider.Vault(secret: 1)`): qualified callee does not lower to the type symbol;
     resolve via `qualified_types`.
   - SFFI case: spec fixture path `src/lib/nogc_sync_mut/sffi/provider.spl` + module `std.sffi.provider` makes
     `module_surfaces_from_modules` fail ("module surface name disagrees with its path derivation ...
     derived=lib.nogc_sync_mut.sffi.provider"); the std alias fold must cover this path or the fixture changed.
   - Numbered-path IntLit: NOT generated source. The spec's own text `use compiler.10.frontend.shared.node.{...}`
     fails in the parser (`expected Ident, got IntLit '10'`); `use` path segments that are integer tokens must be
     accepted by the use-path parser. The two peer-layer specs need that.
5. Verify: spec 17/17; dependency/member_visibility_spec 10/10; dependency/visibility_spec 20/20;
   mdsoc/feature_layer_matrix_spec 16/16; then a self-host lint/lowering sweep to size the existing private-field fallout.

## Progress 2026-10-27: field visibility plumbing landed in the working tree (enforcement still OFF)
- Parser now records per-field visibility (`decl_field_visibility`, text codes, `pub(friend)` = "internal"),
  encoded/decoded in the flat pool (codec `spl-flatpool-v12-field-visibility`, cold cache on first run),
  and `flat_parser_field_from_nodes` sets `ParserField.visibility`/`is_public` (REQ-PARSER-FIELD-VIS-001).
- Spec `frontend/flat_pool_field_visibility_spec.spl`: red 0/4 -> green 4/4.
- Regression: hir/member_visibility_enforcement_spec 6/17 -> 6/17 (unchanged, HIR check not wired);
  dependency/member_visibility_spec 10/10 -> 10/10; flat_pool_codec_roundtrip 18/18; flat_pool_truncation 13/13.
  Pre-existing and unchanged: facet_flat_decl_codec 0/2, frontend_shared_parse_cas_v1 2/4, flat_ast_if_else_bridge executed=0.
- Remaining: HIR enforcement behind opt-in switch, then bulk `pub` migration / ratchet baseline.

## Resolution 2026-11-06 - wired behind opt-in (enforcement default OFF)
- HIR: import registration records per-composite denials
  (`record_imported_member_visibility`, `member_access_scope_for_modules` once per
  imported composite); field reads (`check_member_field_visible`), constructor calls
  (`check_aggregate_constructor_visible`, bare/alias/qualified spellings) and
  `pkg.mod.Type(...)` method-call form (`check_qualified_constructor_visible`) emit
  "field `x` is not visible from this module" / "aggregate constructor `X` is not visible from this module".
- Parser: `friend PKG` and `internal_export NAME` module directives were never parsed by the
  core parser (ParserModule.friends/internal_exports always empty); now lowered to inert
  markers folded by module_assembly. No flat-pool shape change.
- Opt-in: `HirLowering.enforce_member_visibility`, set by `SIMPLE_HIR_ENFORCE_MEMBER_VISIBILITY=1`.
  Default stays OFF because the self-hosted tree declares most cross-module fields without
  `pub`; turning it on by default needs the `pub` migration / ratchet (separate work).
- Spec fixtures fixed: peer/SFFI cases used module names disagreeing with path derivation
  (`compiler.10.frontend...`, `std.sffi.provider`), so the surface builder errored and the
  peer allow-case passed vacuously. Use-path IntLit parsing is therefore not required.
- Evidence: member_visibility_enforcement_spec 6/17 before (release/1.0.0) -> 18/18;
  dependency/member_visibility_spec 10/10; flat_pool_field_visibility_spec 3/4 unchanged
  (pre-existing codec-version pin failure, same before/after).

## Reopened 2026-12-11 - two security gaps left by the opt-in resolution

- (a) **The Rust seed never checked constructor visibility.** `run` and `compile` both accepted
  `Vault(secret: 42)` from a module that only imports `Vault` (repro: provider `pub class Vault: secret: i64`,
  consumer `use vault.provider.{Vault, peek}` + `Vault(secret: 42)` -> `forged 42`, exit 0; `compile` links a binary).
  The seed is the deployed `bin/simple`, so the rule had no enforcing lane at all.
- (b) **Capability classes rely on constructor privacy.** `WindowsPrimaryConnectionVerifiedV2`
  (`src/lib/nogc_sync_mut/io/windows_primary_connection_admission_v2.spl`) is only protected today because
  `verify_v2` re-checks at claim time. The planned split (S4, 6 back-edge rows) removes that second check, after
  which a forged instance is an admission.

### Census 2026-12-11 (`sh scripts/check/check-aggregate-ctor-baseline.shs --census`, release/1.0.0 `28410f8781a`; first run at `fd1e1692036` gave 33,117 / 8,528 / 3,535 / 21,054)
A tree-wide run of the self-hosted HIR with the switch set is not available: no self-hosted binary is deployed and
the seed interprets the HIR lowering at ~2 min per 18 small fixtures. The census is therefore textual and
over-approximate on the requester side (bare-name match), i.e. an upper bound.
- 33,120 sealed aggregates (class/struct with at least one non-`pub` field).
- 8,526 are constructed by non-test code outside the declaring file (49,861 requester files): the baseline
  (8,380 unique `file|Type` rows: 6,590 `src`, 1,550 `test` helpers, 156 `examples`, 48 `doc`, 36 `scripts`). They need `pub`
  fields or a factory. 371 rows carry a capability-like name (`admission|verified|token|grant|receipt|capab|permit|witness|proof|attest|credential|authority|admit`);
  those are the leak candidates to review first.
- 3,542 are constructed outside the declaring file by tests only (exempt, `/test/` rule unchanged).
- 21,052 are never constructed outside the declaring file: sealed from today, including all three
  `WindowsPrimaryConnection*` classes.
- Field reads were not counted (needs type resolution); they stay behind `SIMPLE_HIR_ENFORCE_MEMBER_VISIBILITY=1`.

### Decision and fix 2026-12-11
- Constructor rule is default-on in BOTH lanes with no off switch; the env var now gates field reads only.
- Legacy pairs are frozen in `scripts/check/aggregate_ctor_baseline.txt` (`file|Type`), checked by
  `check-aggregate-ctor-baseline.shs` (stale row or added row fails; manifest row `local-aggregate-ctor-baseline`).
  That row is `local` tier with no CI job yet, so "the file only shrinks" is enforced by review plus two
  tripwires that do run: the seed cargo test and the HIR spec both fail if an admission class is ever listed.
  Promoting the row to the required job is an open item.
- Cost of the `file|Type` key, stated: a listed type stays constructible by ANY module, new ones included. That
  covers the 371 capability-named rows until they are migrated. A requester-qualified key was rejected because
  a missed pair is a hard build break and the textual census cannot prove requester completeness.
- No separate constructor-token guard was added: the capability classes are sealed by not being listed, in both
  lanes, with no switch.
- Seed: `aggregate_ctor_denied` (`interpreter_module/module_loader.rs`), enforced at
  `Lowerer::lower_struct_init_fields` (JIT run + `compile`; `T(..)`, `T { .. }`, alias, qualified, spread) and in
  the interpreter at `instantiate_class_with_def` and the brace-literal arm. Message matches the HIR text; the
  driver never falls back to the interpreter on it. Parameter and field defaults are judged as the declaring
  module's code.
- Self-hosted HIR: `member_ctor_denied` is recorded and consulted without the switch;
  `record_imported_member_visibility` skips baselined pairs (`aggregate_ctor_is_baselined`).
- Known limits: the seed treats `pub(peer)` fields as private and does not test `internal_export` for
  `pub(friend)` fields (no field in the tree uses either); a name declared by several modules is refused only
  when every declaration refuses it; the interpreter does not judge a class whose declaring module it cannot
  establish, and judges a METHOD's parameter default as the caller's code (stricter, never more permissive).
- Baseline regenerated at `28410f8781a` (8,380 rows; 0 `WindowsPrimaryConnection*` rows). Specs that write
  multi-module fixtures outside a `test/` path and construct a bare-field type across modules fail at the next
  seed redeploy and need `pub` fields (five seed cargo fixtures were migrated that way in this change).
- Remaining: migrate the 8,380 baselined pairs to `pub` fields or factories (review the 371 capability-named
  rows first), then turn on field-read enforcement with its own ratchet.

### Continuation 2026-12-11 (seed lowerer defaults, e2e evidence)
- False denial found by the seed cargo suite and fixed: the seed lowerer inlines an IMPORTED callee's
  parameter default at the call site (`fn plan(lim: Limits = Limits())`), and judged the constructor there as
  the CALLER's. `lower_default_expr_in_callee_scope` now judges it as the callee's declaring file
  (`imported_fn_default_owner_files`, propagated through `bind_imported_defaults`; `Owner.method` defaults use
  the owner type's single declaring file). Unknown, ambiguous, local or nested callees fall back to the caller.
  Red: `imported_constructor_default_lowers_in_caller` failed; green after. Guard:
  `imported_default_cannot_launder_a_sealed_constructor_from_a_third_module` (a third module's default that
  constructs `Vault` stays refused, i.e. the callee rule is not a blanket pass).
- Seed e2e: `src/compiler_rust/driver/tests/aggregate_ctor_visibility_run_tests.rs` drives the real binary
  (`run` JIT + `SIMPLE_EXECUTION_MODE=interpret`, and `compile`) from fixtures outside `test/`. Against the
  deployed seed (`SIMPLE_CTOR_VIS_TEST_SEED=bin/local/simple`) 6 of 7 fail (every forge runs, including
  `WindowsPrimaryConnectionWindowV2(..)` from a non-test module); on this change 7/7 pass.
- Pre-existing, not changed here: the interpreter lane cannot call an aliased class import at all
  (`function `X` not found`, same before/after); `compile` refuses an omitted non-literal parameter default
  before the visibility rule is reached; `cargo test -p simple-driver --lib` does not build at this base
  (`misc_commands.rs:1510` destructures a 3-tuple from a 4-tuple `parse_run_args`).
- **Open gap (nominal identity, not constructor visibility):** a consumer that declares its OWN
  `class Vault: pub secret: i64` and passes it to the provider's `fn peek(v: Vault)` runs (`shadow 77`) in the
  seed, before and after this change. A capability check that only takes a parameter typed by name can be fed a
  same-named look-alike. Needs nominal type identity at cross-module call boundaries in the seed; the HIR lane
  was not probed for it.
- Remaining admission checks, not done: a Stage 2 self-compile and a whole test-tree pass on a seed built from
  this change.
