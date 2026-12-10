# Seed interpreter: `.?` operator yields value-or-nil, not bool; module-private `val` imports resolve inconsistently
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

- **Date**: 2026-08-16
- **Status**: FIXED (2026-11-11, lane interp12) — Divergence A reclassified + census-converted (pinned, spec green); Divergence B fixed (`pub val`) with the chunked-decode root cause closed by Divergence D's ByteArray-concat fix (spec green); Divergence D FIXED at root; the 2026-11-09 Part A `bool?` JIT fix is verified on fresh seed 46fe8f6b6def (specs 7/7, 10/10, 8/8 + JIT repro matches); Divergence C split out to `seed_semantic_errors_lack_position_2026-11-09.md`. See "Addendum 2026-11-11". (Supersedes:) PARTIAL FIX (Divergence A: 2 sites fixed in h1_client.spl, 43 total sites tree-wide remain; Divergence B: constant made pub; Divergence C: open)
- **Area**: compiler_rust (seed interpreter), lib/gc_async_mut/gpu/browser_engine
- **Related**: `src/lib/gc_async_mut/gpu/browser_engine/net/h1_client.spl` (TLS handshake guard), `src/lib/gc_async_mut/gpu/browser_engine/net/entity/request_types.spl` (BROWSER_MAX_RESOURCE_BYTES)

## Divergence A — `x.? == false` dead guards — RECLASSIFIED 2026-08-16: not a compiler divergence, a call-site idiom trap

**RECLASSIFIED:** `.?` returning `T?` (value-or-nil, never a bool) is the
DOCUMENTED language semantics
(`doc/07_guide/quick_reference/syntax_quick_reference.md` § "Existence Check
(`.?`) — Returns `T?`") and is implemented identically by BOTH compilers: the
seed (`interpreter/expr.rs` `Expr::ExistsCheck`, whose comment cites the
value-return contract) and the self-hosted compiler
(`src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl` `case ExistsCheck`,
whose comment explicitly forbids collapsing to a bool — that was a past
regression). The original claim below that "the self-hosted compiler correctly
returns a bool" was WRONG: `.?` returned bool in an older language version
(see `exists_check_value_return_spec.spl` — "After the `.?` return-type
change"), and the census sites are legacy idiom from before that change. The
guards are dead under EVERY compiler, so the fix belongs at the call sites:
`x.? == false` → `x.? == nil`, `x.? == true` → `x.? != nil` (keeping `.?` so
empty text/array/dict still count as absent). Exception: a `bool?` receiver
passes its bool through, so there the idiom is live and stays. Census
conversion executed tree-wide 2026-08-16; pinning specs:
`test/03_system/feature/usage/exists_check_bool_comparison_trap_spec.spl`
(8/8 under the seed) and `seed_semantic_divergences.rs` items A.

**Seed behavior (original analysis, terminology stale):** The `.?` optional-query operator yields the wrapped value if present, or `nil` if absent — not a boolean. This is semantically correct for optional chaining *values*, but becomes a trap when used in boolean comparisons.

Probe output from seed interpreter:
```
nil .? => nil
nil .? == false => false
filled .? => x         (where x is the wrapped value)
filled .? == true => false
filled .? == false => false
```

Therefore `x.? == false` **never fires** regardless of whether x is nil or filled — under both compilers. (This paragraph originally claimed the self-hosted compiler returns a `bool` here; that was wrong — see the reclassification above.)

**Impact:** At `src/lib/gc_async_mut/gpu/browser_engine/net/h1_client.spl:279`, the TLS handshake was guarded by:
```
if conn.tls_conn.? == false:
  // establish TLS
```

Under the seed, `tls_conn.? == false` never fires. The guard is always skipped, so handshakes were never established. Even with a real TLS runtime linked, every HTTPS fetch died at "missing TLS connection" fallthrough — a runtime mystery until the seed divergence was identified.

**Fixed 2026-08-16 at 2 sites in h1_client.spl:**
- Line 279: changed to `== nil`
- Second site in `get_mock_registry`: changed from `.? + .unwrap()` (which failed semantic narrowing under seed) to optional `match`

**Census — 43 total sites tree-wide using `.? == false` / `.? == true`** (as of 2026-08-16):
```
src/app/interpreter/helpers/debug_spec.spl
src/compiler/50.mir/intrinsics.spl
src/compiler/60.mir_opt/mir_opt/mod.spl
src/compiler/70.backend/linker/macho_parser.spl
src/compiler/70.backend/linker/pe_parser.spl
src/compiler/85.mdsoc/construct_checker.spl
src/compiler/85.mdsoc/layer_checker.spl
src/compiler/90.tools/lint/_LintMain/config_and_model.spl
src/compiler/99.loader/module_resolver/resolution.spl
src/lib/common/io/types.spl
src/lib/gc_async_mut/gpu/browser_engine/net/h1_client.spl (2 fixed, 0 remain)
src/lib/gc_async_mut/gpu/engine2d/draw_ir_adv.spl
src/lib/gc_async_mut/package/installer/backend_fpm.spl (appears 2x: gc_async_mut, nogc_async_mut, nogc_sync_mut versions)
src/lib/gc_async_mut/web/browser_session_loading.spl
src/lib/gc_async_mut/web/browser_session_runtime.spl
src/lib/nogc_async_mut/debug/formats/dwarf_parser.spl
src/lib/nogc_async_mut/debug/formats/test/.spipe_matchers_*.spl (6 test files)
src/lib/nogc_async_mut/package/installer/backend_fpm.spl
src/lib/nogc_sync_mut/debug/formats/dsym_resolver.spl
src/lib/nogc_sync_mut/debug/formats/dwarf_parser.spl
src/lib/nogc_sync_mut/debug/formats/test/.spipe_matchers_*.spl (6 test files)
src/lib/nogc_sync_mut/package/installer/backend_fpm.spl
src/lib/nogc_sync_mut/tooling/easy_fix/types.spl
src/os/compositor/host_compositor_core.spl
src/os/tools/log/log_viewer.spl
src/os/tools/pkg/pkg_resolver.spl
src/os/tools/proc/kill_tool.spl
src/os/tools/proc/nice_tool.spl
```

**Recommended fix:** Add a lint rule banning `.? == false` / `.? == true` patterns (since `.?` never yields a boolean under any compiler). Convert all 43 sites to `== nil` / `!= nil` for optional tests. Every unfixed site is a latent dead-guard under every compiler.

## Divergence B — Module-private `val` imports bind to a non-int sentinel

`BROWSER_MAX_RESOURCE_BYTES` in `src/lib/gc_async_mut/gpu/browser_engine/net/entity/request_types.spl` was declared as `val` (non-exported, module-private). Despite this, two files imported and used it:
- `src/lib/gc_async_mut/gpu/browser_engine/net/h1_client.spl`
- `src/lib/gc_async_mut/gpu/browser_engine/web/browser_session.spl`

The self-hosted compiler resolves it correctly. Under the seed interpreter, the first arithmetic using the constant dies with:
```
error: semantic: type mismatch: cannot convert array to int
```

The constant binds to an opaque sentinel value (likely an array representation), not an integer. This prevents any computation using the constant, breaking chunked-transfer decoding logic.

**Fixed 2026-08-16:** Made `BROWSER_MAX_RESOURCE_BYTES` a `pub val` in request_types.spl. The constant is now exported and resolvable by both consumers.

**Downstream failure:** The chunked-decode path still fails even with the constant properly exported. Investigation ongoing on the browser lane; the cause is not yet isolated.

**Recommendation:** Search for other cross-module imports of non-pub `val`s, particularly in browser_engine and adjacent libraries. Pattern to audit:
```
use ... (path to non-pub val constant)
```
in files that are not in the same module as the constant's definition.

## Divergence D — Reassigning a `var [u8]` loop accumulator via `+` dies with "cannot convert array to int" — FIXED 2026-08-16

**FIXED at the root:** concat arms for packed `Value::ByteArray` were added in
`src/compiler_rust/compiler/src/interpreter/expr/ops.rs` (ByteArray+ByteArray,
plus mixed Array/ByteArray arms for the `var acc: [u8] = []` empty-literal
case, which lowers to a generic Array). The per-byte `.push()` workarounds in
`h1_client.spl` were REVERTED to plain `+` concat. The pinning tests in
`seed_semantic_divergences.rs` were flipped to assert the fixed behavior
(4/4 pass) and live https re-verified. Original analysis kept below.

**Seed behavior:** inside a `while` loop, `acc = acc + other_bytes` (both `[u8]`)
throws `error: semantic: type mismatch: cannot convert array to int` on the
first non-empty right-hand side. A standalone `[u8] + [u8]` concat outside this
loop/reassignment shape is fine, and the self-hosted compiler accepts the
original code — the failure is narrowly the reassign-accumulator-via-`+` idiom.

**Impact:** three sites in `src/lib/gc_async_mut/gpu/browser_engine/net/h1_client.spl`
(`parse_chunked_body_bytes`, `read_tcp_response_bytes`, `read_tls_response_bytes`)
— this was the last blocker for seed-run https fetches after the TLS delegates
landed, because example.com serves chunked transfer encoding.

**Fixed 2026-08-16 (workaround):** replaced each `x = x + y` with a per-byte
`for b in y: x = x.push(b)` loop — the same `[u8]` concat idiom already used in
`debug/formats/test` codeview/pdb/macho helpers, i.e. an established seed-safe
pattern, not a novel hack. Verified: chunked fixture parses and live
`https://example.com` loads (559 bytes) under the seed.

**Underlying seed bug:** fixed (see header) — pinpointed while writing the pinning test:
only the packed `Value::ByteArray` representation triggers it (bytes from
runtime externs like `rt_io_tcp_read`/`rt_bytes_alloc`); a `[u8]` array
LITERAL lowers to generic `Value::Array`, which has a dedicated
`Array + Array` concat arm in
`src/compiler_rust/compiler/src/interpreter/expr/ops.rs:680-684`.
`ByteArray + ByteArray` has no such arm and falls through to numeric
coercion (`src/compiler_rust/compiler/src/value_impl.rs:137`), producing the
"cannot convert array to int" error. Fix = add a ByteArray concat arm; then
revert the per-byte `.push()` workarounds and flip the pinning test.

**Pinning tests:**
`src/compiler_rust/compiler/tests/seed_semantic_divergences.rs` (divergence A
still pins current seed behavior — a failure there means A got fixed;
divergence D's tests now assert the FIXED concat behavior) and
`test/01_unit/lib/gc_async_mut/gpu/browser_engine/h1_response_parse_spec.spl`
(6 parse cases incl. the chunked regression, compiler-agnostic).

## Divergence C — Seed reports semantic errors with no position information — split out to seed_semantic_errors_lack_position_2026-11-09

Both divergences A and B presented as runtime mysteries (nil pointer dereference, type mismatch with no source location) because the seed's semantic error reporting omits file and line number information.

Error format under seed:
```
error: semantic: <error message only>
```

Error format under self-hosted:
```
<file>:<line>:<col>: error: semantic: <error message>
```

This lack of context makes seed-vs-self-hosted discrepancies hard to localize. A semantic error can be traced only by runtime behavior (where it manifests), not by its origin.

**Diagnosability gap:** The seed should report error position on all semantic failures.

**Status:** Open; no immediate fix planned. Workaround: use the self-hosted compiler for debugging semantic errors, not the seed.

## Landing note (2026-08-16)

The two h1_client.spl guard fixes landed in the browser development lane. The BROWSER_MAX_RESOURCE_BYTES `pub val` change was made but downstream chunked-decode failure was not resolved as part of this investigation — that work remains open.


## Update 2026-11-05 (F1 lane)

Divergence A residual fixed in the seed BDD assertion path
(`src/compiler_rust/compiler/src/interpreter_call/bdd.rs`, comparison-form
`expect`): `expect(opt.? == nil)` collapsed `.?` to bool and compared
`false == nil`, so the spec said false while `simple run` said true. A `.?`
compared with a literal `nil` now keeps its `T?` value. Repro:
`test/01_unit/compiler/interpreter/exists_check_presence_regression_spec.spl` case "optional .? passes the payload through". Divergence C
(module-private `val` imports) is outside the `.?` family and stays open.

## 2026-11-07 (round 15) status correction
Verdict: fixed (already). Divergence A is a reclassified call-site idiom trap (census converted
2026-08-16) and is pinned by `test/03_system/feature/usage/exists_check_bool_comparison_trap_spec.spl`;
the "PARTIAL FIX / 43 sites remain" header above is stale. Prevention spec path is that same file.

## 2026-11-09 — Part A (`bool?` payload comparison) fix implemented, verification pending
Owner decision: `x.? == true/false` is nil-safe and matches self-hosted (`bool_false().? == false` true;
`nil == false` false; `nil != true` true). Divergence C was split out to
`seed_semantic_errors_lack_position_2026-11-09`.

Root cause: the INTERPRETER was already correct (`Some(x)` vs `x` bridged in `BinOp::Eq`; forced-interpreter
run gives true for all cases). The divergence is the JIT lane: under `run`, `main` is JIT-compiled, and
`HIR lower_binary` compared a tagged optional slot (`Pointer<bool|int>`, also what `.?` yields in value
position) against a RAW scalar word, so `bool_false().? == false`, `bool_false() == false` and
`int_f() == 5` were all false. Fix: `lower_binary` (hir/lower/expr/operators.rs) boxes the raw side and compares
both via `rt_unwrap_or_self` as ANY (tagged equality; nil never equals a boxed scalar).
Tests: `optional_scalar_eq_raw_scalar_uses_tagged_equality` / `raw_scalar_and_nil_comparisons_keep_plain_binary`
(control_flow_tests.rs) and the spec above (the `simple test` runner uses the interpreter lane, so the spec
pins semantics; the JIT repro is `simple run` on a `fn main()`).
Evidence: `simple run` on a `fn main()` repro (`e=bf().?` ...): before (bin/simple.exe) `e == false` false,
`bt().? == true` false, `ki() == 5` false, `bf() == false` false; after (rebuilt seed) all true, while
`bf().? == true` false, `bn().? == false` false, `bn().? != true` true, `bn().? == nil` true, `ki().? == false` false.
HIR red->green: `optional_scalar_eq_raw_scalar_uses_tagged_equality` fails without the fix, passes with it.

## 2026-11-09 (follow-up) — Part A seed fix (owner decision), Part C split

Owner decision (memory owner-decisions-20261106 item 14): the seed treats
`x.? == true` / `x.? == false` nil-safely, matching pure Simple.

- **Pure-Simple reference** (native stage2 `stage2_new4.exe` probe): nil `text?`
  -> neither literal; present `text?` -> neither; `bool?` false -> `== false`;
  `bool?` true -> `== true`; nil `bool?` -> neither.
- **Seed divergence found**: the interpreter already matched; the default
  `simple run` engine (JIT lane, HIR->MIR->Cranelift) answered false for BOTH
  literals on a `bool?` receiver (`SIMPLE_EXECUTION_MODE=interpret` true vs
  `jit` false on the same file).
- **Fix**: `src/compiler_rust/compiler/src/hir/lower/expr/operators.rs`
  `lower_exists_check_bool_compare` — `x.? ==/!= <bool literal>` lowers to
  `rt_is_present(x) and rt_unwrap_or_self(x) ==/!= literal` on tagged words.
- **Tests**: `compiler/tests/exists_check_bool_compare_jit.rs` (JIT red 3072 vs
  expected 6288 before the fix, green after; interpreter green both) and
  `seed_semantic_divergences.rs::dot_query_bool_comparison_matches_pure_simple`.
- **Part C** split to `seed_semantic_error_missing_position_2026-11-09.md`.
- Status: fix-implemented-verification-pending.


## Addendum 2026-11-11 (lane interp12) — verified FIXED on fresh seed 46fe8f6b6def

The header's "PARTIAL FIX / 43 sites remain" predates the 2026-11-07 round-15
correction and the 2026-11-09 Part A seed fix; this addendum closes the last
open in-scope item (Part A verification) and re-confirms the pins.

**Verification actually run** (worktree simple-p3-interp12-20261111, seed-smoke):

```
# Part A JIT repro (bool? payload compare, doc's e=bf().? shape), default run lane:
./bin/simple.exe run build/review/p3fix-interp12-20261111/tmp/row4_jit_repro.spl --no-cache
# e==false true | bt.?==true true | ki==5 true | bf==false true
# bf.?==true false | bn.?==false false | bn.?!=true true | bn.?==None true | kf.?==false false
# — exactly the documented post-fix values

# interpreter specs:
./bin/simple.exe test test/01_unit/compiler/interpreter/exists_check_presence_regression_spec.spl --mode=interpreter --no-cache   # 7/7
./bin/simple.exe test test/01_unit/compiler/interpreter/exists_check_bool_payload_compare_spec.spl --mode=interpreter --no-cache # 10/10
./bin/simple.exe test test/03_system/feature/usage/exists_check_bool_comparison_trap_spec.spl  --mode=interpreter --no-cache     # 8/8
./bin/simple.exe test test/01_unit/lib/gc_async_mut/gpu/browser_engine/h1_response_parse_spec.spl --mode=interpreter --no-cache # 6/6 (chunked regression pin)
```

Divergence C (semantic error position) remains tracked in its split-out doc and
is intentionally not covered here. Verdict: STALE (no new code change this
lane).

## 2026-12-09 — Plain `T? == T` half superseded

The owner decided on 2026-12-09 that `T? == T` is a compile-time type error
(E1003). See `seed_option_equality_unwraps_inconsistently_2026-12-09.md`.

- **Superseded:** the non-`.?` forms in the 2026-11-09 evidence, such as
  `ki() == 5` and `bf() == false`. They are now E1003 in every seed lane.
- **Kept:** the `.?` form stays nil-safe as decided on 2026-11-09. This covers
  `x.? == true/false`, `false == x.?`, and a local bound directly to `x.?`
  (`val e = bf().?` then `e == false`).
  - `reject_option_vs_bare_eq` exempts these forms.
  - Pins: `exists_check_bool_compare_jit.rs` (2/2) and
    `exists_check_eq_raw_scalar_uses_tagged_equality`.
- **Spec change:** `exists_check_bool_payload_compare_spec.spl` example 10
  (`int_five() == 5`) now asserts `int_five() == Some(5)`. The spec is 10/0.
