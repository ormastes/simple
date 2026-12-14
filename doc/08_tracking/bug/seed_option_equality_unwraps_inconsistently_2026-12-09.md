# Seed: Option equality silently unwraps, and inconsistently (2026-12-09)

- **Severity:** P2
- **Status:** CLOSED (verified at tip 2026-12-12 and Linux ARM64 2026-12-13; seed rule confirmed by the owner 2026-12-09; self-hosted `unify`/equality E1003 gap closed 2026-12-11, `kimi-win-rel100-sub1-lane10`; deployed seed rebuilt 2026-12-12 rejects Optional-vs-bare comparisons with E1003 — see bug db rows 1-2)
- **Component:** Rust seed interpreter, Option comparisons and the `to_equal` matcher
- **Found by:** Fable review of the #15613 stale-reader follow-up (branch `work/15613-stale-readers-20261209`)

## Summary

On the Rust seed (`bin/local/simple`, 55214880 bytes, 2026-12-07), comparing an
Optional to a bare value is accepted: the seed unwraps `Some(v)` for some types
and not for others. The `to_equal` matcher and the `==` operator also disagree
about `text`. No doc or owner decision allows this implicit unwrap, and it hides
stale readers: after #15613 changed `NLLError.primary_span`, `TypeInfo.bits`/`signed`
and `CompileError.location` to Optional, specs that compared them to bare values
kept passing on the seed.

## Measured (Fable probes `probe.spl`, `eq_spec.spl`)

| Expression | Seed result |
|---|---|
| `Some(3) == 3` | true |
| `Some(false) == false` | true |
| `Some("abc") == "abc"` | **false** |
| `expect(Some("abc")).to_equal("abc")` | **passes** |
| `expect(Some("7:3-8")).to_equal("zzz")` | fails (`expected Option::Some(7:3-8) to equal zzz`) |
| `Some(3) < 4` | type error |

So `==` unwraps `i64` and `bool` but not `text`, the matcher unwraps `text`,
and ordering comparisons do not unwrap at all.

## Expected

One rule. Comparing `T?` with `T` should be a type error (or always false), as
with ordering. Presence is checked with `.is_some()` / `.is_none()` / `if val`,
and the value with `?? default` or after unwrapping.

## Workaround in tree

The #15613 follow-up converted the known sites to `x ?? -1` / `x ?? ""` /
`x ?? false`, so they no longer depend on this leniency:
`ownership_flow_spec`, `nogc_assignment_policy_spec`,
`test/fixtures/compiler/nogc_nll_flow_probe.spl`, `vhdl_backend_spec`,
`compiler_sffi_top_level_json_field_spec`, `compiler_sffi_wire_serialization_spec`.

## Fix scope

Seed only; not fixed in the follow-up. A fix will turn red any remaining spec that
compares an Optional with a bare value. Those are real stale readers.

## Fix (2026-12-09, branch `work/seed-option-eq-to-be-none-20261209`)

**Rule chosen: `T? == T` / `T? != T` is a compile-time type error (E1003).**
**The owner confirmed this rule on 2026-12-09.** It was picked over "always false" because a
silent `false` hides the stale readers this bug is about, while E1003 names
each one. `expect(Some(42)).to_equal(42)` goes red under either rule.

- HIR (JIT, native, Rust test runner):
  `reject_option_vs_bare_eq` (`hir/lower/expr/operators.rs`) runs on `==`/`!=`
  and on `to_equal`/`to_be`/`to_not_equal`. It fires when the payload and the
  bare side have the same scalar class (int, float, bool, text, char) and the
  bare side is neither an Optional nor a `Some(..)` constructor. A `Some(..)`
  constructor is itself judged only against a literal (`Some(3) == 3`),
  because the seed types list/dict `last()`/`get()` as their bare payload.
  `Some(v)`, `None`, `?? d`, `.is_some()` and Option-vs-Option stay legal.
  Two declared same-class scalar Optionals now compare through
  `lower_optional_pair_eq`, which tests presence and then the payload.
- `Option<text> ?? ""` is now typed `text`, like `text? ?? ""` already was
  (`expr/control.rs`). It used to stay an Option. This also fixed a JIT
  wrong value: `(o ?? "").len()` printed `nil` on base.
- `.?` is exempt only against a bool. `x.? == true/false`, and a `val` bound
  to `x.?` compared with a bool, keep the 2026-11-09 nil-safe presence
  comparison (`seed_optional_query_comparison_divergence_2026-08-16.md:201-222`).
  Against a value of any other known scalar class (`x.? == 3`,
  `ot().? == name`, `expect(x.?).to_equal(3)`) it is E1003: `.?` on a `T?`
  passes the Optional through, so that is a payload compare. An operand of
  unknown type is not judged, as everywhere else in this check. (The first
  version exempted any `.?` comparison; Fable review r2.)
  `is_exists_check_value` recognises the exists-check `LetIn` shape and
  locals recorded in `FunctionContext.exists_check_locals`.
  `exists_check_bool_payload_compare_spec` is 10/0 and
  `tests/exists_check_bool_compare_jit.rs` is 2/2.
- Lane parity. `simple run` of a file without `main`, `simple test`, and the
  interpreter fallback now lower the entry file through HIR before
  interpreting it (`reject_option_vs_bare_eq_in_interpreted_code`,
  `driver/src/exec_core.rs`). Only an E1003 from that pass is fatal; every
  other lowering error is ignored there, so files the interpreter used to run
  still run. The pass acts only when the FIRST lowering error is E1003: a file
  whose lowering stops earlier on another error is not checked, and the
  interpreter then unwraps as on base.
- Cost. Only the entry file's own bodies are lowered; imports give types
  through the module resolver. The compiler's own bundled tool apps (the
  `simple test` runner client and single-file runner, lint, ...) are exempt.
  The first version lowered the whole flattened import closure, including
  those tool apps, and cost about +0.45 s and +66 MB per spec file. So a
  violation inside an imported helper file is caught only when that helper
  is itself run, compiled or censused. Measured 2026-12-10, base
  `1b22f401760` seed vs this branch, 6 alternating runs each: `simple test`
  `exists_check_bool_payload_compare_spec` 1128 vs 1117 ms, `csm_seal_spec`
  1372 vs 1389 ms (ranges overlap), RSS 337.1 vs 337.6 MB; `simple run` of
  a nonce copy of a spec 10-13 ms on both. A 20-case matrix
  (literal, typed and untyped variable, slot, `.?` direct/reversed/bound,
  matcher forms) gives the same accept or reject on `run`, the interpreter,
  `simple test` and the Rust runner. The Rust runner only prints `FAILED`
  without the E1003 text; `simple run <spec>` shows it.
- The message names the operand and the statement line, for example
  `type mismatch at line 24: cannot compare an optional \`text?\` (\`get\`)`.
  An expression statement has no span, so the line is the last statement
  with one, often the line before the `expect`.
- The first version also had a value-level interpreter rule (`Option::Some`
  against a scalar literal). It was removed. It refused
  `val plain: i64 = j_opt; expect(plain).to_equal(88)`, whose declared type
  is bare, because the interpreter keeps the `Some` in a bare slot. It also
  refused cases that `run` accepts, which broke parity. All lanes now share
  the one static rule.

### Census

- Census method: a temporary hook made native-build stop after HIR.
- Entry closure of `src/app/cli/main.spl` with `SIMPLE_BOOTSTRAP=1`:
  50 sites in 16 files.
- All of `src`, chunked per directory: 84 sites in 35 files.
  - Two false-positive classes were found and fixed in the checker or
    typing: `Option<text> ?? ""` and `Some(..)` on the bare side.
- About 45 `.spl` files were rewritten with result-preserving forms:
  - `(x ?? "") == "lit"`
  - `x == Some(v)` (list, dict and parse results)
  - `(f ?? 1.0) != 0.0`
  - in-bounds `xs[i]`
- Re-census after the fixes: **0** sites in `src`, both normal and
  `SIMPLE_BOOTSTRAP=1`.
- Second census (2026-12-09/10, after Fable found 21 unswept red specs):
  - Every spec file (24,640) was lowered through the same static pass the
    interpreter lanes now run. 103 files had E1003, 55 do not parse, the
    rest were clean.
  - The 103 files were rewritten and re-lowered until clean. A rewrite
    unwraps the Optional side with `?? <sentinel>` (a value that differs
    from the expected one), indexes in-bounds lists with `xs[i]`, or
    compares `== Some(v)`. Two `src` sites were found the same way
    (`src/app/ui.tauri/backend.spl`, `src/app/ui.electron/backend.spl`).
  - `src` per directory through native-build stopped after HIR: 0 E1003
    in every directory outside `src/app`.
  - `src/app` per subdirectory (304), with the two name-colliding trees
    (`llm_caret`, `llm_caret/claude_full`) and every top-level `src` file
    lowered one file at a time: 0 E1003 after the two backend fixes. One
    file, `src/app/llm_caret/gui_metal.spl`, does not lower.
  - Running the affected specs found 18 more that failed. 17 compare an
    Optional the static pass cannot see (methods of `std.*_immut` classes
    reached through a star re-export, for example `PersistentMap.get`); they
    were rewritten by hand. The 18th, `optional_join_parse_i64_spec`
    (`val plain: i64 = j_opt; expect(plain).to_equal(88)`), was fixed by
    removing the interpreter value rule, not by a rewrite. That spec, like
    `spec_nullable_matcher_spec`, pinned the old unwrap on purpose
    (`m_parse == 19`, `j_opt == 88`); those lines now unwrap with `??`.
  - These 18 surfaced only because they were among the 244 run. How many
    more specs compare an Optional the static pass cannot see is unknown.

- Third census (2026-12-10, Fable review r2: `.?` narrowed to a bool
  operand, pre-check lowers the entry file only). All 29,764 `.spl` files
  under `test/` (specs, helpers, fixtures) and the 852 `src` files that
  use `.?`, each lowered on its own: 48 files had E1003, 206 gave no
  verdict (do not parse, or are not runnable entries), the rest were clean.
  - 39 `.?` lines compared with a non-bool: 30 `check(d.get("key").? ==
    "value")` in `auto_comprehensive_{1..30}_spec.spl`, now
    `check((d.get("key") ?? "<absent>") == "value")`, plus
    `sfnt_utf16be_native.spl` (2), `zig_embedded_features_spec.spl` and
    `intensive_failure_contract_spec.spl` (6, bound `.?` locals).
  - 14 plain `T? == T` files the flattened pass had not reported (an
    earlier error in an imported file stopped it first) or that are not
    specs: rewritten the same way; `native_option_bool_eq_vs_literal`
    now compares `== Some(true)` / `== Some(false)`.
  - One false positive fixed in the compiler: `"{x.?}"` is a single-part
    f-string that lowers to the bare `.?` HIR, so it looked like an
    exists-check; an f-string operand is now never treated as one.

### Evidence

`option_bare_equality_tests.rs`:

| Lane | Before (base) | After |
|---|---|---|
| Probe, interpreter | `Some(3)==3` true; `Some("abc")=="abc"` true | E1003 |
| Probe, JIT | `Some("abc")=="abc"` **false**, the rest true | E1003 at HIR |
| Probe, native (`native-build --runtime-path libsimple_runtime.a`) | `text_eq=false`, the rest true; `(o ?? "").len()` printed empty and `<value:0x1>` | E1003; correct `3 0 true` |

`cargo test --release -p simple-compiler --lib`: base `1b22f401760` 10 failed,
this branch 13. The 3 extra were
`interpreter_assertion_rejects_some_against_scalar_literal`, which pinned the
removed value rule and is deleted, and two `sffi_*` live-object-count tests
that pass when run alone (`--test-threads 1`): parallel-counter flakes, not
this change. `tests/exists_check_bool_compare_jit.rs`: 2/2.
After rebasing onto `5a9d72b1b77`: 13 failed; the 3 not failing on base all
pass alone (`--test-threads 1`), so they are parallel flakes too.

### Specs

- Default lane, 643 specs that use the presence matchers or
  `to_int`-style assertions:
  - 61 specs failed after the fix and not before.
  - Every one was an Optional-vs-literal assertion in spec code, so all are
    test bugs.
  - Each was rewritten to keep its semantics:
    - `expect(x ?? <sentinel>)`, with a sentinel that differs from the
      expected value;
    - or `== Some(v)` / `to_not_equal(Some(v))`.
  - `spec_nullable_matcher_spec` had pinned the implicit unwrap and now pins
    Option-vs-`Some`.
  - All 61 now match base. The 5 that still fail fail identically on base.
- A random 200 of the roughly 21,000 unswept `to_equal` specs: **0** newly
  failing (2 were not run because they timed out).
- Before and after on 244 affected specs (every changed spec, Fable's 113
  candidates and the 103 census files), base `1b22f401760` vs this branch:
  **0** newly failing, 1 newly passing
  (`option_presence_and_equality_spec`), 24 failing identically on both.
  Re-run on the tree rebased onto `5a9d72b1b77`: same result, and the 24
  have the same pass/fail counts as base with no E1003.
- Four rewritten specs fail or do not run on both sides, so their rewrites
  are not confirmed by a run: `nvme_cosmos_openssd_boot`, `bootstrap_mcp`,
  `llvm_backend_e2e`, `windows_local_process_principal_v1`.

### Gaps

- The static check cannot see the type of some operands: ANY-typed values,
  suffix-guessed returns, and methods of classes reached through a star
  re-export (`std.nogc_sync_immut.{PersistentMap}` -> `get`). Those
  comparisons still unwrap silently, and every lane accepts them alike
  (matrix row `imp_lit`: run, interpreter, `simple test` and Rust runner
  all accept). 18 specs of that kind were found by running them and were
  rewritten by hand; the census cannot list the rest.
- The census reports the first E1003 per lowering. Another lowering error
  earlier in a file hides any E1003 after it, and 55 spec files do not
  parse at all, so they were not checked.
- Self-hosted compiler (closed 2026-12-11, `kimi-win-rel100-sub1-lane10`):
  `src/compiler/30.types/type_infer/core.spl` `unify` now has an explicit
  `Optional(T)` vs `T` arm that never implicitly unwraps, and equality
  inference (`==`/`!=` plus `expect(x).to_equal` / `.to_be` / `.to_not_equal`)
  reports same-class `T? == T` with the canonical `error[E1003]` message
  (`cannot compare an optional ...`), anchored at the comparison line rather
  than `0:0`. It mirrors `reject_option_vs_bare_eq`: `.? == true/false` (and
  an unannotated immutable `val` bound to `.?`) is accepted as a presence
  test while `.? == <non-bool scalar>` is E1003; `opt == Some(v)`,
  `opt == None`/`nil`, `Some(..)` on the bare side, `Some(..) == non-literal`,
  `??`, and unknown operand types are not flagged. `Some`/`None` are
  registered as polymorphic Option constructors in HM builtins, and
  `subsume` boxes a bare `T` into an `Optional(T)` slot (never the reverse).
  `simple check` renders the tagged inference error with code `E1003`; the
  driver typecheck pass keeps the prior `Mismatch` severity (Advisory-silent,
  error under Deny). Verified on the interpreter:
  `test/01_unit/compiler/type_infer/option_bare_equality_e1003_spec.spl`
  27/27 PASS. `compiler_hir` (1.16.0) and `compiler_codegen` (1.17.3) bumped
  in `config/build/carbon_lib_packs.sdn`. A deployed self-hosted full binary
  (`bin/release/<triple>/simple`) was not rebuilt in this lane.
- The Rust test runner (`SIMPLE_TEST_RUNNER_RUST=1`) shows a rejected file
  as `FAILED` without the E1003 text.
- There is no flow narrowing, so `x != None and x == ""` has to be written
  `(x ?? "") == ""`.
- JIT `[f64].get(i) == Some(x)` is false for a present element, on base and
  after the fix alike. Filed as `jit_f64_list_get_some_compare_false_2026-12-09.md`.
