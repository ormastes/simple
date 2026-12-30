# Decisions on the 18 open-row questions (Fable, 2026-12-23)

Read only. Sources: bug records under doc/08_tracking/bug/db/, the documents they cite,
small text scans. Nothing here was run on a self-hosted binary unless stated.

## 2. When does compiled `text[i]` become a char (ADR-005)?

**Decision: after the next build, not in it. The next build (builder rc.78) carries only
the rule-neutral prerequisites; the switch flips in the build after it. For 1.0.0.**

Why not before the next build
- The hold's release condition (ADR-005 § Staging, record log 2026-11-05..12-19) is
  "Stage 3 links AND passes acceptance (multi-module, MCP, caret, dev hub)". A build
  that ends at noon has not passed acceptance when the next one starts.
- A compiler built by rc.78 runs its own code under the old rule (`s[i]` is a 1-char
  text) but emits the new rule into everything it compiles. So the acceptance programs,
  the specs, and the compiler itself on the following P3->P3 rebuild get the new rule
  while generation 1 still has the old one. Every site that is not rule-neutral changes
  meaning between two generations of the same source:
  `s[i] == "x"` / `!= "x"` / `match s[i]: case "x"` (true under the old rule, false or
  an error under the new), `s[i].to_i64()` / `.to_int()` (digit value, then an error),
  `s[i] + other_text`, `s[i].len()`, `s[i]` passed to a `text` parameter or used as a
  dict key, truthiness of `s[i]`.
  The lexer misreads appear only in generation 2, Stage 3 and Stage 4 stop being a
  fixpoint, and the failure cannot be told apart from an ordinary Stage 3 defect.
- `rt_string_index_char` (the entry ADR-005 names) exists in no runtime in src
  (grep: 0 files, .c/.h/.rs/.spl). The SimpleOS boot runtimes live in the frozen
  src/os (simple-os repository) and need it before any kernel is linked by a
  switched compiler (board-runnable rule).
- Size, upper bounds by text pattern (array-of-text indexing is counted too):
  src/compiler 523 lines `x[i] ==/!= "c"`, 211 `x[i].to_i64/to_int/ord()`;
  src/lib 538 / 862; src/app 625 / 347. 0 `@workaround(text_index_char)` markers.
  check-string-index-char-to-i64.shs covers only the to_i64 shape on src/lib.

Order of work
1. In the next build (neutral, old meaning unchanged): `rt_string_index_char` and the
   TAG_SPECIAL char box in the C runtime, the Rust runtime and the SimpleOS runtimes
   (PR in simple-os); the switch itself behind an env flag, default off, like
   SIMPLE_CHAR_LITERAL_LEXER.
2. Convert to forms that mean the same under both rules: `s.char_at(i)` where a text
   is wanted, `s.byte_at(i)` / `s.char_code_at(i)` where a number is wanted.
   First the build closure (lexer, parser, 10.frontend, driver, linker text code, and
   the std modules the compiler imports: text, string_core, path, sdn, json), then the
   acceptance programs (MCP, caret, dev hub), then the rest of src/lib and src/app,
   then tests.
3. Census: the admitted Stage 3 of the next build compiles the closure check-only with
   the flag on; char-vs-text and char-int diagnostics at error level; must be 0.
4. Flip the default in the following build, builder = that admitted Stage 3 (rc.78 stays
   the fallback). Same change: the readiness spec assertion
   ("keeps frozen Stage 2 rt_index_get hold intact") is inverted.
5. Stage 4 fixpoint is the proof that the closure was neutral.

Rows: text_index_char_compiler_codegen_switch_held and
indexed_char_to_i64_silent_zero_family stay held. Reproducer for closing:
test/01_unit/language/text_index_ruby_semantics_spec.spl run natively on the switched
binary (and the in-development tag removed). Prevention: a spec that compiles one
program with rc.78-rule and new-rule compilers and expects equal output for the neutral
forms, and an error for `s[i] == "x"`; the siblings `"".ord()`, `char_code_at(99)`
must raise, not return 0.

## The other 17

Basis for each: the record at origin/release/1.0.0 (1e7a6ed7569) and the files named.
"Read" means source or document text; none of these was run.

### 1. Enum tables keyed by the bare name (enum_bare_name_collision_registry, P1)
Decision: for 1.0.0 a compile error when two enums with the same bare name and
DIFFERENT variant lists are both reachable in one build (promote the existing
warning[enum-bare-name-ambiguous], #6111). Enums with identical variant lists stay
legal. The module-path key (registry + native ABI + seed hash_variant_discriminant) is
after 1.0.0.
Why: the record's own analysis (§4, §9, §10) says 192 of the 332 are identical and
benign, a 332-name sweep is "not recommended", and the discriminant is a cross-crate
runtime ABI with five definitions. An ABI and seed-hash change this close to a release
risks every lane to cure a case the error already makes loud. The error removes the
silent wrong answer (first-wins in the interpreter, last-wins in MIR).
Order: count the divergent reachable pairs per build closure with the warning ->
rename or qualify those -> error -> (later) module-qualified key in one change.
Row: stays open until the error is on; then it can close as "refused", with the re-key
filed as a new row. Reproducer: two modules, enum Mode {A,B} and enum Mode {X,Y,Z},
both imported, must fail to compile in every lane. Prevention: identical-variant pair
compiles and matches correctly in interpreter, MIR and native.

### 3. `const N: usize` generics (pure_parser_const_generic_params_no_hir_typecheck)
Decision: not for 1.0.0. Keep the fail-closed HIR refusal, with a message that says
const generics are not supported. Retitle the row as a feature request.
Why: the record lists consumers that would read a const N as a type parameter
(eval_calls, call_method_eval, semantic_link); half support is worse than none.
Row: can close after the retitle. Reproducer: generic_bound_transport_spec (21/21).
Prevention: const_generic_param_fail_closed_spec (fn/struct/class/trait/impl/alias).
Both must run on a self-hosted binary, not only the seed.

### 4. `var xs: [i64]` without a value (parser_nested_block_..., subcause 2)
Decision: keep the refusal for dynamic arrays only (the current behaviour); the message
names `= []`. Not widened to every type: src/compiler has about 301 and src/lib about
499 `var x: T` lines without a value (text count), so a general refusal is its own
sweep, to be done together with a definite-assignment check after 1.0.0.
Basis: record title and log; text count. 1.0.0: yes.

### 5. Block-scoped `use p.{items as new}` (same row, subcause 3)
Decision: this is a resolution bug, not a policy question. The spec shows `new` as a
parameter name working (`fn pick(new: [i64], ...)`: `new[index]` lowers to one
rt_array_get), so an import alias named `new` must bind the same way. Fix the
block-scoped alias lookup. If the fix does not fit 1.0.0, a block-scoped `as new` is
refused with a clear error until then; no assertion in the spec changes.
Basis: record title, spec lines 160-182 read. Not run.
Row: closes when subcause 1 (do-block bridge) has run on a self-hosted binary and
subcauses 2 and 3 are fixed or refused. Reproducer: parser_contextual_new_scope_spec.
Prevention: flat_ast_do_block_bridge_spec plus one alias example.

### 6. Borrow kept alive across a blocking foreign call (resource_borrow_pinning_not_enforced)
Decision: static check only in 1.0.0 (a move or drop of a resource while a borrow is
live across a foreign call is a compile error; the record says BorrowGraph.record_move
and MirCallOrigin already do this, 22/22 on the interpreter). Runtime pinning later,
as its own design row.
Row: stays held until the five resource specs pass on a native self-hosted binary; then
close and file the runtime-pinning row. Reproducer: resource_move_while_borrowed_spec.
Prevention: resource_borrow_pinning_prevention_spec.

### 7. A program defines a function with a prelude builtin's name (prelude_builtins_rebindable...)
Decision: nothing new. The owner decided on 2026-11-11: keep the fence (exit, dprint,
panic), no explicit-versus-transitive rule. Decision 10 removes the transitive case as
a side effect (an unlisted name is no longer bound). Whether a module may define its
own function named like an unfenced prelude builtin stays as it is today (allowed).
The row does NOT close by this: the record says the fence exists only in the Rust
seed (interpreter_eval.rs) and is absent from the self-hosted HIR (48 names unfenced).
Order: port the fence to src/compiler HIR -> decision 10 error stage -> close.
1.0.0: yes. Reproducer: check-prelude-builtins-unshadowable.shs on a self-hosted
binary. Prevention: module B defines `exit`, A imports B; A's `exit` is the prelude's.
Basis: record log only.

### 8. Loop exits before the overwrite, two arrays share a buffer (stored_array_copy_exit_before_overwrite)
Decision: value semantics win, and the price is stated. In the record's own loop the old
holder (`acc`) IS read after the `break`, so a correct program copies once per
iteration: quadratic, and it reverses `exit_before_overwrite_keeps_base_cost` (the
Opus review of #17960 rejected exactly this cost: 1.62 s and 2.0 GB at 16k, killed at
32k). I accept the time cost for this shape only: an exit between the first mutation of
the new value and the overwrite, after which the old holder is read. Exits after which
the old holder is dead keep the no-copy path. Copying at the exit edge is not possible:
the buffer is already changed there.
I do not accept the memory cost: 2 GB for 16k short arrays suggests the replaced
buffers are not released (an inference, not measured). Condition to land: peak memory
linear in the array size at 64k iterations. If that cannot be met, the row stays held
and the wrong value stays recorded; do not land the quadratic-memory version.
1.0.0: yes if the memory condition holds. Basis: record descriptions and logs; not run.
Reproducer: the record's `pack / push / break / acc = nx` program, same answer in
interpreter and JIT. Prevention: the cost test rewritten as a memory bound, and the
lbrk shape (array-local store, literal slot).

### 9. By-value struct parameter stored back twice (seed_by_value_param_relink_residual)
NOT DECIDED. What is missing: the two documents of the language disagree and I could
not run the shapes (host memory limit today).
- Both twin specs assert that a callee's change to an array field of a parameter
  WITHOUT `mut` reaches the caller: rl_unroll3(p: RlOuter) pushes three times and the
  expected caller length is 5 (seed_by_value_param_relink_residual_spec, read).
- #18265 and #18318 "isolate" value-struct parameter array fields on the JIT, and the
  JIT twin now fails with 2 != 5, 2 != 3, 2 != 3 (record log 2026-12-18).
So the question is not which lane has a bug, but which rule holds: does a non-mut
struct parameter share its array fields with the caller (the specs) or not (the two
PRs, and the 2026-12-05 by-value decisions)? One of the two has to be withdrawn.
To decide I need: the five shapes run on the current seed JIT and interpreter, and
the review text of #18265. My leaning is isolation (a non-mut parameter that changes
the caller is an alias leak), which would change 11 expected values; that is too large
to authorise from log lines.

### 10. Dict with a struct key (dict_struct_key_identity_keyed...)
Decision: struct keys compare and hash by value, class keys by identity (todo 1221).
The native lane keeps identity today on purpose (runtime_native.c:17376, record log),
so a copied key misses silently. Until codegen marks struct keys: a warning on a
native dict with a struct key type, counted over the build closure first; it becomes
an error when the count is known and the sites are repaired (a new error without a
census could stop the build).
1.0.0: warning yes; implementation or error as soon as the census allows.
Basis: record log only. Reproducer: rt_dict_struct_key_hash_selfcheck G1/G2.
Prevention: dict_struct_key_structural_identity_spec on a native binary, plus a
class-key identity case.

### 11. build_supervised has no caller (supervised_builder_unwired_and_no_peak_rss)
Decision: keep it, do not wire it for 1.0.0, do not delete it.
Why: it has a planned consumer in writing: doc/03_plan/infra/unstable_mode_build_side.md
and parallel.spl:603-609 name it "the real implementation" of unstable mode, waiting
for a one-module compile CLI; two specs exercise it (peak RSS, survives worker death);
it is the only code that survives a dead worker, which the 6 GB build goal needs.
For 1.0.0: `--unstable` on the path that cannot honour it should fail, not print a
notice and build anyway. Row: stays open as a feature row, P3, retitled.

### 12. SMF interpret cache "has no shipped writer" (smf_interpret_cache_never_admits_default_writer_rows)
Decision: keep the reader, delete nothing for 1.0.0. Lane A's premise holds in part:
`simple watch` (src/app/watch/main.spl -> runner.spl) does not reach
watcher_daemon_start, and I found no other caller of it (git grep), so no shipped
command writes a row today. But the admission fix landed days ago (#16270, #16591;
spec 11/11 green and red with the fix reduced, record log 2026-12-17), the daemon is
the written consumer, and deleting a just-repaired reader a week before a release buys
nothing. Wire `watch` to the daemon after 1.0.0 or delete both then.
Row: stays open, retitled "watcher daemon has no caller". Reproducer for a later close:
`watch` writes a row and a following `run` admits it. Basis: record, two source files.

### 13. 170 compiler modules used only by tests (test_only_functions_family_census)
Decision: no deletion before 1.0.0. A ratchet only (count may not grow), plus the
lint the record asks about in place of one row per item. Deletion after the release,
in batches of about ten modules, each batch with: a search of simple-os and simple-ide
(the frozen directories moved there and import compiler modules), a search for
registration by name (command_registry path strings, bootstrap_check.spl lists,
simple.sdn manifests, dispatch tables, `file_read("src/...")` in specs), and a search
of doc/03_plan for a planned consumer.
Why: "used only by tests" was false for build_supervised (11) and "no writer" was
false for 12; the census itself calls its number a floor and its items unfiled.
Row: stays open; the census number becomes the ratchet baseline.

### 14. Seed interpreter lacks 5 pinned-process functions (trace_seed_interp_refuses_owned_process_v3)
Decision: do not add them. The seed is bootstrap-only. The five stubs must raise a
clear error naming the function (owner rule 2026-12-04: an unbound call raises, never
nil). Retitle to "trace owned-process specs need a self-hosted runner".
Row: closes when trace_query_p0_spec and the owned-process spec pass on a self-hosted
binary. Prevention: a seed spec that expects the error text, not a skip. Later.

### 15. Stage 4 resume from an admitted Stage 3 (stage4_resume_from_admitted_gap)
NOT DECIDED: the documents do not give the answer. What they do give:
- bootstrap-from-scratch.sh:4889-4891 refuses it on purpose ("direct Stage 4 resume
  bypasses the admitted Phase 2 build manager"); it is not an accident.
- The help text of the same script still advertises --resume-stage4-from-admitted,
  and .claude/rules/bootstrap.md:17 lists resume-stage4-from-admitted.sh as a
  sanctioned script; bootstrap_options.md:90 calls it "legacy" beside the managed
  resume (--resume-managed-from-admitted, which needs a typed Stage 4 planner receipt).
- No rule says whether the legacy flag is retired or to be re-admitted under the
  manager. The row stays held. The question for the owner is exactly that; if retired,
  the help text, the contract test (it fails on "effective jobs") and the row go with it.

### 16. Must the seed check argument types? (function_argument_types_unchecked)
Decision: no. But the self-hosted compiler must reject statically in every command.
The record shows it does not: Stage 2 `run --mode=interpreter` lowers
takes_i("hello") with 0 errors and fails only at run time inside the callee.
Row: stays open until `run`, `test` and `compile` of a self-hosted binary refuse the
call before execution. 1.0.0: yes. Reproducer: the record's takes_i program.
Prevention: function_argument_types_checked_spec driven through the CLI, not the
library entry.

### 17. usize / isize (unresolved_type_declared_nowhere_family)
Decision: names for the target's pointer-width integer, not fixed aliases of u64/i64.
On a 64-bit target they are u64/i64 and mix freely. On a 32-bit target they are
u32/i32, and decision 4 applies between usize and u64 (cast needed, literal range).
Why: today HIR lowering says Int(64) (hir_lowering/types.spl:2094, hir_types.spl:868)
while the layout says pointer bytes (target_hir_resolution.spl:52: 4 on x86, arm32,
riscv32). On the three 32-bit SimpleOS targets a usize field is laid out in 4 bytes and
computed in 8: truncated stores and wrong struct offsets at every extern boundary.
A fixed alias would freeze that. 1,303 uses.
Order: HIR lowering takes the width from the target (one place) -> a 32-bit layout
spec -> the 32-bit kernels rebuilt (simple-os). 1.0.0: yes for 64-bit behaviour
(unchanged); the 32-bit change with the next simple-os sync.
Reproducer: struct with a usize field between two u8 fields, offsets and a stored
0x1_0000_0001 on x86_32 and x86_64. Prevention: hir type of usize per target triple.

### 18. A `()` argument in the LLVM ABI (same row)
Decision: not passed. A unit parameter is erased from the native signature at the
definition and at every call, in LLVM, Cranelift and C alike, including function
values, closures and a generic instance with T = unit; inside the callee the local is
the unit constant. An extern fn with a unit parameter is a compile error.
Why: the record shows rc.74 AOT fails take_unit(u: unit) by passing a void-typed
value. 1.0.0: yes. Reproducer: take_unit direct, through a function value and through
a generic. Prevention: the same three on Cranelift.
Row: closes only with 17's reproducer too, and the cross-module struct fallback that
the record names as its remaining scope.

### 19. Files of one directory see each other's names without an import
Decision: decision 10 does not end it. Keep it for 1.0.0, as lane A proposes.
What the module document says (doc/07_guide/language/module_system.md): a directory
with `__init__.spl` is one "directory-scoped module" whose manifest controls "what
child modules share"; a same-directory caller already has a written "compatibility
exception" for private functions (table under "Private functions across directories").
It says nothing for or against implicit sibling names. So the code
(resolve_package_sibling_symbols) is deliberate and undocumented, and decision 10 is
about what `use m.{a}` binds, which is a different mechanism.
Order: 1.0.0: document it in module_system.md as a compatibility exception and add a
ratchet on the 601 pairs (may not grow). After 1.0.0: warning, sweep, then error, the
same path as decision 10. Reason to end it later: a name that appears from a
neighbouring file is the same hidden binding decision 10 removes, and the sibling
sweep has been a lowering hot spot (riscv hardening notes, 2026-07-28).

## Basis of each row
Document or source read: 1, 2, 5, 11, 12, 15, 17, 19. Record log lines only: 3, 4, 6,
7, 8, 9, 10, 13, 14, 16, 18. Nothing was run. Row 17 rests on two source sites
(hir_lowering/types.spl:2094, target_hir_resolution.spl:52); note that with this rule
code that type-checks on a 64-bit target can need a cast on a 32-bit one.

## Decision 13 (Fable, 2026-12-23): the type of a literal beside an f32, and f32 beside f64
Row BUG-NATIVE-F32-MIXED-ARITH-PRECISION-20261210. Read only: the record, its document
(doc/08_tracking/bug/llvm_f32_plus_f64_literal_in_f32_2026-12-10.md),
f32_matrix_precision_spec.spl headings, syntax_quick_reference.md (Float Literals,
Typed Numbers). Nothing was run.

One principle for integers and floats
(a) A plain literal has no type of its own beside a typed operand: it takes that
    operand's type. Alone it defaults (integer i64, float f64).
(b) Two typed operands combine without a cast only when one type holds every value of
    the other; the result is the wider type. Otherwise it is a compile error.
(c) Comparisons go by value.
Integers already follow it: `u64 + 1` is u64 (a), u8 beside i64 is i64 (b), signed
beside u64 is refused (b, decision 12), signed against u64 compares by value (c,
decision 8). The one standing exception is integer to float, which the owner allowed
on 2026-11-13 and which every lane and the matrix spec already pin (int x f32 -> f32).

1. The literal takes f32. `(-2000000000 as f32) + 1.0` is f32 arithmetic:
   -2000000000.0. This reverses, for a literal only, the rule written into the record
   on 2026-12-11 ("an unsuffixed float literal is f64").
   Why: an integer literal beside an f32 is already f32 on every lane (`g + 1`), so
   `g + 1` f32 and `g + 1.0` f64 was two rules for one case; with f64 the result type
   drifts from f32 to f64 by touching a literal (and costs a promote and a demote in
   f32 code); and `x == 0.1` for `x = 0.1f32` is false under the f64 rule.
2. Scope.
   - All of + - * / % and ** and all six comparisons.
   - Literal on the left or on the right.
   - An integer literal beside an f32 is f32 (unchanged). An integer literal that f32
     cannot hold exactly (above 2^24 and not representable) is an error, as 256 into a
     u8 is (decision 4). A float literal is rounded to f32 without a diagnostic.
   - A negated literal (`-1.0`) and a parenthesised literal count as plain literals;
     an expression of two literals (`1.0 / 3.0`) is computed as f64 and is NOT a plain
     literal (same line as the integer rule in HIR, hir_is_plain_int_literal).
   - A constant or a `val` declared without a type is not a literal: `val K = 1.0` is
     f64, and `f32 + K` widens to f64 by (b). A suffixed literal (`1.0f64`) is typed.
   - With no typed float operand beside it the literal stays f64 (`val pi = 3.14`).
3. f32 variable beside f64 variable: widening to f64, no error and no warning. Every
   f32 value is an f64 value, so (b) allows it; this keeps "Float64 wins" of
   f32_matrix_precision_spec. It is not the decision 12 case: neither of i64 and u64
   holds the other. Comparison of f32 with f64 is by value (the f32 is widened).
   Not decided here: the implicit f64 -> f32 store (`val y: f32 = <f64 expr>`); it is a
   lossy conversion and should get its own row.

Lanes that change (for the literal case only; typed f32 x f64 stays f64 everywhere)
- Self-hosted HIR lowering: stamp the plain float literal with the f32 type of the
  operand beside it, next to int_typed_operand_v1 in
  20.hir/hir_lowering/_Expressions/expression_core.spl. One place; the lanes below then
  read the type instead of each deciding.
- Self-hosted MIR: 50.mir/_MirLoweringExpr/expr_dispatch.spl, the
  `left_f32 and (right_f64 or result_f64)` widening cast must not fire for a literal.
- Rust seed: hir/lower/expr/operators.rs and codegen/llvm/functions.rs
  binop_result_type (the 2026-12-11 change, narrowed to typed operands),
  interpreter/expr/ops.rs `(Float32, Float)` for a literal operand, and the Cranelift
  fpromote path. These need a seed redeploy; until then the seed difference is recorded,
  not worked around.
- The self-hosted interpreter already gives -2000000000.0 (coordinator's measurement).
Authorised assertion changes: test_lower_f32_plus_f64_literal_is_f64 becomes "is f32";
test_lower_mixed_float_width_binop_result_types and
llvm_binop_result_type_mixed_float_width_is_f64 keep f64 for typed operands and gain a
literal case. No other assertion changes.

Examples a spec should pin, same output in interpreter, Cranelift, LLVM and seed
  val e: i32 = -2000000000 ; val g: f32 = 16777216.0 ; val d: f64 = 1.0 ; val K = 1.0
  (e as f32) + 1.0        -> -2000000000.0   (f32)
  1.0 + (e as f32)        -> -2000000000.0   (f32, literal on the left)
  g + 1.0, g + 1          -> 16777216.0      (f32, both)
  g * 1.0000001           -> 16777218.0      (f32)
  g + d, d + g, g + K     -> 16777217.0      (f64)
  g + 1.0f64              -> 16777217.0      (f64, suffixed)
  (0.1 as f32) == 0.1     -> true ; (0.1 as f32) == (0.1 as f64) -> false
  (0.1 as f32) < 0.1      -> false
  g + 16777217            -> compile error (literal not exact in f32)
  val pi = 3.14           -> f64
  g / 24                  -> 699050.6875     (f32, unchanged)
1.0.0: yes for the self-hosted lanes; the seed follows with its next redeploy. The row
stays open until the examples agree on LLVM and Cranelift native binaries.
