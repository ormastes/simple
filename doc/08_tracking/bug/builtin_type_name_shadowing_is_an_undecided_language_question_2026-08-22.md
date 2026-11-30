# `struct text:` shadowing the built-in string — resolved by owner decision 2026-11-29
## Status: FIX-IMPLEMENTED-VERIFICATION-PENDING (owner decision 2026-11-29)

**Status:** FIX-IMPLEMENTED-VERIFICATION-PENDING — implemented per owner decision 2026-11-29; Rust seed rebuilt and verified, pure-Simple HIR guard implemented and unit-tested, full self-hosted rebuild verification pending.
**Found:** 2026-08-22, during the `cargo test` seed backlog triage
(`doc/08_tracking/test/seed_cargo_test_backlog_2026-08-21.md`, cluster 32).

## The defect that is real and undisputed

`TypeRegistry::register_named` / `update_named` let a user declaration named
`text` or `String` rebind `name_to_id["text"]` away from `TypeId::STRING`. Once
that happens a value annotated `-> text` is no longer `HirType::String`, the
`is_string` gate in `hir/lower/expr/mod.rs` goes false, and **every** built-in
string method (`rfind`, `is_empty`, `chars`, …) drops out of the static
string-method path into generic dynamic dispatch typed `ANY`.

That much is a genuine bug in its consequences. What is NOT settled is the fix.

## Why the obvious fix was reverted

The obvious fix — reserve the built-in type names, so a shadowing declaration
silently resolves to the built-in — was implemented, passed the full suite with
no fallout, **and was reverted anyway**, because it is a silent language-visible
semantic change and the documented precedent runs the other way:

- `.claude/rules/language.md:23` lists the reserved words. It is a short
  KEYWORD list (`gen`, `val`, `def`, `exists`, `actor`, `assert`, `join`,
  `pass_todo`, `pass_do_nothing`, `pass_dn`, `examples`, `and_then`, `pub`).
  **`text` and `String` are not on it, and no built-in TYPE name is.**
- `.claude/rules/language.md:26`, the `generator` entry, is the closest
  precedent and points the OPPOSITE way: a user-defined `fn generator(...)`
  **shadows** the interpreter's `generator(fn)` built-in "as of 2026-08-17", and
  that shadowing was landed as the FIX. See
  `doc/08_tracking/bug/generator_identifier_collides_with_builtin_construct_name_2026-08-11.md`.
- `doc/07_guide/quick_reference/syntax_quick_reference.md:11,45` documents the
  same short reserved-word list and nothing about built-in type names.
- No E-code for redeclaring a built-in exists anywhere in the tree.

So "built-ins win silently" would newly make a user `struct text` resolve to the
built-in, and a colliding `impl text: fn replace(...)` lose to `str.replace` —
with no diagnostic. That is a language decision, and this triage pass is not
where it should be made by side effect.

## Why the diagnostic route is also not obviously right

The natural alternative — make the collision an explicit error
(`cannot redeclare built-in type 'text'`) — cannot be adopted without deciding
the same question, because **the contract tests require the silent override
specifically.** The fixture of `text_rfind_uses_string_method_lowering` is:

```
struct text:
    data: i64

impl text:
    fn replace(old: text, new: text) -> text:
        return self

fn parent(path: text) -> i64:
    val normalized = path.replace("x", "/")
    return normalized.rfind("/")
```

That is a user `struct text` **with its own field**, and the test then asserts
`.rfind("/")` still takes the built-in static string path. An error-on-collision
compiler would reject this program outright and the test would still be red.

The three tests therefore encode a third position — "a `struct text` declaration
is an EXTENSION POINT on the built-in string, not a redefinition" — which is
neither of the two obvious rules and is written down nowhere.

## The three positions, for whoever decides

1. **User shadows built-in** (matches the `generator` precedent). The 3 tests
   below are then wrong and should be rewritten to not name their struct `text`.
2. **Redeclaration is an error** (needs a new E-code + spec). The 3 tests below
   are then wrong and their fixtures are illegal programs.
3. **`struct text:` extends the built-in** (what the tests assert today). Needs
   to be written into `.claude/rules/language.md` and the syntax quick
   reference, with the interaction rules spelled out: does a user
   `impl text: fn replace(...)` win over `str.replace`, or lose to it? What
   happens to the declared field `data: i64`?

## Left red on purpose

- `hir::lower::tests::expression_tests::text_rfind_uses_string_method_lowering`
- `hir::lower::tests::expression_tests::uppercase_string_is_empty_uses_string_method_lowering`
- `hir::lower::tests::expression_tests::impl_text_self_chars_index_remains_a_string_receiver`

They are red at `origin/main` and stay red. Nothing was weakened, skipped, or
`#[ignore]`d to hide them — leaving a test honestly red with a written reason is
the correct outcome when the fix requires a decision nobody has made.

The sibling MIR test `mir::lower::tests::branch_coverage::calls::text_rfind_does_not_resolve_to_trait_default`
keeps its original `"text.rfind"` expectation for the same reason: that
expectation is a consequence of today's shadowing behaviour, and it must move
only when the decision above is taken, not as a side effect of a test-triage
pass.



## Addendum 2026-11-11 — lane ne3: LIVE — language question still undecided

Traversed on work/p3-ne3-20261111 (origin/release/1.0.0 tip 93490a99c5d8).

- `.claude/rules/language.md` at this tip still lists only the short KEYWORD
  reserved-word list; no built-in TYPE name (`text`, `String`) has been added,
  and no entry records a decision on built-in type-name shadowing since this
  bug was filed. (`git log` on the file since 2026-08-22 shows only the
  unrelated nil/Option rules update.)
- The three deliberately-red contract tests are unchanged at this tip,
  including the position-3 fixture (`struct text:` with its own `data: i64`
  field plus `impl text: fn replace`, asserting `.rfind` still takes the
  built-in static string path) —
  `src/compiler_rust/compiler/src/hir/lower/tests/expression_tests.rs:421-443`.
- No E-code for redeclaring a built-in exists anywhere in the tree.
- Not runtime-reverified here: this lane is under a no-cargo/rustc grant, so
  the seed `cargo test` red state could not be re-executed; the source-level
  facts above are the evidence.

Verdict: nothing has moved. The decision among the three documented positions
still belongs to a language ruling, not a patch. Status stays OPEN.


---

## 2026-11-13 triage (live-P3 lane l1, work/live-p3-l1-20261113, base f790f7f266e)

**OPEN (confirmed)** — Language ruling still undecided; the three deliberately-red contract tests remain in `src/compiler_rust/compiler/src/hir/lower/tests/expression_tests.rs` (position-3 fixture intact, verified by record read at this base). No E-code for built-in redeclaration exists. Not closeable by a patch lane; decision among the three documented positions belongs to a language ruling.

## Triage 2026-11-13 (P3 tools lane)
No code change this lane; per the record header this is an undecided language
question (shadowing the built-in string type), not a compiler patch. Needs the
language-owner decision the record calls for.

---

## Resolution 2026-11-29 (owner decision 2026-11-29)

Owner decision 2026-11-29: declaring a user type (`struct`, `class`, `enum`, `trait`, `bitfield`, `mixin`, `actor`, or `type` alias) whose name is a built-in type name (derived from `TypeRegistry::new()` plus built-in semantic type names `unit`, `usize`, `isize`, `u128`, `i128`, `Option`, `Result`, `Dict`, `Self`) is a compile ERROR with a clear diagnostic in both front ends, with canonical stdlib exemptions for `Option` (`core/option.spl`), `Result` (`core/result.spl`), and `text` (`core/string_core.spl`).

### Changes implemented
- **Rust seed (`src/compiler_rust/compiler/src/hir/`):**
  - Added `TypeRegistry::is_builtin_type_name` in `type_registry.rs` derived from `TypeRegistry::new().name_to_id` plus `unit`, `usize`, `isize`, `u128`, `i128`, `Option`, `Result`, `Dict`, `Self`.
  - Added `LowerError::BuiltinTypeRedeclaration` (`SIMPLE_JIT_STRICT: cannot declare {kind} \`{name}\`: \`{name}\` is a built-in type name and cannot be shadowed`) in `error.rs`.
  - Added `Lowerer::check_not_builtin_type_name` and `Lowerer::validate_user_type_declarations` in `type_registration.rs` and wired them into `module_lowering/module_pass.rs` (`lower_module_with_return_types`, `lower_module_with_warnings`, `register_declarations_from_node`) and each `register_*` entry point, exempting `core/option.spl`, `core/result.spl`, and `core/string_core.spl`.
- **Pure-Simple compiler (`src/compiler/20.hir/`):**
  - Added `hir_is_builtin_type_name`, `hir_is_canonical_stdlib_builtin_definition`, `check_not_builtin_type_name`, and `validate_user_type_declarations_v1` in `src/compiler/20.hir/hir_lowering/_Items/module_declarations_bootstrap.spl`, invoked at the top of `lower_module` in `module_build.spl`.
- **Tree-wide cleanup & tests:**
  - Renamed existing violations: `trait Float` -> `trait SimdFloat` across `src/lib/*/simd/`, `pub struct Bool` -> `pub struct BoolVal` across `src/lib/*/ndarray/`, `src/lib/*/df/`, and scilib/df specs (preserving `DType.Bool`), removed redundant local `enum Result` placeholders in `src/compiler/30.types/const_key_validator.spl` and `src/compiler_rust/lib/std/src/spec/mode_runner.spl`, updated `src/type/simple_lang/Bool.spl`, and updated test fixtures (`seed_parity_scalar_type_names_spec.spl`, `enum_owner_full_closure_shapes_spec.spl`, `erased_receiver_index_of.spl`, `user_option_enum_match/main.spl`, `native_match_enum_payload/*.spl`, `type_aliases_spec.spl`, `generics_spec.spl`, `struct_defaults_system_spec.spl`, `direct_elf_spec.spl`).
  - Updated the 3 affected Rust tests (`hir::lower::tests::expression_tests`, `mir::lower::tests::branch_coverage::calls`) and added Rust + `.spl` regression tests (`test/01_unit/compiler/hir/builtin_type_name_shadowing_spec.spl`).

### Verification status
- Status is `fix-implemented-verification-pending` because full self-hosted stage rebuild/verification is pending outside this Rust-seed lane.



## 2026-11-30 p3-y3 lane — already implemented on tip; verified, status unchanged

- The fix is on `origin/release/1.0.0` as `13a4f428ae7` (an ancestor of the release tip and
  of seed rev `066151ee17e`).
- Seed check: `C:/dev/keep/seeds/simple-local-20261130-argonce2.exe` (seed rev `066151ee17e`)
  `run` of a fixture with `struct text:` prints
  `cannot declare struct `text`: `text` is a built-in type name and cannot be shadowed` and
  exits rc=1, both with and without `fn main`. The older seed `simple-local-20261127l.exe`
  (rev `027acbc9a06`, which predates the fix) still accepts the fixture and prints `ran`.
- Pure-Simple check: `simple-local-20261127l.exe test test/01_unit/compiler/hir/builtin_type_name_shadowing_spec.spl`
  gives `3 total, 3 passed, 0 failed`. The spec runs the pure-Simple HIR lowering from source.
- Status stays `fix-implemented-verification-pending`. No deployed self-hosted compiler has
  been rebuilt with the pure-Simple guard, and there is only one spec, so the close-evidence
  gate cannot be met.
