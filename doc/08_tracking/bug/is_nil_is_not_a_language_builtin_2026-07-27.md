# BUG: `is_nil` is not a language builtin — it fails on every ordinary receiver, differently per engine

- **Filed:** 2026-07-27
- **Lane:** NILQ (investigating lane SPECFIX finding "F1")
- **Severity:** Medium (no silent wrong answer; but the JIT failure is a
  *runtime* error that only fires when the line executes)
- **Status:** closed — 2026-12-22 ARM64 Linux (`linux_aarch64`, base `546a664941f03ce053d3bd8c80c6648b4f3c389c`, rebuilt seed `sha256:a1bdaff55dfc99639c004d171650cb3dbf9d8f0d8eb0f136c97587cbbdc1e4cd`); Stage-2 LLVM verified (`3de75f02069`), Rust seed JIT/interpreter dead-branch parity verified, 6 writable non-user `.is_nil()` files migrated (frozen `simple-os` spec left for upstream repo).

## Reported as

Lane SPECFIX reported `is_nil` as "unresolvable on `Option::None` and on struct
values", and hypothesised the same under-populated nested-call dispatcher family
as the matcher-shape bug.

## Actual finding — it is not a dispatcher gap

`is_nil` is unresolvable on **every** receiver type, on **both** engines. It was
never a language-level operator. Isolated one-receiver-per-file repros
(`build/nilq_probe/isnil_*.spl` — each is its own file because an unresolved
method aborts the whole compilation unit):

| receiver | JIT error | interpreter error |
|---|---|---|
| bare `i64` `0` | `Function 'i64.is_nil' not found` | semantic: method not found |
| bare `i64` `5` | `Function 'i64.is_nil' not found` | semantic: method not found |
| `Option<i64>` `Some(0)` | `Function 'is_nil' not found` | semantic: method not found |
| `Option<i64>` `None` | `Function 'is_nil' not found` | ``method `is_nil` not found on type `enum` (receiver value: Option::None)`` |
| `Option<Pt>` `Some` | `Function 'Pt.is_nil' not found` | semantic: method not found |
| `Option<Pt>` `None` | `Function 'Pt.is_nil' not found` | semantic: method not found |
| struct value `Pt` | `Function 'Pt.is_nil' not found` | semantic: method not found |
| bare `text` `""` | `Function 'str.is_nil' not found` | semantic: method not found |
| `[i64]` `[]` | `Function 'Array.is_nil' not found` | semantic: method not found |

**9 of 9 receivers fail on both engines.** There is no receiver for which
`is_nil` resolves. So this is not "an under-populated dispatcher" — there is
nothing to populate.

`grep -rn "fn is_nil" src/ --include=*.spl` shows every definition is a method
on a *specific user type* — the compiler/interpreter `Value`-like types
(`src/app/interpreter/core/value.spl`, `src/compiler/70.backend/backend_types.spl`,
`src/lib/*/runtime_value.spl`, `src/lib/*/runtime/value.spl`). All 26 in-tree
`.is_nil()` call sites are on those receivers, where it resolves correctly.

## Why it still deserves a bug

1. **It looks like a builtin and reads like one.** `.claude/rules/language.md`
   says "`?` is operator only — use `.?` over `is_*` predicates", which implies
   `is_*` predicates exist to be replaced.
2. **The two engines disagree on the failure *class*.** The interpreter rejects
   it as a **semantic/compile-time** error. The JIT defers it to a **runtime**
   error, so a `.is_nil()` on a cold path ships and only detonates when reached.
   A missing method should fail at the same phase on both engines.
3. **The JIT error text leaks the internal representation** — `str`, `Array`,
   and a bare `is_nil` with no receiver type for `Option` — rather than naming
   the source-level type.

## Recommendation

Either (a) implement `is_nil()` as a real builtin with the presence semantics
already specified for `.?`, or (b) reject it at compile time on both engines
with a diagnostic pointing at `== nil`. Do **not** paper over it in a
dispatcher. **Fix belongs in the compiler tree (`src/compiler/**`) — not
patched by this lane** (several lanes are live there).

## Correct idiom to use meanwhile

`== nil` / `!= nil` — verified 15/15 correct and mutually consistent on **both**
engines including `Option<struct>` (`build/nilq_probe/tt_cmp.spl`).

---

## DECISION (2026-07-28, lane MATCHER): (b) — do NOT make `is_nil` a builtin

`is_nil` stays a **user-type method name**. Spec call sites that reach for it on
an ordinary value must use `== nil` / `!= nil`, or `expect(x).to_be_nil()` /
`.to_not_be_nil()`. Resolution: **WONTFIX for (a); the remaining open work is the
diagnostic, below.**

### Reasoning

1. **A universal `is_nil` builtin would silently break the 26 existing correct
   call sites.** In `interpreter_helpers/method_dispatch.rs::call_method_on_value`
   the built-in receiver-type arms are matched **first** (lines ~45-618); user
   `impl` methods are only consulted afterwards (line 619 `// Custom class
   methods`, and `_impl_methods.get(class)` at 639 / `.get(enum_name)` at 664).
   So a universal `is_nil` arm would **shadow** every user `fn is_nil` — the
   compiler/interpreter `Value` types in `src/app/interpreter/core/value.spl`,
   `src/compiler/70.backend/backend_types.spl`, `src/lib/*/runtime_value.spl`,
   `src/lib/*/runtime/value.spl`. On those receivers `is_nil` means "is this
   `Value` the `Nil` **variant**", which is a completely different question from
   "is this runtime value absent". A builtin would answer the second question
   (always `false`, since a `Value` object is a present struct) while the code
   reads as asking the first. That converts 26 currently-correct call sites into
   **silent wrong answers** — strictly worse than today's loud failure.
2. **Two correct spellings already exist and are verified.** `== nil` is 15/15 on
   both engines (NILQ). `expect(x).to_be_nil()` / `.to_be_none()` /
   `.to_not_be_nil()` already exist in
   `src/compiler_rust/compiler/src/interpreter_method/mod.rs:404,587` and route
   through `Value::is_nil_like()`, so they accept both nil representations. Since
   2026-07-28 `assert_nil` / `assert_not_nil` do too (see below). Adding a third
   universal spelling is over-engineering with no new expressive power.
3. **Today's failure mode is loud, not silent.** Both engines reject `is_nil`;
   nothing ships a wrong result. The cost of NOT implementing it is a
   confusing error message, which is cheap to fix (item below).

### Production fallout found while applying the decision — OPEN, needs an owner

Sweeping for `.is_nil()` on non-user receivers turned up **one production call
site**, and it means the function it guards has never worked:

```
src/os/kernel/log/markers.spl:245
    fn validate(raw: text) -> Result<(), text>:
        val spec = find_spec(raw)
        if spec.is_nil():                      # <-- unresolvable; find_spec returns an Option
            return Result.err("unknown marker: " + raw)
        Result.ok(())
```

`markers.validate()` is what the SimpleOS serial-marker test harness uses to
assert that no unknown markers slip through. Calling it raises
``semantic: method `is_nil` not found on type `enum` (receiver value:
Option::None)`` on the interpreter (and would be a *runtime* error on the JIT),
so the harness's unknown-marker gate cannot run at all. Reproduce with
`test/01_unit/os/kernel/logging/marker_wire_format_spec.spl` → describe
"validate() rejects level-prefixed markers", 2 examples, both red on this.

Fix is one line — `if spec == nil:`. **Lane MATCHER did not apply it**: its
charter explicitly excludes `src/os/**`. Needs an owner with that path.

(Every other in-tree `.is_nil()` — `src/lib/*/runtime_value.spl:84,219,355,374`
and the `test/01_unit/runtime/runtime_value_test.spl` /
`test/03_system/compiler/mir_types_spec.spl` sites — is on a user `Value`-like
receiver and is correct. This was the only false one.)

### Still open (NOT fixed by this decision) — item 2 of "Why it still deserves a bug"

The **failure phase** still differs per engine: the interpreter rejects `is_nil`
as a semantic/compile-time error, the JIT defers it to a runtime error, so a
`.is_nil()` on a cold path ships and only detonates when reached. Also the JIT
error text leaks internal type spellings (`str`, `Array`, bare `is_nil`).
Desired: reject unresolved methods at the same phase on both engines, and for
the specific name `is_nil` emit a diagnostic pointing at `== nil`. That fix
belongs in `src/compiler/**` (several lanes live there) and is **out of scope for
lane MATCHER**, whose owned paths are `interpreter_method/**` /
`interpreter_helpers/**`. Left open under this bug ID.

---

## Verification 2026-11-25 (P2 ledger sweep, Windows worktree)

The one production fallout named above is FIXED in source:
`src/os/kernel/log/markers.spl` `validate()` no longer calls `spec.is_nil()`;
it now reads `if not spec.?:` (commit `44bce8446db`, 2026-11-06). Executed
probe on the pinned tracked binary (`SIMPLE_LIB=src bin/simple.exe run`,
interpreter fallback after JIT demotion):

```
validate("no such marker at all") -> Err("unknown marker: no such marker at all")
validate("[BOOT] entry")          -> Ok(())
```

i.e. the unknown-marker gate now executes instead of raising
``method `is_nil` not found on type `enum` ``. Stated limit:
`test/01_unit/os/kernel/logging/marker_wire_format_spec.spl` itself could not
be run at this HEAD — the pinned seed rejects `@representation_boundary` in
the test runner, so every `bin/simple.exe test` invocation fails before any
example runs; the probe above is the execution evidence.

STILL OPEN, unchanged: the per-engine failure-phase parity for unresolved
methods and the `is_nil`-specific diagnostic pointing at `== nil`
(`src/compiler/**` + Rust seed). That is a compiler-owner decision, not a
bounded fix; no source change made by this sweep.

## Pure-Simple Compiler Diagnostic & 70.backend Audit (2026-11-28, Lane C)

- **Decision (b) implemented in Pure-Simple semantics:** Added `unresolved_method_diagnostic_v1` and `unresolved_method_unknown_receiver_diagnostic_v1` in `src/compiler/35.semantics/resolve_strategies.spl` (re-exported from `src/compiler/35.semantics/__init__.spl`) and wired them into `MethodResolver.resolve_method`. When `.is_nil()` fails to resolve on any ordinary receiver (`i64`, `text`, `[T]`, `T?`, struct without `is_nil`, or unknown receiver), `MethodResolver` emits a compile-time error with source-level type spellings (`text`, `[i64]`, `i64?`, struct name) pointing callers at `== nil` or `.?`, while preserving all user-defined `Value.is_nil()` instance methods.
- **`src/compiler/70.backend/` audit:** Verified `src/compiler/70.backend/backend_types.spl` has 0 `.is_nil()` calls (`Value.is_nil()` lives in `src/compiler/00.common/runtime_value_v1.spl`), and remaining `is_nil` identifiers in `70.backend/` are legitimate `rt_value_is_nil` / `value_is_nil` FFI helpers (`sffi_minimal.spl`, `cranelift_codegen_adapter.spl`).
- **Verification:** `test/01_unit/compiler/semantics/is_nil_method_diagnostic_spec.spl` (5/5 PASS).
- **Remaining:** Rust seed JIT failure-phase parity (`src/compiler_rust/`) is outside Lane C scope; status updated to `wait-verify`.

## Verification 2026-12-08 (ARM64 Linux, goal-a2-v4)

- `test/01_unit/compiler/semantics/is_nil_method_diagnostic_spec.spl`: `5/5` PASS (`RC=0`) via `bin/local/simple --mode=interpreter`.
- `test/01_unit/os/kernel/logging/marker_wire_format_spec.spl`: `8/8` PASS (`RC=0`) via `bin/local/simple --mode=interpreter`.
- Dead-branch probe (`if false: print x.is_nil()`) still prints `OK` under `bin/local/simple run` in both `jit` and `interpreter` modes; Rust seed JIT failure-phase parity in `src/compiler_rust/` remains pending.

## Verification 2026-12-17 (ARM64 Linux `linux_aarch64`, `3de75f02069`)

- Stage-2 ARM64 LLVM (`native-build --backend llvm`): both dead-branch (`if false: val x: i64? = nil; print x.is_nil()`) and live `.is_nil()` fail at compile time (`BUILD_RC=1`) with diagnostic `unresolved method call: is_nil ('is_nil' is not a language builtin; use '== nil' or '.?' instead)`, while user-defined `MyBox.is_nil()` builds and runs (`USER_IS_NIL_OK`, `RUN_RC=0`).
- `simple-seed-tip test --no-session-daemon --mode=interpreter`: `is_nil_method_diagnostic_spec.spl` (5/5 PASS), `is_nil_mir_rejection_spec.spl` (3/3 PASS), `marker_wire_format_spec.spl` (8/8 PASS).
- Held at `verification_pending`: `simple-seed-tip run --mode=interpreter` and `--mode=jit` still execute the dead-branch probe and print `DEAD_REACHED` (`RC=0`); Rust seed parity requires Cargo changes in `src/compiler_rust/`.

## Verification 2026-12-22 (Wave Q1, `linux_aarch64`, `Q_BASE=6cf648788ca05b658d01734fd5a251a34648fc90`)

- **Grep audit for `.is_nil()`:** active non-user call sites remain outside Wave Q1 owned files:
  - `src/compiler_rust/lib/std/src/fs/mod.spl:103,189` (`result.unwrap().is_nil()`)
  - `src/compiler_rust/lib/std/src/lms/sys.spl:26` (`result.is_nil()` on `Any` from `_rt_env_get`)
  - `src/compiler_rust/lib/std/src/mcp/multi_lang/__init__.spl:664` (`result.is_nil()` on `Any` from `_rt_file_read_text`)
  - `src/compiler_rust/lib/std/src/tooling/core/dependency_fetch.spl:39` (`entries.is_nil()` on `_rt_dir_list`)
  - `src/os/kernel/loader/test/clang_filesystem_pipeline_owner_v1_spec.spl:142` (`Option<T>.is_nil()`)
  - `test/01_unit/os/kernel/loader/elf64_spec.spl:70,77` (`Elf64Header?.is_nil()`; currently fails 2/4 on `Option::None.is_nil()`)
  - `test/01_unit/os/kernel/loader/smf_spec.spl:162` (`SmfHeader?.is_nil()`)
  - `test/01_unit/os/simpleos_board_hardening_spec.spl:54` (`SimpleOsProtectionMode?.is_nil()`)
- **Fresh frozen base seed results (`sha256:b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5`):**
  - `test/01_unit/compiler/semantics/is_nil_method_diagnostic_spec.spl` (`--mode=interpreter`): **5/5 PASS** (2824ms)
  - `test/01_unit/compiler/50.mir/is_nil_mir_rejection_spec.spl` (`--mode=interpreter`): **3/3 PASS** (8381ms)
  - Dead-branch probe (`if false: val x: i64? = nil; print x.is_nil()`): `DEAD_REACHED`, `RC=0` in both `jit` and `interpreter`
  - Live `nil.is_nil()`: JIT `Runtime error: Function 'is_nil' not found` (`RC=0`); interpreter prints `true` (`RC=0`)
  - Live `i64.is_nil()`: JIT `Runtime error: Function 'i64.is_nil' not found` (`RC=0`); interpreter `error: semantic: method 'is_nil' not found on type 'i64' (receiver value: 0)` (`RC=0`)
  - User-defined `MyBox.is_nil()`: `USER_IS_NIL_OK` in both `jit` and `interpreter`
- **Decision:** No Rust source edits made; removing `interpreter_method/mod.rs:2084` and `interpreter_helpers/method_dispatch.rs:1221` would break callers and the Rust seed lacks a dead-branch static method validator free of false positives on erased `Any` vs user `Value`/`TypeId`/`HirLiteral`/`RuntimeValue.is_nil()`. Held `verification_pending`.

## Closure 2026-12-22 (Lane 4 `t7-is-nil-seed-parity`, `linux_aarch64`, base `546a664941f03ce053d3bd8c80c6648b4f3c389c`)

- **Rust seed parity fix** (rebuilt seed `sha256:a1bdaff55dfc99639c004d171650cb3dbf9d8f0d8eb0f136c97587cbbdc1e4cd`):
  - Shared `IS_NIL_BUILTIN_DIAGNOSTIC` / `is_nil_method_error_message` in `src/compiler_rust/compiler/src/hir/lower/error.rs` (re-exported from `hir/lower/mod.rs`).
  - HIR lowering guard `validate_is_nil_method_receiver` in `src/compiler_rust/compiler/src/hir/lower/expr/mod.rs` emits `error[E1003]` (non-demoted by `exec_core.rs`) for live and dead-branch `.is_nil()` on non-user receivers while preserving user-defined `fn is_nil()` methods.
  - AST pre-check `check_is_nil_method_call` in `src/compiler_rust/compiler/src/hir/lower/option_pattern_shape_diag.rs` catches dead-branch and untyped `.is_nil()` in interpreter mode while allowing user-defined `fn is_nil()` methods.
  - Removed `"is_nil"` (keeping `"is_none"` and `"is_null"`) from `Value::Nil` fallback arms in `interpreter_method/mod.rs:2084` and `interpreter_helpers/method_dispatch.rs:1221`, emitting the matching diagnostic on fallback.
- **Migrated 6 writable non-user `.is_nil()` files (7 lines):**
  - `src/compiler_rust/lib/std/src/lms/sys.spl:26`, `src/compiler_rust/lib/std/src/tooling/core/dependency_fetch.spl:39`, `src/compiler_rust/lib/std/src/mcp/multi_lang/__init__.spl:664` (`not x.?`, avoiding `nil` outside `unsafe`)
  - `test/01_unit/os/simpleos_board_hardening_spec.spl:54`, `test/01_unit/os/kernel/loader/smf_spec.spl:162`, `test/01_unit/os/kernel/loader/elf64_spec.spl:70,77` (`== nil`)
  - Left frozen `phase1_frozen` `simple-os` file `src/os/kernel/loader/test/clang_filesystem_pipeline_owner_v1_spec.spl:142` untouched for upstream `https://github.com/ormastes/simple-os` (its subject file already fails parse on reserved keyword `actor` at `clang_filesystem_pipeline_owner_v1.spl:298`).
  - (`fs/mod.spl`, `hir/eval.spl`, `runtime_value.spl`, `hir_types_spec.spl`, `mir_types_spec.spl` are all user-defined `RuntimeValue`/`Value`/`TypeId`/`HirLiteral`/`MirLiteral.is_nil()` methods.)
- **Verification:**
  - Rust unit tests: `34/34` PASS (`hir::lower::tests::option_non_option_tests` + `interpreter_method`).
  - Rebuilt seed probes: `dead_branch.spl` and `dead_branch_main.spl` exit `RC=1` with `error[E1003]` and `'is_nil' is not a language builtin; use '== nil' or '.?' instead` in both `--mode=jit` and `--mode=interpreter`; `user_is_nil.spl` prints `USER_IS_NIL_OK` (`RC=0`) in both modes.
  - Specs (`MC/DC absent` on seed interpreter): `is_nil_method_diagnostic_spec.spl` `5/5`, `is_nil_mir_rejection_spec.spl` `3/3`, `marker_wire_format_spec.spl` `8/8`, `elf64_spec.spl` `4/4` (was `2/4`), `smf_spec.spl` `18/18`, `hir_types_spec.spl` `96/96`, `mir_types_spec.spl` `44/44` PASS.
  - Unrelated pre-existing failures observed: `simpleos_board_hardening_spec.spl` `3/4` (serial marker contract test; edited example passed), `clang_filesystem_pipeline_owner_v1_spec.spl` `0/1` (parse error: reserved keyword `actor` in `src/os/kernel/loader/clang_filesystem_pipeline_owner_v1.spl:298`).
- **Status:** `closed`.
