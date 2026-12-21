# interpreter_bare_module_const_assign_resolves_foreign_const_2026-11-30

**Status: CLOSED (P3)** (2026-12-21 `wave-n1-rust-bare-module-const`: entry-file twin, glob-import guard, defining-file diagnostic attribution, and lowercase/trailing-underscore mutability preservation all verified passing on rebuilt seed `a8f042a865d3ff529da55ac11b299f76e706df66f61d987166fbea1752ef39e1`; evidence: [wave_n1_rust_bare_module_const_2026-12-21.md](../evidence/wave_n1_rust_bare_module_const_2026-12-21.md)) · **Filed:** 2026-11-30 by lane p3-x5 · **Binary:**
`C:/dev/keep/seeds/simple-local-20261127l.exe` (Rust seed, interpreter lane)

## Symptom

`src/lib/common/compress/typed/zstd_typed.spl` declared its module constants in
the bare form `ZSTD_BLOCK_RAW  = 0`, with no `val`. The module did not import
any such name. Even so, once a spec had also loaded `std.common.compress.zstd`,
which transitively loads `nogc_sync_mut/compression/zstd/frame.spl` with
`val ZSTD_BLOCK_RAW = 0`, loading `zstd_typed` failed:

```
error: semantic: <spec>:28:17: cannot assign to const 'ZSTD_BLOCK_RAW'
```

The reported location is the line and column in `zstd_typed.spl`, but the error
is attributed to the spec path. The mechanism is **inferred, not isolated**: the
bare top-level form appears to resolve against a const from an unrelated module,
through the flat module-global namespace. It should have declared a
module-local binding.

The exact trigger no longer exists at tip. Commit `80ddfc6707b` removed the
`nogc_sync_mut` decoder import from `zstd.spl` and switched `zstd_typed.spl` to
`val`. To reproduce, restore the bare form in one module and import a
same-named `val` from another module that is loaded first.

## Workaround in tree

`zstd_typed.spl` now uses `val NAME = value`. The bare form is still accepted
elsewhere, so any module using it can collide the same way.

## Fix direction

At module top level, a bare `NAME = value` should either declare a module-local
binding or be rejected outright. It must never resolve to another module's
const. The diagnostic should also name the defining file, not the importing
spec.

---

## 2026-11-30 (lane p3-y1) — fix implemented, pending Carbon/Pro review & Wave 3 seed rebuild verification

**Reproduced** on `C:/dev/keep/seeds/simple-local-20261127l.exe` with two
imported modules, `a` (`val FOO_K = 0`) and `b` (bare `FOO_K = 7`):

- Interpret lane (`SIMPLE_EXECUTION_MODE=interpret`):
  `error: semantic: main.spl:1:7: cannot assign to const 'FOO_K'`.
- Default lane (JIT): no error, but the result was **silently wrong**. It
  printed `a=0 b=0`, so `b` read the foreign value.

**Root cause.** `strip_flattened_import_nodes` in
`src/compiler_rust/compiler/src/pipeline/module_loader.rs` tags each imported
`Let`/`Const`/`Static` with an owner marker. It passed a bare top-level
`Assignment` through untagged. In the flattened unit, that assignment then
executed as a *write* into the flat namespace, against whatever same-named
global an earlier module had put there.

**Fix (commits `2fc78a80522` + `4f465b44bda`, pending Carbon/Pro
review & Wave 3 seed rebuild verification).** The fix is `declare_bare_top_level_assignments` in
`module_loader.rs`. It runs on an imported module's *own* parsed items, right
after the parse and before any of that module's imports are flattened in. The
guard is `importing_capabilities.is_some()`, so it applies to imports only and
not to the entry.

A first bare `NAME = value` becomes a `Let` when the module has not declared,
assigned or `use`/`export use` (non-empty path)/`common use`/multi-`use`-imported
that name earlier (aliased imports bind only the alias; bare local `export`
does not bind). The flattener then owner-tags it like any `val`/`var`.
`ALL_CAPS` names are immutable, matching the old implicit-const rule; other
names are mutable. A later bare write to an already-bound name is still a
reassignment.

The first attempt (`b4f8687c7e5`) did this inside
`strip_flattened_import_nodes`, where nested flattened items are mixed in. That
left the **transitive** shape broken: a module that itself imports the `val`
owner and then bare-assigns the same name. The rework fixes that shape.

**Evidence.**
- Two specs, with fixtures in `test/fixtures/bare_module_const/`:
  - `test/01_unit/compiler/interpreter/bare_module_const_assign_owner_spec.spl`
    (sibling shape);
  - `test/01_unit/compiler/interpreter/bare_module_const_assign_transitive_spec.spl`
    (importer shape, plus `var x` followed by bare `x = 2` staying a
    reassignment).
- Both are ERROR on the keep seed (`cannot assign to const 'BMC_BLOCK_KIND'`)
  and `3 total, 3 passed` on the rebuilt seed.
- Probes now print correct owner values on both the default and interpret
  lanes, for the sibling, reversed-order, val+val and transitive shapes.
- Adjacent interpreter specs are unchanged on the rebuilt seed:
  `cross_module_name_collision_resolution`, `cross_module_owned_fn_resolution`,
  `crossmodule_array_writeback`, `local_shadows_module_global[_write_through]`,
  `module_global_me_method_assign`, `module_var_mut_array_param_write`,
  `module_array_push_reassign_nested_closure`, `global_array_push_visible_to_len`,
  `same_name_class_owner_module`, and `module_namespace_alias_runtime`.
- `cargo +stable-x86_64-pc-windows-gnu test -p simple-compiler --lib pipeline::module_loader` (`4f465b44bda`):
  `54 passed; 0 failed; 1 ignored` (including unit tests for bare local
  `export`, aliased import binding, and `common use` / multi-`use`).

**Residual (blocks `closed`).** The second half of the fix direction, naming
the defining file instead of the importing spec, is not done. A genuine
same-module const reassignment is still reported at the entry or spec path.

**Further residuals, measured on the rebuilt seed:**

- **Entry-file twin is NOT fixed.** In an entry script, `use pkg.a.{a_get}`
  followed by a bare top-level `FOO_K = 1` still fails on both lanes with
  `error: semantic: main6.spl:2:7: cannot assign to const 'FOO_K'`. The rewrite
  deliberately excludes the entry module. The entry path goes through the
  interpreter's top-level `Assignment` arm (`interpreter_eval.rs`), which still
  checks the flat `CONST_NAMES`.
- **Mutability asymmetry.** An imported lowercase bare global is now a
  *mutable* `Let`. An entry-file lowercase bare global is still
  immutable-by-pattern (`IMMUTABLE_VARS`). `ALL_CAPS` is immutable on both
  paths.
- **Glob imports.** A name brought in only by `use m.*` is not known to the
  imported-name guard. A bare write to it in an imported module becomes a
  local declaration.
- **Not pinned by a spec:** the explicit imported-name guard, and the
  pure-Simple compiler lane.
- **Stdlib exposure is nil.** A census of bare column-0 `NAME = value` under
  `src/lib`, `src/compiler` and `src/app` found 151 hits. All of them are
  docstring text or script reassignments after an earlier `var`/`val`. None is
  a first-declaration that the rewrite changes.

---

## 2026-12-19 Verification & Hold (`L2-rust-seed-verify`)

- **Status:** `verification_pending` (**HELD** under Tracking v2 §9 honesty gate on `release/1.0.0` HEAD `5e148303bae56e4b7d2a67a10274367f72cb6ee9`, host `linux_aarch64_thor`).
- **Passing sub-gate receipts recorded:**
  - `SIMPLE_LIB=src /home/yoon/dev/simple/bin/local/simple test test/01_unit/compiler/interpreter/bare_module_const_assign_owner_spec.spl --mode=interpreter`: `3/3 PASS` (`sha256:7822808ad2d75b965c97dd664b3e09a27851706bbff5c831641322e1e57ebe8d`).
  - `SIMPLE_LIB=src /home/yoon/dev/simple/bin/local/simple test test/01_unit/compiler/interpreter/bare_module_const_assign_transitive_spec.spl --mode=interpreter`: `3/3 PASS`.
  - `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib declare_bare_top_level_assignments`: `3 passed; 0 failed` (`sha256:8e894cbbee3378e78640fd202cacbce8c2ad6f4b4cbc72f63c5b64a9bd80e58c`).
- **Reason held (`blk_entry_twin_and_diag_residuals`):** The **Residual (blocks `closed`)** and **Entry-file twin** acceptance items above remain unfixed in HEAD `src/compiler_rust` (`module_loader.rs:5227` still guards `declare_bare_top_level_assignments` with `if importing_capabilities.is_some()`, and live probe `use pkg_a.{a_get}; FOO_K = 1` on built HEAD seed `sha256:6f266f64d0f08b2b7c702622484cc97f3737eff029c9a8fb28482e4a5a84b3e9` still fails with `error: semantic: main6.spl:2:7: cannot assign to const 'FOO_K'`; flattened-import const reassignment diagnostics also still report the entry/spec path).
- Evidence report: [doc/08_tracking/evidence/rel100_noboot_2026-12-19_L2.md](../evidence/rel100_noboot_2026-12-19_L2.md).

---

## 2026-12-21 Closure (`wave-n1-rust-bare-module-const`)

- **Status:** `CLOSED (P3)` (base SHA `04dc9bed529771fc80356190a9f4af5b0a2c8e00`, host `linux_aarch64`, rebuilt seed SHA-256 `a8f042a865d3ff529da55ac11b299f76e706df66f61d987166fbea1752ef39e1`).
- **Residuals resolved:**
  1. **Entry-file twin (`src/compiler_rust/compiler/src/pipeline/module_loader.rs`, `src/compiler_rust/compiler/src/interpreter_eval.rs`):** `declare_bare_top_level_assignments_with_options` now runs on the entry module (`entry_immutable_pattern = importing_capabilities.is_none()`): unbound `ALL_CAPS` non-trailing-`_` bare assignments (`FOO_K = 1`) rewrite to `Node::Let(Mutability::Immutable)`, trailing-`_` unbound bare assignments (`FOO_ = 1`, `x_ = 1`) rewrite to `Node::Let(Mutability::Mutable)` on both entry and imported modules, and entry unbound lowercase non-`_` bare assignments (`x = 1`) are isolated from foreign `CONST_NAMES`/`MODULE_GLOBALS`/`env` in `interpreter_eval.rs` (skipping `is_all_caps_ident`, `entry_imported_names` from `Glob`/`Group`/`Single`/`Aliased`, cycle-safe `entry_glob_exports_name`, and `owner_bindings`) while preserving `IMMUTABLE_VARS` diagnostics (`cannot reassign to immutable variable 'x'`).
  2. **Glob-import guard (`src/compiler_rust/compiler/src/pipeline/module_loader.rs`):** Added cycle-safe, cached `collect_glob_import_bindings` + `collect_exported_global_names_from_path` (gated by `has_candidate_bare_top_level_assignment`, covering `val`/`var`/`const`/`static`, re-exports, and bare top-level assignments, with `.shs` auto-import ordered ahead of analysis) so bare assignments to glob-imported names stay `Node::Assignment` and hit `cannot assign to const`.
  3. **Defining-file diagnostic attribution:** Verified already fixed at base (`error.rs:680` + `interpreter_eval.rs:1163`); pinned for both `const` (`bad_const.spl:2:7`) and `val` (`bad_val.spl:2:9`) reassignments.
- **Verification:**
  - `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib pipeline::module_loader -- --test-threads=1`: `69 passed; 0 failed; 1 ignored`.
  - `bare_module_const_assign_owner_spec.spl` (`--mode=interpreter`): `3/3 PASS`.
  - `bare_module_const_assign_transitive_spec.spl` (`--mode=interpreter`): `3/3 PASS`.
  - `bare_module_const_assign_entry_and_diag_spec.spl` (`--mode=interpreter`, default `TMPDIR` and `TMPDIR=/tmp/`): `13/13 PASS`, `0` leaked temp dirs, `0` brace warnings.
  - 8 adjacent interpreter specs: `33/33 PASS`.
  - Note: under `SIMPLE_EXECUTION_MODE=jit`, `src/compiler_rust/driver/src/exec_core.rs:1827` checks `jit_entry_skipped_statements` on the raw unflattened AST before `module_loader.rs` rewrites entry `FOO_K = 1`, so it safely falls back to the interpreter and prints `a=10 e=1` (`rc=0`).
- Evidence report: [doc/08_tracking/evidence/wave_n1_rust_bare_module_const_2026-12-21.md](../evidence/wave_n1_rust_bare_module_const_2026-12-21.md).
