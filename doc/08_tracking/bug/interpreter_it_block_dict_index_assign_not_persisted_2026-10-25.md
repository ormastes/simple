# Interpreter: `dict[key] = v` inside an `it` block does not persist into a module-level `Dict`

**Status:** CLOSED (2026-12-16, VP Wave B) — Verified on deployed canonical seed `380c1296513a66266a61d2ea6f57e28aea4a4a12` (`it_block_dict_index_assign_persists_spec.spl` 3/3 PASS, `global_dataset_spec.spl` 10/10 PASS, `cargo test` 31/31 + 16/16 PASS)
**Filed:** 2026-10-25 (found while landing BSM P5, PR #4804)
**Severity:** P3 — silent wrong result in test code; a helper-function workaround exists.
**Binary:** deployed `bin/simple` = Rust seed (seed WARNING banner), Windows 11.

## Symptom

In `test/01_unit/lib/mem/global_dataset_spec.spl`, a module-level
`var _rc: Dict<text, i64> = {}` written directly from an `it` block body:

```simple
it "pins an entry":
    _rc["k"] = 2          # not visible to the fake RcPort afterwards
```

was not observed by a module-level function reading `_rc["k"]` later in the
same test. Routing the write through a module-level helper persists it:

```simple
fn _set_rc(key: text, value: i64):
    _rc[key] = value
it "pins an entry":
    _set_rc("k", 2)       # visible
```

Colon-blocks are scopes, not closures (owner ruling 2026-09-27,
`.claude/rules/language.md`), so an `it` body may assign an enclosing `var`;
plain `var x = ...` reassignment in `it` bodies works. The failing form is
specifically the **index-assignment** `dict[key] = v` on a module-level dict
from inside the colon block.

## Where to look

Seed interpreter index-assignment path for `Expr::Index` targets when the base
is a module global reached from a `MoveMode::ColonBlock` body — likely the
write lands on a copied dict handle rather than the global slot (compare with
the helper-function path, which resolves the global directly).

## Workaround in tree

`test/01_unit/lib/mem/global_dataset_spec.spl` uses the `_set_rc` helper.
Do NOT normalise this pattern elsewhere; fix the interpreter or reproduce with
a 5-line spec and attach it here.

## Not verified

Whether the pure-Simple interpreter and native codegen share the defect (only
the Rust seed was run), and whether array index-assignment (`arr[i] = v`) is
affected.

---

## Lane p3c addendum 2026-12-06 — still LIVE, broader than filed; BLOCKED on Rust seed

Re-verified on `origin/release/1.0.0` (`fe9d5e01b9c`) with seed
`simple-local-20261202-carbon.exe`, using this 5-line-class repro (kept out of
the tree so it does not add an untagged red; add it as the reproducer when the
seed fix lands):

```simple
use std.spec
var _it_dict: Dict<text, i64> = {}
var _it_arr: [i64] = [0, 0, 0]
fn _it_dict_read(k: text) -> i64:
    _it_dict.get(k) ?? -1
fn _it_arr_read(i: i64) -> i64:
    _it_arr[i]
describe "it-block index assignment into module-level containers":
    it "persists dict[key] = v written directly in the it body":
        _it_dict["k"] = 2
        expect(_it_dict_read("k")).to_equal(2)
    it "persists arr[i] = v written directly in the it body":
        _it_arr[1] = 7
        expect(_it_arr_read(1)).to_equal(7)
```

Verdict: `outcome=ERROR executed=2 passed=0 failed=2` — `expected -1 to equal 2`
and `expected 0 to equal 7`. So **array index-assignment is affected too**
(answers the "Not verified" question).

Where: the plain-assignment index path in
`src/compiler_rust/compiler/src/interpreter/node_exec.rs` (~line 2161, "Case 1:
Plain identifier"). Its module-global fast path requires
`!env.is_local(container_name)`; inside the `it` block's env the global is
apparently bound as a local snapshot, so the write takes the generic Env path
and never reaches `MODULE_GLOBALS`, which `_it_dict_read` then reads. (Inferred
from code, not instrumented.)

Blocker: the fix is in the Rust seed interpreter, outside a pure-Simple lane.
Workaround (`_set_rc` helper) remains in `global_dataset_spec.spl`.


## Update 2026-12-08 (ARM64 Linux, lane a3-2)

- Re-verified on ARM64 Linux (`thor`, HEAD `4892c7549c3`, seed `f900ca27a8 --mode=interpreter`):
  - `test/01_unit/lib/mem/global_dataset_spec.spl` (`_set_rc` helper workaround) -> `10 total, 10 passed, 0 failed`.
  - Inline 5-line reproducer (`_it_dict["k"] = 2` and `_it_arr[1] = 7` directly in `it` block) -> `2 total, 0 passed, 2 failed`.
- Root cause remains in `src/compiler_rust/compiler/src/interpreter/node_exec.rs` (`!env.is_local(container_name)` at line 2232); blocked on Rust seed rebuild. Status stays `open`.

## Update 2026-12-08 (FIX-P3-HIR-SPECS, `work/goal-fix-p3-hir-specs-20261208`, ARM64 Linux)

- **Root cause & Rust seed fix:**
  - `src/compiler_rust/compiler/src/interpreter/node_exec.rs`: `try_assign_module_global_index` and the generic `is_module_global` publish branch previously updated only flat `MODULE_GLOBALS`, leaving `MODULE_GLOBALS_BY_OWNER["<entry>"]` (read by entry-script helper functions) stale. Both paths now sync the owning global store (`CURRENT_EXEC_MODULE` or `<entry>`) and refresh the active env scope when present (`set_owned_global` / `sync_flat_global` + `refresh_scope`).
  - `src/compiler_rust/compiler/src/interpreter/place.rs`: `sync_module_global` now delegates the flat/entry store sync to `super::interpreter_helpers::sync_flat_global`.
- **Tests added & verified:**
  - Rust unit test `interpreter::node_exec::module_global_index_assignment_tests::it_block_dict_and_array_index_assign_syncs_entry_owned_store` added in `node_exec.rs`.
  - `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib interpreter::node_exec::` -> `30 passed; 0 failed`.
  - `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib interpreter::place::` -> `16 passed; 0 failed`.
  - Added SSpec prevention/reproducer spec `test/01_unit/interpreter/it_block_dict_index_assign_persists_spec.spl`.
- **Deployed un-rebuilt interpreter check (`wait-verify`):**
  - `SIMPLE_LIB=/home/yoon/dev/simple-wt-goal-bugs-5/src SIMPLE_BIN=/home/yoon/dev/simple/bin/local/simple timeout 50 /home/yoon/dev/simple/bin/local/simple test test/01_unit/interpreter/it_block_dict_index_assign_persists_spec.spl --mode=interpreter` -> `Outcome=ERROR executed=3 passed=0 failed=3` (expected against pre-rebuild `bin/local/simple`).
  - `test/01_unit/lib/mem/global_dataset_spec.spl --mode=interpreter` -> `10 total, 10 passed, 0 failed`.
- Status moved to `wait-verify` until the Rust seed binary is rebuilt and `it_block_dict_index_assign_persists_spec.spl` passes on the deployed interpreter.

## Verification (2026-12-16, VP Wave B)

- Verified on deployed canonical seed `380c1296513a66266a61d2ea6f57e28aea4a4a12` (`linux-aarch64-seed-deployed`):
  - `test/01_unit/interpreter/it_block_dict_index_assign_persists_spec.spl` (`--mode=interpreter`): `3/3` PASS (`RC=0`)
  - `test/01_unit/lib/mem/global_dataset_spec.spl` (`--mode=interpreter`): `10/10` PASS (`RC=0`)
  - `cargo test -p simple-compiler --lib interpreter::node_exec::`: `31/31` PASS
  - `cargo test -p simple-compiler --lib interpreter::place::`: `16/16` PASS
