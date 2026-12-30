# Co-compiled symbol collisions — 373 in a single spec run, two distinct failure classes

## Triage 2026-09-13
SKIPPED per the doc's own header: "CLAIMED-OFFHOST 2026-08-17 -- do not work
locally; assigned to a second host." Not touched, per that explicit
instruction.

> **CLAIMED-OFFHOST 2026-08-17** — do not work locally; assigned to a second host. See doc/03_plan/infra/priority_bug.md

**Date:** 2026-08-09 (rewritten same day after measurement disproved the first version)
Status: CLOSED (P1, 2026-12-28 Wave 1D-Seed: re-verified 5/5 acceptance criteria on rebuilt Rust seed `bb5668539aaa64c751060858f82138a55f6cb5c2dfca253e6be86461ea6ed395` — 4 interpreter specs 1/1, 3/3, 3/3, 3/3 PASS + `action_key_spec.spl` 32/32 PASS under `SIMPLE_JIT_STRICT=1 SIMPLE_JIT_SPEC_ENTRY=1` with 8 ADR-008 deferred warnings and 0 duplicate implementations)
Status re-verified 2026-08-17 by source inspection (triage shard 01).
**Severity:** silent wrong-body dispatch; the same-signature class can make importing specs **vacuous**

## Measured scale

A single run of `test/01_unit/compiler/cache/action_key_spec.spl` from the main
repo emits **373** `compiler_cross_module_private_symbol_collision` warnings.
The original framing of this bug as "three symbols" was wrong by two orders of
magnitude.

## TWO distinct failure classes — the second is worse

### Class A — differing signatures (ambiguity fallback)

```
public function `file_read_bytes` has 3 co-compiled definitions with 2 differing
signatures ((text)->[i64] vs (text)->[u8]); JIT call sites resolve by exact
arg-type match (mangled `$dupN` variants), falling back to the last definition
when types are ambiguous — a fallback hit may still dispatch to the wrong one.
```

Bad, but at least a type/arity error can fire in some configurations.

### Class B — IDENTICAL signatures (silent win, spec-vacuating)

```
private helper `_file_shell` has 2 co-compiled definitions across 2 modules with
the SAME signature ((text)->Tuple([text, text, i64])) — one silently wins and the
rest are discarded. Because the signatures agree, no type/arity error and no
ambiguity fallback can fire, so a call resolves to a different module's body than
the one it imported: a silent wrong answer, and the shape that makes an
importing spec vacuous.
```

**This is the dangerous class.** No diagnostic can fire, and a spec that imports
module X may be exercising module Y's body. Affected symbols observed include
`_file_shell`, `_file_shell_bool`, `_file_shell_int`, `_file_shell_output`,
`_shell_command_args`, `shell_bool`, `shell_int`, `shell_lines`, `shell_output`,
`shell_output_default`, `shell_output_trimmed` — a whole `io`/`process_ops`
family duplicated across `src/app/io/**` and `src/lib/nogc_sync_mut/io/**`.

## Attempted fix — MEASURED, did not work

Three branches converged what looked like the live pairs:

- `shell` → `ProcessResult` (superset of `ShellResult`; zero call sites needed changing)
- `dir_remove_all` → `bool` (the `i32` was `if rt_dir_remove_all(p): 0 else: -1`
  over the SAME bool — **not** an errno, so the `Result` convergence recommended
  in this doc's first version would have been pure ceremony)
- `file_read_bytes` → removed 3 provably-dead definitions (two identical
  hardcoded mocks returning `Some([72,101,108,108,111])`)

Applied to the main repo and re-measured. Result **after** the fix:

| symbol | before | after |
|---|---|---|
| `dir_remove_all` | 2 defs, `bool` vs `i32` | **3** defs, `bool` vs `i64` |
| `file_read_bytes` | 2 defs | **3** defs, plus a second separate group |
| `shell` | 2 defs, `ProcessResult` vs `ShellResult` | **4** defs, `ProcessResult` vs `Tuple([text,text,i64])` |

The collisions did not clear. There are more definitions than any single-symbol
analysis found, including `Tuple`-returning variants in `src/app/io/**` that no
agent had identified. The changes were **reverted**; the work is retained on
branches `worktree-agent-acd59b64711418ca3`, `-ae00152ca79d4e0dd`,
`-a7bcfd7de59c82b0a` for whoever takes the systemic fix.

## Why per-symbol fixes fail here

`src/app/io/**` and `src/lib/nogc_sync_mut/io/**` appear to be **parallel
implementations of the same io surface**, co-compiled into one program. Fixing
one symbol at a time cannot converge that; each fix reveals another definition
in the other tree. This needs a decision about the two trees, not a rename.

## Verification note — you cannot measure this from a worktree

`use std.X` resolves unconditionally to `/home/ormastes/dev/pub/simple/src/lib/`,
never a worktree copy. A worktree agent editing `src/lib/**` sees its change do
nothing. Measure from the main repo root only:

```
SIMPLE_DIAG_SAME_SIGNATURE_COLLISION=1 bin/simple test <any spec> 2>&1 \
  | grep -c co-compiled
```

`SIMPLE_DIAG_SAME_SIGNATURE_COLLISION=1` prints the OWNER PATH of each colliding
definition, which is what makes the two-parallel-trees structure visible.

## CRITICAL: converging signatures makes things WORSE, not better

Measured 2026-08-09, second attempt. An agent converged every `file_read_bytes`
definition onto `[u8]` — the obviously "correct" canonical type. Result:

```
BEFORE: file_read_bytes, 2 defs, DIFFERING signatures ((text)->[i64] vs (text)->[u8])   [Class A]
AFTER:  file_read_bytes, 3 defs, IDENTICAL signature   ((text)->[u8])                    [Class B]
        Defined in: .../io/file_ops.spl, .../io_runtime.spl, .../sffi/io.spl
```

**It converted a Class A collision into a Class B collision — the worse class.**

With differing signatures, exact-arg-type match can still pick correctly in many
call sites, and a type error can fire. With identical signatures, one definition
silently wins, **no diagnostic can ever fire**, and importing specs may exercise
a different module's body.

So the intuitive fix — "make the signatures agree" — is actively harmful on its
own. Signature convergence is only safe when combined with **deleting the
duplicate definitions**, leaving exactly one. Renaming is likewise only safe if
the result is one definition per name.

The change was reverted. Total collisions during that attempt read 431 vs the
375 baseline, though other sessions' concurrent edits were also present in the
working copy, so that delta is not solely attributable.

**Rule for anyone continuing this work:** the metric is the count of
DEFINITIONS per symbol, driven to one. Signature agreement is not the goal and
optimising for it makes the codebase less diagnosable.

## 2026-08-10 — first verified reduction landed: mod_stub facade dedup

Mechanism confirmed: this is the SAME root cause as
`duplicate_hirtype_enum_decls_drop_module_to_interpreter_2026-08-04.md` /
`duplicate_struct_decls_shadow_field_types_2026-08-10.md` (seed JIT registers
declarations by BARE NAME; commit `1d68beb0dca` deduped struct decls), applied
to functions. The struct fix was "delete/rename to one definition per bare
name" — exactly the metric this doc already mandates for functions.

Largest single contributor measured: `src/lib/nogc_sync_mut/io/mod_stub.spl`
appeared in **56 of 357** collision warnings (baseline re-measured 2026-08-10
via `SIMPLE_DIAG_SAME_SIGNATURE_COLLISION=1 bin/simple test
test/01_unit/compiler/cache/action_key_spec.spl`). It locally DEFINED ~50
duplicate-named fns: error-print `cli_*` stubs (Class B vs the real
`src/app/io/**` handlers and `src/lib/nogc_sync_mut/sffi/cli.spl` — if a stub
silently wins, subcommands print "requires Rust SFFI", i.e. the historical
"bin/simple lost all subcommands" shape) plus thin extern wrappers duplicating
`dir_ops`/`env_ops`/`process_ops`. Zero importers of any of those names via
mod_stub except `is_dir` (2 call sites).

Fix applied (safe under this doc's rule — it DELETES definitions, converging
nothing): mod_stub is now a pure `export use` facade over the canonical owners
(file_ops/dir_ops/env_ops/process_ops), mirroring the conversion already done
in `src/lib/gc_async_mut/io/mod_stub.spl`. Measured: 357 → **345** warnings,
and mod_stub appears in **0** of them (56 → 0); many 2-def groups (cli_compile,
cli_constr, cli_gen_lean, all cli_run_*) are now 1-def. action_key_spec still
32/32 green; re-export surface probed live (`is_dir`/`cwd`/`file_exists`).
Regression guard: `test/01_unit/lib/io/mod_stub_no_duplicate_definitions_spec.spl`
(sabotage-verified: re-adding a local fn turns it red).

What the remaining "tree-consolidation decision" actually is (still OPEN):
- `src/app/io/{cli_ops,process_ops,context_ops,_CliCommands/**}` vs
  `src/lib/nogc_sync_mut/{io/**, sffi/{cli,io}.spl, io_runtime.spl}` — the
  cli_*/process_*/dir_* surface still has 2 live definition families (real app
  handlers vs real SFFI wrappers, both with importers; neither is deletable
  without choosing an owner for the CLI surface — app-owner call).
- Other parallel pairs unrelated to io: `nogc_sync_mut/cuda/mod.spl` vs
  `gc_async_mut/cuda/__init__.spl` (21+21), fix-rule impls (20+16). These are
  the stdlib-tier families duplicated across memory tiers — consolidating them
  is a stdlib-tier architecture decision, not a rename. (The cuda pair was left
  untouched 2026-08-10 because another session had heavy uncommitted work in
  flight across the cuda modules.)

FIXED 2026-08-10 (path + binary_io pairs): inspection showed these were NOT
architecture decisions — `nogc_async_mut/path.spl` was a byte-identical copy of
`nogc_sync_mut/path.spl` (only a comment-line diff), and
`nogc_async_mut/binary_io.spl` was semantically identical to
`common/binary_io.spl` (only match-binding variable renames, `raw` vs `v`).
Both async variants converted to pure `export use` facades (same pattern as
mod_stub and the pre-existing `gc_sync_mut/path.spl` →
`std.gc_async_mut.path.*` facade). Measured on the action_key_spec harness:
**345 → 302** co-compiled collision warnings (−43); the only residual
path-named line is an unrelated `is_absolute_path` 2-def group. action_key_spec
still 32/32 green; facade surface probed live (`basename`/`is_absolute`/
`ByteOrder` import). `test/01_unit/lib/io/binary_io_spec.spl` fails identically
before and after (`expected 0 to equal 67305985` — pre-existing, unrelated).
Regression guard:
`test/01_unit/lib/io/path_binary_io_facade_no_duplicate_definitions_spec.spl`
(sabotage-verified: re-adding a local `pub fn` to the path facade turns it red
3/4).

## Recommended approach

1. Decide whether `src/app/io/**` and `src/lib/nogc_sync_mut/io/**` should both
   exist. That is the root cause; everything else is downstream.
2. Fix **Class B (identical-signature)** first — it is the one that silently
   produces wrong answers and can vacate specs.
3. Use the 373 count as the regression metric. Absence of a specific warning is
   the bar for a single symbol; a falling total is the bar for the campaign.

**Revalidated 2026-11-02: still plausible because OPEN (P1); no merged fix commit with a passing regression is cited in this doc.**

## 2026-11-03 - fix-implemented-verification-pending (same-signature class no longer silent)

Differing-signature collisions already warned; the same-signature class (the
dangerous one) was default-off. Now both engines report it by default as ONE
compact summary (not hundreds of lines): seed `module_loader.rs`
`render_same_signature_summary` (unit test
`same_signature_summary_is_default_visible_compact_and_tagged`), self-hosted twin
`eval_tables.spl` `_ftr_warn_collision` (one `[WARN]` per process).
`SIMPLE_DIAG_SAME_SIGNATURE_COLLISION=1` still lists every symbol with owners.
No monomorphisation involved. Last-write-wins order is unchanged (load order is
deterministic); the definition-count-to-one consolidation described above remains
the real fix. Verify (needs a rebuilt seed): `bin/simple test
test/01_unit/compiler/pipeline/cross_module_collision_detection_spec.spl` (first
example was red because `_shared_helper`/`shared_public` were not named by
default).

## Wave 10 Lane 2 Lazy-Loader Owner Fix (2026-12-15)

- Fixed `lazy_force_function` in `src/compiler/10.frontend/core/interpreter/module_loader_lazy.spl` to check `lazy_module_known(module_name)` fallback first, query `func_table_lookup_owned(file_path, fn_name)` instead of flat `func_table_lookup(fn_name)`, and call `func_table_register_owned(file_path, name, did)` + `decl_owner_file_set(did, file_path)` on forced `fn` / `extern fn` declarations.
- Authored 2nd distinct prevention spec `test/01_unit/compiler/interpreter/lazy_loader_owner_collision_prevention_spec.spl`. Parse + HIR lowering of `module_loader_lazy.spl` passed inside a 661-module `rc-74` build; held at `verification_pending` for owner tree-consolidation decision (`src/app/io/**` vs `src/lib/nogc_sync_mut/io/**`) and `P4` `simple test` verification.

## Wave P1-C ARM64 Re-verification (2026-12-17)

- Verified on `linux_aarch64` (source SHA `99899f38ec8ae0fde6e339895491330524008ce2`):
  - `test/01_unit/compiler/interpreter/lazy_loader_owner_collision_prevention_spec.spl`: 1/1 PASS
  - `test/01_unit/compiler/pipeline/cross_module_collision_detection_spec.spl` (`SIMPLE_BIN=bin/local/simple`): 3/3 PASS
  - `test/01_unit/lib/io/mod_stub_no_duplicate_definitions_spec.spl`: 3/3 PASS
  - `test/01_unit/lib/io/path_binary_io_facade_no_duplicate_definitions_spec.spl`: 4/4 PASS
- Confirmed still reproducing: `SIMPLE_DIAG_SAME_SIGNATURE_COLLISION=1` on `action_key_spec.spl` emits 129+ same-signature collisions (`std.nogc_sync_mut` vs `std.nogc_async_mut` vs `app.io`, `string_core` vs `utf8`) plus differing-signature `skip_on_windows` / `exit` / `thread_yield` / `crc32_*`, and `eval_{access,builtins,decls}.spl` / `call_method_eval.spl` still use bare `func_table_lookup`. Kept `verification_pending` pending owner tree-consolidation decision.

## 2026-12-27 — ADR-007 Single-Owner Consolidation (T1-L7)

Executed per `doc/04_architecture/adr/ADR-007-owner-decisions-2026-11-09.md`:

- **Single canonical owner consolidation with 1-hop `export use` compatibility facades** across `src/lib/common/`, `src/lib/sffi/`, `src/lib/nogc_sync_mut/`, `src/lib/nogc_async_mut/`, `src/app/{test_runner,test_runner_new}/`, and `src/compiler/`:
  - Pure string/encoding/crypto/path helpers consolidated in `src/lib/common/{string_core,str_search_pure,binary_inspect,path_pure,crypto/hmac}.spl`.
  - Neutral env ABI primitives (`env_get`, `env_get_nilable`, `env_get_nullable`, `env_get_i64`) consolidated in `src/lib/sffi/system_env_core.spl` (eliminating the `nogc_sync_mut/io_runtime <-> nogc_async_mut/io/env_ops` import cycle).
  - `src/lib/nogc_sync_mut/env/{variables,platform,paths,config,validation}.spl` and `src/lib/nogc_async_mut/io/string_helpers.spl` converted to definition-free `export use` facades over their single canonical owners (`src/lib/nogc_async_mut/env/*` and `src/lib/nogc_sync_mut/io/string_helpers.spl`), pinned by `test/01_unit/lib/env/nogc_sync_async_env_io_facade_dedup_spec.spl` (3/3 PASS).
  - `sffi/io`, `io/file_ops`, `io/dir_ops`, `io/process_ops`, `io_runtime`, `sffi/wall_clock`, `concurrent/thread`, `io/thread`, `sffi/cli_args`, and `test_runner` duplicate definitions consolidated to one definition per symbol with zero removed public symbols.
  - Private cross-module collisions in `src/compiler/**` and `src/app/test_runner_new/test_runner_single.spl` module-scoped (`_tld_decode_failure_v1`, module-prefixed `_*_sffi_env_get`, `_nfw_*`, `_trs_*`).
- **Measured collision reduction on `action_key_spec.spl` (`SIMPLE_DIAG_SAME_SIGNATURE_COLLISION=1`):**
  - Before: **183** collision warnings (`178` same-signature across `128` unique names + `5` differing-signature).
  - After: **12** collision warnings (`8` same-signature + `4` differing-arity, **−93.4%**), `action_key_spec.spl` **32/32 PASS**, and compiler CLI closure (`src/app/cli/main.spl`) unchanged at **1764 → 1764 files** (`check-cli-closure-growth.shs` PASS).
- **Remaining 12 warnings (0 duplicate implementations; 4 intentionally distinct semantic contract families deferred to `ADR-008` module-qualified symbol mangling):**
  1. `char_from_code` (1): `std.common.encoding.utf8` (`"\uFFFD"` on invalid/surrogate scalar, pinned by `utf8_spec.spl`) vs `std.common.string_core` (`""` on invalid/surrogate scalar, pinned by `string_core_char_from_code_crosslang_spec.spl`).
  2. `$PATH` list vs filesystem path (`path_normalize`, `path_separator`, `split_path` — 3): `std.nogc_async_mut.env.paths` (`:`/`;` `$PATH` list operations) vs `std.common.path_pure.path_normalize`, `std.nogc_sync_mut.sffi.fs.path_separator`, `std.nogc_sync_mut.path.split_path`.
  3. Host-fact vs `OS`-env-mockable skip-condition predicates (`is_linux`, `is_macos`, `is_unix`, `is_windows` — 4): `std.nogc_async_mut.env.platform` (`platform_name_raw()` runtime host fact) vs `std.nogc_sync_mut.spec.env_detect` (`OS`-overrideable skip-condition detector, pinned as a distinct owner from `std.spec` by `star_import_ambiguity_rule_spec.spl`).
  4. Curried decorator factories vs 2-arg BDD skip helpers (`skip`, `skip_on_interpreter`, `skip_on_linux`, `skip_on_windows` — 4 differing-arity warnings): `std.nogc_sync_mut.spec.decorators` vs `std.nogc_sync_mut.spec`.
