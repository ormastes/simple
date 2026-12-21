# Seed accepts a bodyless `if` block that native-build rejects (front-end divergence)

- **Filed:** 2026-08-22
- **Status:** CLOSED (P3) — verified 2026-12-21 on `linux_aarch64` (`ec3a81ca2d421df1d3d027f71ec4217c8ce04626`, `<tip-seed>` SHA-256 `c72b931ea488489cc2d7e59a71ba7650acdd5d572a24d64ab5dee90f9a16fc0e`). The seed fix (`allow_empty_body` in `parse_block_after_newline_allowing_empty`; `parse_condition_block` passes `false`) and `flat_body_adjacent` check pass live parity (`check-bodyless-block-parity.shs` -> `PASS — 8 case(s) checked, 0 divergent`, `exit=0`), direct probes (`shapeA`, `shapeC` blank-line, `bodyless_eof`, `bodyless_while`, `bodyless_for` rejected; `shapeB`, `shapeD`, trailing `case nil:` accepted), `parser_bodyless_block_header_parity_spec.spl` 4/4 PASS, and `comment_only_block_body_spec.spl` 7/7 PASS. See [wave_i3_p3_seed_parser_web_2026-12-21.md](../evidence/wave_i3_p3_seed_parser_web_2026-12-21.md).
- **Historical provenance:** The seed fix landed 2026-08-23 in `544b1b73411` (pinned by `src/compiler_rust/parser/tests/bodyless_condition_block_gate.rs`). Re-verified 2026-11-09 (`cargo test -p simple-parser --test bodyless_condition_block_gate` 5/5; `parser_bodyless_block_header_parity_spec.spl` 4/4) and 2026-12-02 across all 4 shapes A–D on both parsers (details below). Residual (out of scope, opposite direction): the seed accepts an empty trailing `case nil:` match arm, the pure-Simple front end rejects it (`expected Indent, got Dedent`); owned code has 0 such sites per the scan below, so it is a dead seed leniency — file separately if it ever matters.
- **Class:** seed-lenient / stage1-strict front-end divergence. Same family as
  `hir_unresolved_name_import_reachability_2026-08-22.md` and the
  function-body-local `use` case: source that the seed's Rust parser accepts is
  rejected by the pure-Simple front end, so a green interpreter run is **not**
  evidence that the tree builds.

## Symptom

A block header (`if`/`elif`/`else`/`while`/`for`) whose body is missing, and
whose next non-blank line DEDENTS to a lower column, is silently accepted by the
seed as an **empty block** (a no-op) and hard-rejected by native-build:

```
[parser_error] line 9:1: unexpected token in expression: Dedent ''
error: parse error in .../shapeA.spl (see [parser_error] output above)
```

## How it was found

Not by review. While instrumenting HIR lowering for the MirType lane
(`hir_unresolved_type_owner_missing_import_2026-08-22.md`), a script that
stripped probe `eprint`s left their `if` guards behind with no body:

```
             self.symbols.bind_qualified_type(
                 imported_mod.module_name, dependency, terminal_symbol)
+        if hir_module_env_get("SIMPLE_HIR_UNRESOLVED_TYPE_TRACE") == "1":

     me cached_surface_package_name(module_name: text) -> text:
```

The in-process reproducer spec ran **green on that exact tree** and fired 1153
probe lines, so the tree looked validated. The full `native-build` then died 21
minutes later with `parse error in .../module_reexport_materialization.spl` and
produced ZERO probe output. The interpreter run was worthless as a parse gate
and actively misleading — that is the cost this record exists to prevent.

## Reproduce (minimal, both paths)

`shapeA.spl` — bodyless `if` as the last statement of a method:

```
class Probe:
    n: i64

impl Probe:
    me first():
        self.n = 1
        if self.n > 0:

    me second() -> i64:
        self.n

fn main() -> i64:
    var p = Probe(n: 0)
    p.first()
    print p.second()
    0
```

| shape | `bin/simple run` (seed Rust parser) | `bin/simple native-build` (pure-Simple front end) |
|---|---|---|
| **A** — bodyless `if`, next line DEDENTS (end of method) | **ACCEPTS**, body is a no-op, prints `1` | **parse error**, `line 9:1: unexpected token in expression: Dedent ''` |
| **B** — bodyless `if`, next line is a same-column `if` | ACCEPTS, prints `7` | ACCEPTS, prints `7` (agree — see below) |
| **bodyless** — bodyless `if`, next line is a same-column integer expression | rejects: `Unexpected token: expected Indent, found Integer(7)` | not yet measured (run still in flight at filing time; the seed side is what matters here — it shows the seed is INCONSISTENT with itself) |
| **control** — same file with a real body | accepts, prints `2` | accepts |

Shape B agrees between the two paths and is **not** the divergence: the seed's
deliberate *flat-body* feature (body at the SAME column as the header) parses the
following `if not flag:` AS the body. Verified semantically, not just by exit
code — the native binary and the interpreter both print `7`.

## Mechanism (seed side)

`src/compiler_rust/parser/src/parser_impl/core.rs`, `parse_block_after_newline`
(reached for `if`/`elif`/`else`/`while`/`for` via `parse_condition_block`):

1. If the next token is not `Indent`, skip blank lines.
2. If it `is_statement_start()` → parse exactly ONE statement as a *flat body*.
   `is_statement_start` includes `If`, which is why shape B is swallowed.
3. **Otherwise, if it is `Dedent` or `Eof` → return an EMPTY `Block` with no
   error.** The in-code comment says this exists for `case nil:` match arms —
   but the path is shared, so it also legalises an empty `if`/`while`/`for` body.
4. Only if none of the above → `expect(&TokenKind::Indent)` → the error that
   shape `bodyless` gets.

So the leniency is step 3 leaking from match arms into conditionals.

## Which parser is right

**Both should reject a bodyless `if`.** An empty conditional body is never
intentional; Simple has `pass` for a deliberate no-op. The pure-Simple front end
is correct here and the seed is wrong. (Its diagnostic is still poor —
`unexpected token in expression: Dedent ''` names neither the construct nor the
missing body; a follow-up should say "block body expected after `if ...:`".)

## Blast radius of making the seed strict: ZERO in owned code

Scanned **15,190** owned `.spl` files under `src/` (vendored excluded per
CLAUDE.md Owned-Code Scope), skipping docstring bodies:

```
EMPTY-BODY sites in owned .spl (docstrings excluded): 0
```

The only apparent hit before docstrings were excluded was
`src/os/crypto/nacl.spl:175`, `if plain.len() == 0: # auth failed` — which is
**inside a `"""` docstring** (an `Example:` block), not code. So no owned source
depends on the lenient behaviour, and tightening the seed breaks nothing here.

## Proposed fix (not landed)

Thread a `allow_empty_body: bool` through `parse_block_after_newline` (or split
the empty-block arm into a `parse_arm_block` used only by match arms):
`parse_condition_block` passes `false`, match-arm parsing passes `true`. With
`false`, the `Dedent`/`Eof` arm errors with a message naming the header.

## Why not fixed here

It is a **Rust seed** change (`src/compiler_rust`), which needs a seed rebuild to
verify, and the shared empty-block arm is load-bearing for `case nil:` match arms
— so it needs its own regression pass over match-arm parsing, not a drive-by edit
inside an unrelated HIR-lowering lane. Landing an unverified seed parser change
mid-session is exactly the kind of clobber `.claude/rules/vcs.md` warns about.
Evidence, fixtures and the patch shape are recorded here so the fix is a small,
self-contained follow-up.

## Fixtures

`.../scratchpad/mt/bodyless/{shapeA,shapeB,bodyless,control}.spl` — promote to
`test/01_unit/language/` when the fix lands, as a parity spec that asserts BOTH
paths reject shape A.

## 2026-12-02 Verification & Guard Hardening

Re-verified on Windows (`origin/release/1.0.0` @ `e88c3a2300b`, seed `simple-local-20261201-jitstatic.exe`):

1. **Zero bodyless-block parser divergence across all 4 shapes (A–D):**
   - **Seed `run`:** `shapeA` rejected (`Unexpected token: expected Indent, found Dedent at line 8, column 1`, `rc=1`), `shapeB` accepted (`7`, `rc=0`), `shapeC` rejected (`Unexpected token: expected Indent, found Integer(7) at line 4, column 5`, `rc=1`), `shapeD` accepted (`2`, `rc=0`).
   - **Rust `native-build` (`SIMPLE_NATIVE_BUILD_RUST=1 ... --backend cranelift --runtime-bundle core-c-bootstrap --entry-closure --threads 3`):** `shapeA` rejected (`build_rc=1`), `shapeB` built & printed `7` (`build_rc=0`, `exec_rc=0`), `shapeC` rejected (`build_rc=1`), `shapeD` built & printed `2` (`build_rc=0`, `exec_rc=0`).
   - **Rust parser gate:** `cargo +stable-x86_64-pc-windows-gnu test -p simple-parser --test bodyless_condition_block_gate` -> `5 passed; 0 failed`.
   - **Pure-Simple parser (`src/compiler/10.frontend/core/parser_stmts.spl`):**
     - `test/01_unit/compiler/parser/parser_bodyless_block_header_parity_spec.spl --mode=interpreter` -> `4 total, 4 passed, 0 failed`.
     - Direct `parse_module` probe across all 4 shapes: `shapeA` -> `had_error=true` (`[parser_error] path shapeA line 9:1: expected Indent, got Dedent ''`), `shapeB` -> `had_error=false`, `shapeC` -> `had_error=true` (`[parser_error] path shapeC line 4:5: expected Indent, got IntLit '7'`), `shapeD` -> `had_error=false`.
2. **Non-vacuity hardening in `scripts/check/check-bodyless-block-parity.shs`:**
   - Closed the vacuous-pass hole on `native-build/shapeA` and `native-build/shapeC` (previously any non-zero exit counted as a parse rejection, masking `SCV-E-ADMISSION`); `A|C` now require a real parse diagnostic in `$log`.
   - Added optional `SIMPLE_NATIVE_BUILD_ARGS` pass-through (default empty) and Windows `.exe` output handling.
   - Verified `sh -n scripts/check/check-bodyless-block-parity.shs` (`OK`), mock `SCV-E-ADMISSION` failure check (`FAIL` on all 4 shapes `A/B/C/D`, `rc=1`), and host smoke run with `SIMPLE_NATIVE_BUILD_RUST=1` + `SIMPLE_NATIVE_BUILD_ARGS="--backend cranelift --runtime-bundle core-c-bootstrap --entry-closure --threads 3"` -> `PASS — 8 case(s) checked, 0 divergent` (`rc=0`).
3. **Unrelated pure-Simple `native-build` blockers (out of scope; separate follow-ups):**
   - `scripts/check/check-bodyless-block-parity.shs` writes shapes to `/tmp` (`mktemp -d`), which `src/app/cli/native_build_main.spl:2994` rejects before parsing with `SCV-E-ADMISSION: source-inventory-scope-unsupported` (requires entry under `test/`, `src/`, or `examples/10_tooling/`).
   - Even when staged under `test/`, pure-Simple `native-build` under `simple-local-20261201-jitstatic.exe` currently fails on **all** inputs (including control `shapeD`) before lowering:
     - With `--threads 3`: parse-shard children fail with `error: semantic: private fn _read_no_follow_failure_code of module src/lib/nogc_sync_mut/io/file_ops.spl is not visible to src/compiler/70.backend/backend/interpreter_run_abi.spl`, and MIR sharding refuses with `error: MIR shard admission refused; no serial fallback`.
     - With `--threads 1` and sharding disabled (`SIMPLE_PARSE_SHARDING=0 SIMPLE_HIR_SHARDING=0 SIMPLE_MIR_SHARDING=0`), or via `aot_native_file_with_backend`: `shapeB` and `shapeD` both fail at `[build] phase=parse` with `error: semantic: ambiguous call to parse_full_frontend_in_borrowed_scope_with_advisory_policy_v1: argument of class BootLogger selects none of the overloads` (`CompileContext.logger: BootLogger` in `src/compiler/80.driver/driver_types.spl:408` vs `log: Logger` in `src/compiler/10.frontend/frontend.spl:427`).
4. **2026-12-02 follow-up (`#13800` merged onto `release/1.0.0`):**
   - Exposed `pub fn _read_no_follow_failure_code() -> i64` in `src/lib/nogc_sync_mut/io/file_ops.spl` (with `@allow(primitive_api)` + `@representation_boundary`) and changed `CompileContext.logger` from `BootLogger` to `Logger` in `src/compiler/80.driver/driver_types.spl`.
   - When `#13800` was initially probed under the prior local seed (`79c37ff9937`), downstream `native_build_main.spl` demoted on `NativeRelocatableLink.linker_candidates` (`#13806`/`#13810` subsequently replaced `plan.linker_candidates` with `plan.candidates`). At `6e8ae6da390` under rebuilt seed `845c6d58184`, a 30s pure-Simple `native-build` probe emitted none of `_read_no_follow_failure_code`, `BootLogger`/`Logger`, or `linker_candidates` errors (stopped at 30s timeout before completion).
