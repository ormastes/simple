# char_condition_type_check_staged_2026-11-03

- **Status:** fix-implemented-awaiting-gate — warning default + error mode done; default flip waits on the ADR-005 gate
- **Priority:** P2
- **Platform:** shared dependency (not macOS-exclusive)
- **ADR:** `doc/04_architecture/adr/ADR-005-text-index-yields-char.md`
  § "Char truthiness and construction", § "Additional staging rows"
- **Sibling:** `char_literal_lexer_switch_staged_2026-11-03` (separate owner)

## Defect

A `char` has no truthiness (ADR-005): `if c:`, `while c:`, `not c`, and
`c and x` / `c or x` must be a type error; write `c != '\0'`.

## Stage 1 — warning (landed, verified 2026-11-04)

- Checker: `src/compiler/20.hir/exhaustiveness/char_condition.spl`
  (`W-CHAR-CONDITION`, mode resolution
  `SIMPLE_SAFETY_PROFILE=critical|verified` > `SIMPLE_CHAR_CONDITION=error` >
  default warn), called from HIR lowering at if/elif/while
  (`hir_lowering/statements.spl`, `_Expressions/expression_core.spl`), `not`,
  and `and`/`or` operands. Landed in `51ab847392b`.
- Runtime fail-closed: seed `RuntimeValue::truthy()` on a char tag does not
  return a bool (`src/compiler_rust/runtime/src/value/mod_tests.rs:590`).
- Evidence: `bin/simple test test/03_system/app/compiler/feature/char_condition_spec.spl`
  on `release100-7a0e6fe516f-20261031` (macOS arm64) at release/1.0.0
  `fb18c371767` -> `outcome=OK executed=9 passed=9 failed=0`.
- Seed checker: not added. The seed is bootstrap-only (CLAUDE.md) and has no
  static condition-type pass; the runtime fail-closed path covers it, and the
  self-hosted checker is the enforcing layer.

## Stage 2 — error by default (BLOCKED)

ADR-005 promotion trigger: default flips from warn to error only once
Windows, macOS **and** Linux each have a working self-hosted Simple binary
(same staging as non-exhaustive match). Blockers as of 2026-11-04:

- macOS: no admitted self-hosted build on release/1.0.0 (bootstrap lane owns
  it; Stage 3 blocked, see `arm64_macos_audit_20261103/current_inventory.md`).
- Windows/Linux: not verified in this lane.

Flip recipe when unblocked (single switch point, 2026-11-04): in
`src/compiler/20.hir/exhaustiveness/char_condition.spl` change
`pub fn cc_default_mode() -> text: "warn"` to `"error"`, then update the
spec's `cc_default_mode()`/default-mode expectations and close this row.
Gate condition: an admitted self-hosted Simple binary on Windows, macOS and
Linux (ADR-005). No code change is safe before then: the frozen stage2
compiles compiler sources that may still contain char conditions.

## Stage 1.5 — error path + flip-ready gate (2026-11-04)

- Error mode emits `E-CHAR-CONDITION` as a fatal lowering error (warn mode
  keeps `W-CHAR-CONDITION` as a recovered warning); both carry the site
  `line:col` and a fix-it `help: compare explicitly, e.g. c != '\0' or c == 'a'`
  (`cc_message`). `SIMPLE_CHAR_CONDITION=warn` is honoured explicitly, so after
  the flip it is the opt-out (critical/verified profiles still force error).
- Default lives only in `cc_default_mode()`.
- Seed side: still not added, for the reason above (would need a second static
  condition-type pass in the bootstrap-only seed; runtime fails closed).
- Evidence: `char_condition_spec.spl` -> `outcome=OK executed=16 passed=16
  failed=0` (warn and error modes for if/elif/while/not/and/or, default-mode
  gate, message/hint) on `/Users/ormastes/.local/share/simple-seeds/release100-7a0e6fe516f-20261031/simple` at release/1.0.0 base `5cc998f2043`.

## Verification note (2026-11-26, Linux x86_64 lane 3)

- `bug_fix_claims`: no active claim for this bug.
- `test/03_system/app/compiler/feature/char_condition_spec.spl`: 16/16 PASS via
  `bootstrap/simple --mode=interpreter`.
- Stage 2 default flip (`cc_default_mode()` `"warn"` -> `"error"`) remains
  blocked by the ADR-005 gate requiring admitted self-hosted Simple binaries
  across Windows, macOS, and Linux. Status left unchanged.

## Verification note (2026-12-17, work/carbon-hir-diag-and-cache-modes-20261217)

- **Commit:** `1bc90cae622`
- **Cache key follow-up (`src/compiler/80.driver/driver_hir_cache.spl`):** `_hir_cache_env_switches_text_v1` now folds `SIMPLE_STRICT_PRIVATE_IMPORTS`, `SIMPLE_STRICT_IMPORTS`, and `SIMPLE_HIR_ENFORCE_MEMBER_VISIBILITY` into the HIR cache key when set to `"1"`, leaving the default key untouched for unset, empty, or non-`"1"` spellings.
- **Lowering coverage audit:** `if`, `elif`, `while`, `not`, `and`/`or`, match guards, and list comprehension filters under `src/compiler/20.hir/` all invoke `check_char_condition`.
- **Specs (seed interpreter `--no-session-daemon`, 1 spec per invocation):**
  - `test/01_unit/compiler/driver/hir_cache_hir_strict_visibility_mode_key_spec.spl`: RED `1/5` (`4 failed`) -> GREEN `5/5` (`9847ms`)
  - `test/01_unit/compiler/driver/hir_cache_staged_diagnostic_mode_key_spec.spl`: `4/4` (`9076ms`)
  - `test/01_unit/compiler/driver/hir_cache_staged_diagnostic_default_key_spec.spl`: `4/4` (`9220ms`)
  - `test/03_system/app/compiler/feature/char_condition_spec.spl`: `18/18` (`5383ms`)
  - `test/01_unit/compiler/driver/hir_cache_file_exists_facade_contract_spec.spl`: `2/2` (`345ms`)
  - `test/01_unit/compiler/driver/cache_identity_unrelated_env_invariance_spec.spl`: `9/9` (`10462ms`)
- **Status:** stays `open` — ADR-005 Stage 2 `cc_default_mode()` warn->error flip remains blocked by `qmp_w3_adr005`, and warm-cache rebuilt Stage 2 CLI proof remains pending.

## Verification Update (2026-12-18, Carbon Wave A Lane Q1, WSL2 ubuntu-p2 x86_64)

- Verified in WSL `ubuntu-p2` (`x86_64`, `ef51cbf6`): `hir_cache_staged_diagnostic_mode_key_spec.spl` (`4/4`) and `hir_cache_hir_strict_visibility_mode_key_spec.spl` (`5/5`) pass; `char_condition_spec.spl` passed `5/18` under the Rust seed interpreter. ADR-005 `warn->error` flip remains deferred (`qmp_w3_adr005`).
