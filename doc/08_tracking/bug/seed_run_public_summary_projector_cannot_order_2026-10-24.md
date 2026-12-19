# Seed `run` mode: public summary projector refuses a single fact ("cannot be ordered")

Status: CLOSED (2026-12-19, `rel100-w3-lane-B` on `linux_aarch64_thor` at `0900435d3f8543b6a92f2a93b62f6c3f965bffb4`; previously verified on `release/1.0.0` seed `15adcb8142f`, 2026-12-11, `kimi-win-rel100-sub1-lane4`). Pinned by `public_summary_projector_order_spec.spl` (3/3) and `module_public_summary_facts_v1_spec.spl` (3/3), plus JIT and interpret `run` repro printing `ok`.
Found 2026-10-24 (PR #4362).

## Symptom
`project_public_summary_v1` (src/compiler/10.frontend/cache_artifact/public_summary_projector.spl)
returns `Err("public summary dependency graph cannot be ordered")` for ANY
input under the seed's `run` command -- even one Forward + Declaration pair
with no dependencies. The identical call succeeds under the seed's `test`
command (module_public_summary_facts_v1_spec 3/3). Consequence: `simple tldr`
run through the seed writes companions with no `summary` section.

## Repro (seed `run`)
```
use std.common.crypto.sha256.{sha256_text}
use compiler.frontend.cache_artifact.public_summary_projector.{FrontendPublicFactKindV1,
    FrozenPublicFactV1, PublicSummaryProjectionInputV1, project_public_summary_v1}
use compiler.common.cache_contract.snapshot_contract_v1.{LogicalSourcePathV1, PathSemanticsV1}
fn main() -> i64:
    val b = "pub extern fn f0() -> i64"
    val facts = [
        FrozenPublicFactV1(fact_kind: FrontendPublicFactKindV1.ForwardDeclaration, stable_symbol_id: "sym:f0",
            canonical_bytes: b, is_public: true, contains_executable_body: false,
            contains_private_source: false, dependency_symbol_ids: []),
        FrozenPublicFactV1(fact_kind: FrontendPublicFactKindV1.Declaration, stable_symbol_id: "sym:f0",
            canonical_bytes: b, is_public: true, contains_executable_body: false,
            contains_private_source: false, dependency_symbol_ids: [])]
    match project_public_summary_v1(PublicSummaryProjectionInputV1(snapshot_id: sha256_text("s"),
            logical_path: LogicalSourcePathV1(repository_namespace_digest: sha256_text("r"),
                module_relative_utf8: "m.spl", path_semantics: PathSemanticsV1.CaseSensitiveNfc),
            source_blob_digest: sha256_text("x"), compiler_owner_digest: sha256_text("c"),
            grammar_digest: sha256_text("g"), facts: facts)):
        case Ok(_): print "ok"
        case Err(e): print e
    0
```
Seed `run` prints `public summary dependency graph cannot be ordered` for
N = 1, 2, 3, 5, 8, 12, 20 facts.

## Analysis
With no dependency edges every fact is its own group, so
`_forward_graph_order_v1` must always find a ready group; reaching the
"cannot be ordered" branch means the loop state (`group_for` / `emitted`
comprehensions, or `break` inside `for` inside `while`) is mis-evaluated by
the seed `run` lane. Lane-specific, not data-specific.

## Next
Re-run the repro on the self-hosted Stage 3 binary. If it passes there, this
is seed-only; if not, minimise `_forward_graph_order_v1`.

## Verification receipt (2026-12-11, `kimi-win-rel100-sub1-lane4`)

- Runner: `C:/dev/simple/src/compiler_rust/target/win-gnu/bootstrap/simple.exe`, `Simple Language v1.0.0-rc.1`, `build-commit: 15adcb8142ff15feaa065ba61a5759cdd9de5bf9` (built 2026-12-11; working tree at `693fd09ac80` on `release/1.0.0`).
- Exact single-pair `run` repro above:
  - Default `run` (Cranelift JIT lane): prints **`ok`**.
  - `SIMPLE_EXECUTION_MODE=interpret run`: prints **`ok`**.
- JIT `run` scaling sweep (`n = 1, 2, 3, 5, 8, 12, 20` independent pairs supplied in descending symbol order, plus a 4-deep `f3 -> f2 -> f1 -> f0` chain):
  - `n=1: ok:1`, `n=2: ok:2`, `n=3: ok:3`, `n=5: ok:5`, `n=8: ok:8`, `n=12: ok:12`, `n=20: ok:20`, `chain: ok:4`, **`ALL_OK`**.
- `simple tldr` consequence check (`run src/app/cli/tldr_entry.spl -- --out build/lane4_tldr_out build/lane4_tldr_fixture.spl` on a one-function `pub fn add` module):
  - Prints `tldr: 1/1 module(s) current under build/lane4_tldr_out`.
  - Generated `lane4_tldr_fixture.tldr` contains `section: summary 366` with `pub extern fn add(a: i64, b: i64) -> i64` and `# @declaration sym:build.lane4_tldr_fixture.add ...`.
- Regression spec added: `test/01_unit/compiler/cache/public_summary_projector_order_spec.spl` (3 scenarios: exact single-pair repro + rendered text, sizes `1, 2, 3, 5, 8, 12, 20` in descending input order, and 4-deep chain + diamond in reverse topological order).
  - Run: `SIMPLE_BINARY=<seed> <seed> test test/01_unit/compiler/cache/public_summary_projector_order_spec.spl --mode=interpreter --clean` -> **3 total, 3 passed, 0 failed**.
  - Related specs run in the same pass: `module_public_summary_facts_v1_spec.spl` **3/3**, `frontend_semantic_artifact_builder_spec.spl` **10/10**, `public_summary_validation_parse_isolation_spec.spl` **2/2** passed.
- Note: `_forward_graph_order_v1` orders groups by lexicographic `stable_symbol_id` (so `sym:f10` precedes `sym:f2`); the regression spec uses zero-padded `sym:f00..f19` for the size sweep so the oracle tests topological/group ordering unambiguously. No compiler source change was needed on `release/1.0.0`.
