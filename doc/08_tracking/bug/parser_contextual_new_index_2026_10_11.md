# Contextual new identifier indexing emits unsupported allocation AST

Status: OPEN. Canonical bug ID: `parser_contextual_new_index_2026_10_11`. GitHub: https://github.com/ormastes/simple/issues/3000

Original failure: new[index] follows allocation parsing because contextual keyword lookahead omits LBRACKET; EXPR_NEW tag50 lacks bridge lowering. Dot access was not the defect.

Workaround commits:

- `d9719ec822307887511eb3637f35a3b4fc48f8d5`; recovery parent `f25bf97f47c021359e5321e1c8ae0b584d1cce4f` (review only).

Current qualification: C36 affected source HIR7/MIR7/native7 PASS; ARM ELF183 123144bytes SHA256cb00e8c8b1ccecf28560992b786fc9d25e1d91d3bddcbb66716c44862cb7d4d1. Behavioral unit spec not executed.

Producer: `5315b60ff617fd4595390609e89bcd8530204c4595fc7b2f28b32e5b7a40f235`. Source integration before annotations: `f7fdafdea3b251b4fa6f84b7203bd319cce8bc6c`.

Evidence: `/home/yoon/dev/simple-bootstrap-c06-20261011/build/native_probe/phase3-whole-20261011-c06/manual-affected-source-objects-c36-reviewed-fixes/semantic-facet/result.json`.

Reproducing/prevention source: `src/compiler/00.common/cache_contract/semantic_facet_manifest_v1.spl`.

Background fix owner and removal condition: Parser contextual keyword/index owner. Restore six renamed bindings only after original new[index] and legitimate new-allocation disambiguation regressions pass native lowering.

These are temporary source workarounds, not underlying fixes. Keep the DB and GitHub bug open. Apply and qualify a permanent owner repair and original-form tests before a separate narrow retirement commit. Root fixes for tracker APIs (#2998), missing imports (#3008/#3009), and the #3012 source group are not relabeled as workarounds here.

Provenance mapping and landing status: Workaround provenance: d9719ec822307887511eb3637f35a3b4fc48f8d5 -> d9719ec822307887511eb3637f35a3b4fc48f8d5 (stable patch-id equal; both UNLANDED on checked release). Release checked 95c12f073ffefa99ac774264beeedd68a47e7676. Add actual reachable landed commit/PR link after source landing; original branch SHA is not a release claim.

Exact qualified/failing source attribution: Affected ARM object source aeb2517fac0a3f287aed4347d75235ac8976161d includes d9719ec822307887511eb3637f35a3b4fc48f8d5; behavioral spec unexecuted.

Traceability annotation base: `64b8854eaa6eee9470470ddbcef5fa2165902d13`. No earlier source or retained build evidence was modified; native qualifications remain bound to their exact sources above.

**Triage 2026-11-03 (group C):** root fix landed: `ad6ec58497a` (parser tracks locally proven contextual `new` bindings, `parser_lexical_has_new_value`). `parser_contextual_new_scope_spec` under bin/simple.exe: 19/22 pass; the 3 failures are `do:` block flat-bridge tag=44 and typed-var-without-initializer (seed/interp gaps, not `new[index]`). Status: fix-implemented-verification-pending; workaround retirement after stage3.

**Measurement 2026-11-05 (release/1.0.0 tip, agent batch W2-C, no re-fix):** re-ran `parser_contextual_new_scope_spec.spl` on the refreshed 2026-11-05 seed (`./bin/simple test ... --no-session-daemon`). Result unchanged: 19/22 pass, same 3 examples red — "blocks opaque imported shadow authority inside a block then restores the parameter" (`do:` block flat-bridge tag), "admits the supported typed var without an explicit initializer", "restores an outer binding after a nested block shadows it". Failures persist exactly as triaged 2026-11-03; no source change made by this measurement.

## Native phase 1 reproduction (2026-11-30)

The Linux x86-64 phase 1 handoff from source `7cfd4e7b6f11bab19a14992aeab65ff82c878871` built the original contextual index with `native-build`. Its compiler SHA-256 was `aebe74742803efdca265b0a79815b14bb1806c37fa48e655a3e8b6f0f544dacf`. The probe used an isolated cache and runtime sources from the compiler's exact revision. The primary-expression and statement-parser blobs matched release `7e148a1151581e20ebde0c3ee5e8ccf41cc0a45b`. [Published phase 1 handoff](https://github.com/ormastes/simple/actions/runs/46263828321/artifacts/15312643098)

```simple
fn pick(new: [i64], index: i64) -> i64:
    new[index]

fn main():
    print pick([11, 29, 53], 1)
```

The compiler lowered the module, emitted one native object and linked the executable. The executable exited successfully and printed `29`. Its SHA-256 was `845dd701c78fd65d2e62e43408829c405e9136dfac7da347d534c209b08a3fdd`. The full contextual-allocation suite and Stage 3 qualification for retiring the workaround remain pending.
