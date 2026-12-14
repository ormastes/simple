# Strict Ownership Preflight and Native Lifecycle Gate Specification

> Integration check running a real `@no_gc(strict)` short-borrow + lease +

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Strict Ownership Preflight and Native Lifecycle Gate Specification

Integration check running a real `@no_gc(strict)` short-borrow + lease +

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/02_integration/compiler/borrow/strict_preflight_native_gate_spec.spl` |
| Updated | 2026-12-14 |
| Generator | `simple spipe-docgen` (Simple) |

Integration check running a real `@no_gc(strict)` short-borrow + lease +
call-scoped runtime pin program through BOTH `P1-seed-interpreter` and
`P3-llvm-aot` (`rc.75 native-build`) via `engine_differential_runner`, and
verifying fail-closed driver rejection on an invalid strict module (`BOR-18..22`, `BOR-26`).

@cover src/lib/nogc_sync_mut/ptr/pin.spl
@cover src/lib/nogc_sync_mut/ptr/lease.spl
@cover src/compiler/80.driver/driver_hir_pipeline_support.spl

## Scenarios

### Strict Preflight and Native Lifecycle Gate
_Verifies P1/P3 parity for strict pinning + leases and fail-closed rejection._

#### executes strict short-borrow, lease, and pin lifecycles identically on P1 and P3 native

- Run strict program on P1-seed-interpreter and P3-llvm-aot (rc.75)
   - Expected: report.mismatch_reason equals ``
   - Expected: report.parity_ok is true
   - Expected: report.outcomes.len() equals `2`
   - Expected: report.outcomes[1].artifact_sha256.len() equals `64`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run strict program on P1-seed-interpreter and P3-llvm-aot (rc.75)")
val expected = "s1=42,s2=2,l=105,rel=true,pok=57,perr=true,prel=true,blk=1"
val report = run_differential_source_with_roots_v1(
    _native_gate_strict_source(),
    0,
    expected,
    default_p1_p3_engines_v1(),
    ["src/lib/nogc_sync_mut/ptr"]
)
expect(report.mismatch_reason).to_equal("")
expect(report.parity_ok).to_equal(true)
expect(report.outcomes.len()).to_equal(2)
expect(report.outcomes[1].artifact_sha256.len()).to_equal(64)
```

</details>

#### refuses execution entry when a strict dependency fails ownership preflight

- Assemble strict invalid dependency + legacy entry and assert BorrowError before run
   - Expected: admit_ctx.error_count_value equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 34 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Assemble strict invalid dependency + legacy entry and assert BorrowError before run")
val entry_src = "fn main() -> i64:\n    print(\"OWNERSHIP-ENTRY-MUST-NOT-RUN\")\n    0\n"
val bad_src = "@no_gc(strict)\nfn main() -> i64:\n    val owner = [1, 2]\n    val moved = owner\n    owner[0]\n"
val ep = parse_full_frontend(entry_src, "testdata/entry_gate.spl", "entry_gate", Logger(level: 0))
val bp = parse_full_frontend(bad_src, "testdata/bad_dep.spl", "bad_dep", Logger(level: 0))
val srcs = [
    SourceFile(path: "testdata/entry_gate.spl", content: entry_src, module_name: "entry_gate"),
    SourceFile(path: "testdata/bad_dep.spl", content: bad_src, module_name: "bad_dep")
]
val reg = module_surfaces_from_test_modules({"entry_gate": ep, "bad_dep": bp}, srcs).unwrap()
var le = HirLowering.with_filename("testdata/entry_gate.spl")
le.module_surfaces = reg
var lb = HirLowering.with_filename("testdata/bad_dep.spl")
lb.module_surfaces = reg
val he: HirModule = le.lower_module(ep)
val hb: HirModule = lb.lower_module(bp)

var opts = driver_core_compile_options_default()
opts.mode = CompileMode.Interpret
val admit_ctx = CompileContext.create(opts)
admit_ctx.hir_modules = {"bad_dep": hb}
admit_ctx.validation_module_array = [hb]
driver_admit_nogc_param_effects_v1(admit_ctx, reg.surfaces)
expect(admit_ctx.error_count_value).to_equal(0)

var driver = CompilerDriver.create(opts)
driver.ctx.hir_modules["entry_gate"] = he
driver.ctx.hir_modules["bad_dep"] = admit_ctx.hir_modules["bad_dep"]
driver.ctx.nogc_source_authorities = admit_ctx.nogc_source_authorities
driver.ctx.sources = srcs
match driver.interpret_pipeline():
    case CompileResult.BorrowError(errors):
        expect(errors.join("\n")).to_contain("Use of moved value")
    case _: fail("invalid strict dependency must refuse execution before entry runs")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 2 |
| Active scenarios | 2 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
