# Plan 8 Wave 4 Native ABI, Optimization Parity, and Codegen Differential Spec

> Covers CG-01..06, CG-10, CG-12, CG-14, CG-15, CG-18:

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Plan 8 Wave 4 Native ABI, Optimization Parity, and Codegen Differential Spec

Covers CG-01..06, CG-10, CG-12, CG-14, CG-15, CG-18:

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/02_integration/compiler/backend/plan8_p3_native_abi_opt_differential_spec.spl` |
| Updated | 2026-12-14 |
| Generator | `simple spipe-docgen` (Simple) |

Covers CG-01..06, CG-10, CG-12, CG-14, CG-15, CG-18:
1. Differential parity across P1-seed-interpreter and P3-llvm-aot (`rc.75`) at
   `--opt-level=none`, `standard`, and `aggressive` over one consolidated ABI &
   regression corpus (both inline if/else or-chain bool values, enum nil payload,
   `[u8]` value inequality, `me` receiver field writeback, structs, UTF-8 text).
2. Local `clang` C ABI layout oracle checking `uint8_t` bool, `int64_t` offsets,
   and struct alignment on host Windows x86_64 MSVC.
3. Fail-closed refusal on unsupported backend (no silent fallback) and calibrated
   nonzero native exit verification.

## Scenarios

### Plan 8 Wave 4 Native ABI, Opt-Level Parity, and Codegen Differential Gate

#### achieves bit-identical parity across P1 and P3 rc.75 none/standard/aggressive opt levels

- Run CG-01..06, CG-12, CG-15, CG-18 regression corpus across P1 and P3 opt matrix
   - Expected: p1 != "" is true
   - Expected: p3 != "" is true
   - Expected: report.mismatch_reason equals ``
   - Expected: report.parity_ok is true
   - Expected: report.outcomes.len() equals `4`
   - Expected: report.outcomes[1].artifact_sha256.len() equals `64`
   - Expected: report.outcomes[2].artifact_sha256.len() equals `64`
   - Expected: report.outcomes[3].artifact_sha256.len() equals `64`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run CG-01..06, CG-12, CG-15, CG-18 regression corpus across P1 and P3 opt matrix")
val p1 = resolve_p1_seed_binary_v1()
val p3 = resolve_p3_compiler_binary_v1()
expect(p1 != "").to_equal(true)
expect(p3 != "").to_equal(true)
val engines = [
    DiffEngineConfigV1(engine_id: "P1-seed-interpreter", kind: "interpreter", binary_path: p1, backend: "", opt_level: ""),
    DiffEngineConfigV1(engine_id: "P3-llvm-aot-none", kind: "native-build", binary_path: p3, backend: "llvm", opt_level: "none"),
    DiffEngineConfigV1(engine_id: "P3-llvm-aot-standard", kind: "native-build", binary_path: p3, backend: "llvm", opt_level: "standard"),
    DiffEngineConfigV1(engine_id: "P3-llvm-aot-aggressive", kind: "native-build", binary_path: p3, backend: "llvm", opt_level: "aggressive")
]
val expected_stdout = "bt=true|bf=false|e=-7:25|ne=false:true|me=22|ok-utf8"
val report = run_differential_source_v1(_native_abi_corpus_source(), 0, expected_stdout, engines)
expect(report.mismatch_reason).to_equal("")
expect(report.parity_ok).to_equal(true)
expect(report.outcomes.len()).to_equal(4)
expect(report.outcomes[1].artifact_sha256.len()).to_equal(64)
expect(report.outcomes[2].artifact_sha256.len()).to_equal(64)
expect(report.outcomes[3].artifact_sha256.len()).to_equal(64)
```

</details>

#### verifies C ABI layout and bool representation via independent host clang oracle

- Compile and execute host clang C ABI probe covering bool uint8_t and struct field offsets
   - Expected: dir_create_all(scope) is true
   - Expected: file_write(c_path, c_lines.join("\n") + "\n") is true
   - Expected: cc as i64 equals `0`
   - Expected: file_exists(exe_path) is true
   - Expected: rc as i64 equals `0`
   - Expected: ro.trim() equals `sz_b=1|sz_i64=8|sz_p=16|off_v=8`


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Compile and execute host clang C ABI probe covering bool uint8_t and struct field offsets")
val pid = getpid()
val scope = "build/tmp/cabi-" + pid.to_text()
expect(dir_create_all(scope)).to_equal(true)
val c_path = scope + "/abi_probe.c"
val exe_path = scope + "/abi_probe.exe"
val c_lines = [
    "#include <stdio.h>",
    "#include <stdint.h>",
    "#include <stddef.h>",
    "#include <stdbool.h>",
    "struct Pair { bool flag; int64_t value; };",
    "int main(void) {",
    "  printf(\"sz_b=%zu|sz_i64=%zu|sz_p=%zu|off_v=%zu\\n\",",
    "    sizeof(bool), sizeof(int64_t), sizeof(struct Pair), offsetof(struct Pair, value));",
    "  return 0;",
    "}"
]
expect(file_write(c_path, c_lines.join("\n") + "\n")).to_equal(true)
val (co, ce, cc) = process_run_timeout("clang", [c_path, "-o", exe_path], 60000)
expect(cc as i64).to_equal(0)
expect(file_exists(exe_path)).to_equal(true)
val (ro, re, rc) = process_run_timeout(exe_path, [], 30000)
val _rm = dir_remove_all(scope)
expect(rc as i64).to_equal(0)
expect(ro.trim()).to_equal("sz_b=1|sz_i64=8|sz_p=16|off_v=8")
```

</details>

#### verifies CG-10 unsupported backend fails closed and CG-14 nonzero exit calibrates failure

- Confirm nonexistent backend refuses compilation with zero silent fallback
   - Expected: bad_rep.parity_ok is false
   - Expected: bad_rep.outcomes[0].build_exit_code != 0 is true
- Verify nonzero exit calibration across P1 and P3 native-build
   - Expected: nz_rep.mismatch_reason equals ``
   - Expected: nz_rep.parity_ok is true
   - Expected: false_zero.parity_ok is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Confirm nonexistent backend refuses compilation with zero silent fallback")
val p3 = resolve_p3_compiler_binary_v1()
val p1 = resolve_p1_seed_binary_v1()
val ok_src = "fn main() -> i64:\n    print(\"nz\")\n    7\n"
val bad_backend = [
    DiffEngineConfigV1(engine_id: "P3-bad-backend", kind: "native-build", binary_path: p3, backend: "nonexistent_backend", opt_level: "none")
]
val bad_rep = run_differential_source_v1(ok_src, 7, "nz", bad_backend)
expect(bad_rep.parity_ok).to_equal(false)
expect(bad_rep.outcomes[0].build_exit_code != 0).to_equal(true)

step("Verify nonzero exit calibration across P1 and P3 native-build")
val exit7_engines = [
    DiffEngineConfigV1(engine_id: "P1-seed-interpreter", kind: "interpreter", binary_path: p1, backend: "", opt_level: ""),
    DiffEngineConfigV1(engine_id: "P3-llvm-aot", kind: "native-build", binary_path: p3, backend: "llvm", opt_level: "none")
]
val nz_rep = run_differential_source_v1(ok_src, 7, "nz", exit7_engines)
expect(nz_rep.mismatch_reason).to_equal("")
expect(nz_rep.parity_ok).to_equal(true)
val false_zero = run_differential_source_v1(ok_src, 0, "nz", [exit7_engines[1]])
expect(false_zero.parity_ok).to_equal(false)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
