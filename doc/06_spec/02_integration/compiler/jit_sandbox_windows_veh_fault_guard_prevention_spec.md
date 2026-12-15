# Windows JIT Sandbox VEH Fault Guard Prevention Specification

> Purpose: prevents regression of the Windows `_WIN32` fault-guard invariants in

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Windows JIT Sandbox VEH Fault Guard Prevention Specification

Purpose: prevents regression of the Windows `_WIN32` fault-guard invariants in

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/02_integration/compiler/jit_sandbox_windows_veh_fault_guard_prevention_spec.spl` |
| Updated | 2026-12-15 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Purpose: prevents regression of the Windows `_WIN32` fault-guard invariants in
`src/compiler_rust/compiler/csrc/jit_sandbox_trampoline.c`: stack-overflow
guard page restoration (`SetThreadStackGuarantee` + `_resetstkoflw()`),
SEH unwind bypass (`spl_sandbox_disable_seh_unwind`), and GCC/MSVC panic
exception interception (`0x20474343u` and `0xE06D7363u`).
Audience: Rust compiler runtime maintainers and CI regression reviewers.

## Scenarios

### Windows JIT sandbox VEH fault guard prevention

#### preserves stack overflow recovery, SEH unwind bypass, and Rust panic exception interception

**Manual warnings:**
- invalid manual visibility metadata: # @manual scenario evidence (expected show, folded, detail, or skip)


- Read jit_sandbox_trampoline.c and assert stack-overflow and SEH/panic recovery guards


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PLAN10-W3-JIT-VEH-PREVENT
step("Read jit_sandbox_trampoline.c and assert stack-overflow and SEH/panic recovery guards")
expect(file_exists(TRAMPOLINE_C)).to_be(true)
val c_src = file_read_text(TRAMPOLINE_C)
expect(c_src).to_contain("SetThreadStackGuarantee")
expect(c_src).to_contain("_resetstkoflw()")
expect(c_src).to_contain("spl_sandbox_disable_seh_unwind")
expect(c_src).to_contain("spl_sandbox_apply_jump_buffer_to_context")
expect(c_src).to_contain("SPL_WIN_GCC_UNWIND_EXCEPTION 0x20474343u")
expect(c_src).to_contain("SPL_WIN_MSVC_CXX_EXCEPTION 0xE06D7363u")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 1 |
| Active scenarios | 1 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
