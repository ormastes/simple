# Windows JIT Sandbox VEH Fault Guard Reproducer Contract

> Purpose: verifies that the Windows `_WIN32` fault-guard branch in

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Windows JIT Sandbox VEH Fault Guard Reproducer Contract

Purpose: verifies that the Windows `_WIN32` fault-guard branch in

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/02_integration/compiler/jit_sandbox_windows_veh_fault_guard_reproducer_spec.spl` |
| Updated | 2026-12-15 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Purpose: verifies that the Windows `_WIN32` fault-guard branch in
`src/compiler_rust/compiler/csrc/jit_sandbox_trampoline.c` is no longer a stub
that aborts the host test process on access violations, division by zero,
stack overflows, or panic unwinds, and pins the Plan 10 W3 MSVC `clang-cl`
standalone trampoline selfcheck receipt and quiet-host `cargo test` blocker.
Audience: Rust compiler runtime maintainers and Windows verification owners.

## Scenarios

### Windows JIT sandbox VEH fault guard reproducer contract

#### replaces the Windows fault guard stub with AddVectoredExceptionHandler and SIGABRT handling

**Manual warnings:**
- invalid manual visibility metadata: # @manual scenario evidence (expected show, folded, detail, or skip)


- Read jit_sandbox_trampoline.c and verify _WIN32 fault guard installation
- Verify W3 receipt records MSVC clang-cl standalone selfcheck pass and cargo OOM blocker


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PLAN10-W3-JIT-VEH-REPRO
step("Read jit_sandbox_trampoline.c and verify _WIN32 fault guard installation")
expect(file_exists(TRAMPOLINE_C)).to_be(true)
val c_src = file_read_text(TRAMPOLINE_C)
expect(c_src).to_contain("AddVectoredExceptionHandler(1, spl_sandbox_veh)")
expect(c_src).to_contain("EXCEPTION_ACCESS_VIOLATION")
expect(c_src).to_contain("EXCEPTION_STACK_OVERFLOW")
expect(c_src).to_contain("EXCEPTION_INT_DIVIDE_BY_ZERO")
expect(c_src).to_contain("signal(SIGABRT, spl_sandbox_abort)")

step("Verify W3 receipt records MSVC clang-cl standalone selfcheck pass and cargo OOM blocker")
expect(file_exists(RECEIPT_MD)).to_be(true)
val receipt = file_read_text(RECEIPT_MD)
expect(receipt).to_contain("PASS trampoline_msvc_selfcheck: 6 cases")
expect(receipt).to_contain("rustc-LLVM ERROR: out of memory")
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
