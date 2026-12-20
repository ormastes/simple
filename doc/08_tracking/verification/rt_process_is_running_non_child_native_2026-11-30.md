# Native C process-liveness verification

Tracker record `rt_process_is_running_lane_drift_non_child_pid_2026-11-26`
remains `fix-implemented-verification-pending`. It already records the
Rust runtime unit and seed JIT checks. This run supplies the missing direct
native core-C execution on Linux and Windows.

## Source and execution

Release source was `fa7d65a18bb95aed8845ee79a7d734b8a1e29fa0`.
The tested `src/runtime/runtime_process.c` Git blob was
`c88f08610c58b217c1c15c386f1a436cb42187b7`, with SHA-256
`3bb5bc2ce0ea52e69046fdd39dd0e556e65363d0354ee59f310abb914f9e7b95`.
Both binaries linked its `SIMPLE_CORE_C_STANDALONE` implementation.
Symbol inspection found a defined text symbol `rt_process_is_running`
in the ELF and PE outputs.

Linux used GNU 13.3.0 for x86_64 Linux under WSL 2 and linked the production
translation unit with section garbage collection. Windows 11 used Clang
23.1.2 targeting `x86_64-w64-windows-gnu`. The PE link used the actual
core-C owners for native, legacy core, process, memory, SIMD dispatch,
SIMD UTF-8, owned process, memory tracking and process tree. It used the
system import libraries including WinHTTP.

The controller launched two sibling processes. One remained blocked on a
private stdin pipe throughout the probe. The other exited zero and the
controller reaped it before starting the probe. The probe called the
production symbol with its own PID, the live sibling's PID, the reaped
sibling's PID, zero and negative one. The controller checked the live
sibling before and after the probe, then closed its pipe and waited for
its exit.

| Input | Expected | Linux ELF | Windows PE |
| --- | --- | --- | --- |
| Own live PID | true | true | true |
| Live sibling PID, outside the probe's child set | true | true | true |
| Reaped sibling PID | false | false | false |
| Zero PID | false | false | false |
| Negative PID | false | false | false |

## Retained evidence

| Artifact | SHA-256 |
| --- | --- |
| Linux executable | `a0dd4cc9c590ffcb8e62500e00b0f3c5ddf3b0c61b38f4efa11a46e16984370d` |
| Linux execution transcript | `5d1deb2b7d8c4fff24cb934464c054915d2d7c0ec6620f6cb1013849efff74b0` |
| Windows executable | `8ecbe8faf5002c5beb612e887045602ef92641589059aea7945cb0faff69b46c` |
| Windows execution transcript | `475abf3380f6ddc3259d056ed4bebbb0af7b4b5e90da23d869de2aa93bc011b9` |
| Native probe C source | `accdb157fc2b94da3e52cbb9d210a7dbc7e23bea2ac0f06e2ac8c982e6d4c48d` |
| Probe controller | `5b53dcb3bedbe6956ef239d9d2ec6fbc7246ceace3c852ab67310254f1e016dd` |

Compile, link and execution exited zero on both hosts. The dedicated SSpec
and source-matched admitted Simple caller verification remain pending.
