# Orchestrator SSH qualification: instant cgroup OOM kill (unit-less `MemoryMax`) and stringified gateway frame (`rt_stdout_write` on `[u8]`)

- **Date:** 2026-12-07
- **Status:** FIXED (this change); interpreter lane of `rt_stdout_write` still stringifies (see "Remaining gap")
- **Severity:** High — release/1.0.0 TODO rows 487/489 (`caret_configured_ssh_gateway_spec.spl`) were blocked: every qualification run reported `FAIL_OOM ... rc=137 peer_invocations=0`
- **Area:** `scripts/check/run-orchestrator-native-qualification.shs`, `src/runtime/runtime_native.c` (`rt_stdout_write`)

## Defect 1 — `ORCH_QUAL_MEM_MAX=16` capped the runner scope at 16 BYTES

The wrapper passes `MemoryMax=$MEM_MAX` to `systemd-run --user --scope`.
`default_mem_max` returns a unit-suffixed value (`30G`), but a caller-supplied
bare number (`ORCH_QUAL_MEM_MAX=10/16/24`) went through verbatim, and systemd
reads a unit-less `MemoryMax` as **bytes**. The transient scope got
`memory.max=16`; the cgroup OOM killer SIGKILLed the spec runner on its first
allocation.

Evidence (kernel log at the moment of the kill):

```
systemd-run invoked oom-killer ... mem_cgroup_out_of_memory
memory: usage 0kB, limit 0kB, failcnt 18
oom_memcg=.../app.slice/run-<hash>.scope ... Killed process ... (systemd-run)
```

Symptoms that misled the first diagnosis: rc=137 ("OOM") ~50 s in on every
runner (the ~50 s was the wrapper's selftest; the runner died instantly), an
empty spec log, `peer_invocations=0`, and no process-tree RSS growth (the
runner never lived long enough to appear in a 2 s `ps` sample). Runner- and
cap-independent because the cap value itself was the poison.

**Fix:** a bare-number `ORCH_QUAL_MEM_MAX` is normalized to GiB
(`MEM_MAX="${MEM_MAX}G"`); selftest case 3f proves a bare `2` no longer kills
the runner (it reproduced the exact production signature before the fix).

## Defect 2 — `rt_stdout_write` printed `[u8]` arrays as `[76, 71, ...]`

With the OOM fixed, the spec reached the SSH round trip and still failed:
`{code: server-ssh-process-failed, kind: server-command-error, ...}`.

`server_gateway_stdio_write_v1` writes the binary `LGW1` response frame via
`Stdout.write(chunk: [u8])` → `extern rt_stdout_write(data: [u8])`. The C
implementation only unwrapped *strings*; any other value fell through to
`rt_core_print_value_to`, which writes the **display form** of the array
(ASCII `[76, 71, 87, 49, ...]`) and returns 0. The peer therefore emitted a
stringified frame, the relay saw `written (0) <= 0`, and
`orchestrator_gateway_stdio_v1` exited 2; the client rejected the transport
receipt. Captured peer stdout for a 367-byte receipt: 2516 bytes of decimal
text.

**Fix:** `rt_stdout_write` now writes `[u8]` payloads raw — `FLAG_BYTES`
arrays byte-for-byte, plain arrays one validated 0..255 value per 64-bit slot
(same packing contract as `rt_io_socket_send_nosigpipe`). Contract coverage in
`test/01_unit/lib/nogc_sync_mut/io/stdio_pipe_facade_contract_spec.spl`.

## Remaining gap (recorded, not fixed here)

The Rust seed *interpreter* routes `rt_stdout_write` through its io/print
handlers and still stringifies byte arrays (`simple run` probe on the pinned
2026-12-06 seed prints `[76, 71, 87, 49, 10]`). Pinned seeds cannot be fixed
retroactively; the qualification peer is a native build and picks up the C
fix on rebuild. Interpreted specs must not use `Stdout.write([u8])` for
binary frames until the interpreter extern matches the native lane
(`src/compiler_rust` interpreter externs, see
`extern_drift_tests.rs` "interp routes output through io/ print handlers").
