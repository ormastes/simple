# Kernel G6 Cred Dac Signals Specification

> Tests covering Kernel G6 — credentials and VFS DAC enforcement, Kernel G6 — per-process signal isolation and process groups, Kernel G6 — POSIX contract honesty.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Kernel G6 Cred Dac Signals Specification

## Scenarios

### Kernel G6 — credentials and VFS DAC enforcement

#### drops root privileges irreversibly and denies unauthorized VFS open with EACCES

- Drop root credentials to uid/gid 1000 and verify escalation is rejected
   - Expected: cred_is_root(alice) is false
   - Expected: cred_drop_privileges(alice, 0u32, 0u32).is_err() is true
- Propagate alice credentials into TaskSecurity and confirm fork inheritance
   - Expected: child_sec.euid equals `1000u32`
   - Expected: child_sec.egid equals `1000u32`
- Mount a 0600 file owned by alice and deny open by bob with EACCES
   - Expected: vfs.mount("/", "g6mock", "", false, G6MockFs.new(1000u32, 1000u32, 0o600u16)).is_ok() is true
   - Expected: bob_open.is_err() is true
- Confirm alice and root can open the 0600 file
   - Expected: vfs.open("/private.key", ro).is_ok() is true
   - Expected: vfs.open("/private.key", ro).is_ok() is true
   - Expected: dac_check_access(root, 1000u32, 1000u32, 0o600u16, false, false, true) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Drop root credentials to uid/gid 1000 and verify escalation is rejected")
val root = root_credentials()
val alice = cred_drop_privileges(root, 1000u32, 1000u32).unwrap()
expect(cred_is_root(alice)).to_equal(false)
expect(cred_drop_privileges(alice, 0u32, 0u32).is_err()).to_equal(true)

step("Propagate alice credentials into TaskSecurity and confirm fork inheritance")
val parent_sec = task_security_with_credentials(default_task_security(TaskId(id: 50u64)), alice)
val child_sec = task_security_fork(parent_sec, TaskId(id: 51u64))
expect(child_sec.euid).to_equal(1000u32)
expect(child_sec.egid).to_equal(1000u32)

step("Mount a 0600 file owned by alice and deny open by bob with EACCES")
var vfs = VfsManager.new()
expect(vfs.mount("/", "g6mock", "", false, G6MockFs.new(1000u32, 1000u32, 0o600u16)).is_ok()).to_equal(true)
val ro = FileFlags(read: true, write: false, append: false, create: false, truncate: false, directory: false)
vfs.set_caller_credentials(user_credentials(2000u32, 2000u32))
val bob_open = vfs.open("/private.key", ro)
expect(bob_open.is_err()).to_equal(true)
expect(bob_open.unwrap_err()).to_contain("EACCES")

step("Confirm alice and root can open the 0600 file")
vfs.set_caller_credentials(alice)
expect(vfs.open("/private.key", ro).is_ok()).to_equal(true)
vfs.set_caller_credentials(root)
expect(vfs.open("/private.key", ro).is_ok()).to_equal(true)
expect(dac_check_access(root, 1000u32, 1000u32, 0o600u16, false, false, true)).to_equal(false)
```

</details>

### Kernel G6 — per-process signal isolation and process groups

#### isolates per-PID signals and enforces SIGKILL/SIGSTOP and PGID/SID semantics

- Register a session leader and two children in the per-process signal table
   - Expected: sigtable_register_process(10u64, 0u64) is true
   - Expected: sigtable_register_process(11u64, 10u64) is true
   - Expected: sigtable_register_process(12u64, 10u64) is true
- Verify SIGKILL/SIGSTOP cannot be caught or blocked while SIGTERM respects masks
   - Expected: sigtable_sigaction(11u64, SIGTABLE_SIGKILL, SIGTABLE_IGN).is_err() is true
   - Expected: sigtable_sigprocmask(11u64, SIGTABLE_BLOCK, (1u64 << 15) | (1u64 << (SIGTABLE_SIGKILL as u64))).is_ok() is true
   - Expected: sigtable_send(11u64, 15).unwrap() is true
   - Expected: sigtable_send(11u64, SIGTABLE_SIGKILL).unwrap() is true
   - Expected: sigtable_deliver_next(11u64) equals `SIGTABLE_SIGKILL`
   - Expected: sigtable_deliver_next(11u64) equals `0`
- Move children into a separate process group and verify kill_pgid isolation
   - Expected: sigtable_setpgid(11u64, 11u64).unwrap() equals `11u64`
   - Expected: sigtable_setpgid(12u64, 11u64).unwrap() equals `11u64`
   - Expected: sigtable_getpgid(12u64).unwrap() equals `11u64`
   - Expected: sigtable_kill_pgid(11u64, 10).unwrap() equals `2u64`
   - Expected: sigtable_deliver_next(10u64) equals `0`
   - Expected: sigtable_deliver_next(11u64) equals `10`
   - Expected: sigtable_deliver_next(12u64) equals `10`
   - Expected: sigtable_setsid(12u64).unwrap() equals `12u64`
   - Expected: sigtable_send(12u64, SIGTABLE_SIGSTOP).unwrap() is true
   - Expected: sigtable_deliver_next(12u64) equals `SIGTABLE_SIGSTOP`


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Register a session leader and two children in the per-process signal table")
sigtable_reset_for_test()
expect(sigtable_register_process(10u64, 0u64)).to_equal(true)
expect(sigtable_register_process(11u64, 10u64)).to_equal(true)
expect(sigtable_register_process(12u64, 10u64)).to_equal(true)

step("Verify SIGKILL/SIGSTOP cannot be caught or blocked while SIGTERM respects masks")
expect(sigtable_sigaction(11u64, SIGTABLE_SIGKILL, SIGTABLE_IGN).is_err()).to_equal(true)
expect(sigtable_sigprocmask(11u64, SIGTABLE_BLOCK, (1u64 << 15) | (1u64 << (SIGTABLE_SIGKILL as u64))).is_ok()).to_equal(true)
expect(sigtable_send(11u64, 15).unwrap()).to_equal(true)
expect(sigtable_send(11u64, SIGTABLE_SIGKILL).unwrap()).to_equal(true)
expect(sigtable_deliver_next(11u64)).to_equal(SIGTABLE_SIGKILL)
expect(sigtable_deliver_next(11u64)).to_equal(0)

step("Move children into a separate process group and verify kill_pgid isolation")
expect(sigtable_setpgid(11u64, 11u64).unwrap()).to_equal(11u64)
expect(sigtable_setpgid(12u64, 11u64).unwrap()).to_equal(11u64)
expect(sigtable_getpgid(12u64).unwrap()).to_equal(11u64)
expect(sigtable_kill_pgid(11u64, 10).unwrap()).to_equal(2u64)
expect(sigtable_deliver_next(10u64)).to_equal(0)
expect(sigtable_deliver_next(11u64)).to_equal(10)
expect(sigtable_deliver_next(12u64)).to_equal(10)
expect(sigtable_setsid(12u64).unwrap()).to_equal(12u64)
expect(sigtable_send(12u64, SIGTABLE_SIGSTOP).unwrap()).to_equal(true)
expect(sigtable_deliver_next(12u64)).to_equal(SIGTABLE_SIGSTOP)
```

</details>

### Kernel G6 — POSIX contract honesty

#### reports process_groups as unsupported until kernel syscall wiring lands

- Verify contract honesty violations remain empty and status stays fail-closed
   - Expected: facility_status("process_groups") equals `unsupported`
   - Expected: honesty_violations().len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify contract honesty violations remain empty and status stays fail-closed")
expect(facility_status("process_groups")).to_equal("unsupported")
expect(honesty_violations().len()).to_equal(0)
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Hardware & OS |
| Status | Active |
| Source | `test/03_system/os/kernel/kernel_g6_cred_dac_signals_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering Kernel G6 — credentials and VFS DAC enforcement, Kernel G6 — per-process signal isolation and process groups, Kernel G6 — POSIX contract honesty.
- Kernel G6 — credentials and VFS DAC enforcement
- Kernel G6 — per-process signal isolation and process groups
- Kernel G6 — POSIX contract honesty

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
