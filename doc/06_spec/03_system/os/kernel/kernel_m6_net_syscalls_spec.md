# @manual: primary

> Purpose: Verify Milestone M6 RV64 socket syscalls (70-76) and bounded network

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# @manual: primary

Purpose: Verify Milestone M6 RV64 socket syscalls (70-76) and bounded network

## At a Glance

| Field | Value |
|-------|-------|
| Category | Hardware & OS |
| Status | Active |
| Source | `test/03_system/os/kernel/kernel_m6_net_syscalls_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Purpose: Verify Milestone M6 RV64 socket syscalls (70-76) and bounded network
interface configuration (syscall 77 `net_if_config`) under container network
isolation and capability enforcement.
Audience: SimpleOS kernel engineers qualifying the RV64 syscall surface.
## Operator workflow
Run this spec with `bin/simple test test/03_system/os/kernel/kernel_m6_net_syscalls_spec.spl`.
Each scenario validates real return values and state transitions in the
bounded interface table and RV64 syscall dispatcher.
## Compatibility and limitations
Host seed-interpreter diagnostic on `thor`; MC/DC evidence is absent. Live
QEMU RV64 NIC hardware traps and board boots are outside this host spec.
# @manual: primary
REQ-OS-KERNEL-M6-NET-001

## Scenarios

### Kernel M6 RV64 Network Syscalls

#### manages network interface configuration via syscall 77 with monotonic generations

- Reset interface table and register eth0 with MTU 1500
- Verify COUNT and initial generation query through RV64 syscall 77
   - Expected: rv64_syscall_handler_state(_sys_args(77u64, 0u64, 4u64, 0u64), sched, ipc, klog).result.value equals `1`
   - Expected: rv64_syscall_handler_state(_sys_args(77u64, idx, 0u64, 0u64), sched, ipc, klog).result.value equals `1`
- Update IPv4, MTU, and link_up and confirm generation increments on each mutation
   - Expected: rv64_syscall_handler_state(_sys_args(77u64, idx, 1u64, 0xC0A80A0Bu32 as u64), sched, ipc, klog).result.value equals `2`
   - Expected: rv64_syscall_handler_state(_sys_args(77u64, idx, 2u64, 1400u64), sched, ipc, klog).result.value equals `3`
   - Expected: rv64_syscall_handler_state(_sys_args(77u64, idx, 3u64, 1u64), sched, ipc, klog).result.value equals `4`
   - Expected: updated.ipv4_addr equals `0xC0A80A0Bu32`
   - Expected: updated.mtu equals `1400u32`
   - Expected: updated.generation equals `4u64`
- Reject unknown interface with -ENOENT and invalid MTU or op with -EINVAL
   - Expected: rv64_syscall_handler_state(_sys_args(77u64, 99u64, 0u64, 0u64), sched, ipc, klog).result.value equals `-2`
   - Expected: rv64_syscall_handler_state(_sys_args(77u64, idx, 2u64, 50u64), sched, ipc, klog).result.value equals `-22`
   - Expected: rv64_syscall_handler_state(_sys_args(77u64, idx, 77u64, 0u64), sched, ipc, klog).result.value equals `-22`


<details>
<summary>Executable SSpec</summary>

Runnable source: 31 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reset interface table and register eth0 with MTU 1500")
net_if_reset_for_test()
val reg = net_if_register("eth0", 0x0A00020Fu32, 0xFFFFFF00u32, 0x0A000202u32, 1500u32, false)
expect(reg.is_ok()).to_be(true)
val idx = reg.unwrap()

var sched = Scheduler.new()
val _task = sched.create_task(0x1000u64, TaskPriority.Normal, CapabilitySet.empty())
sched.schedule()
val ipc = IpcManager.new()
val klog = KernelLog.new(8)

step("Verify COUNT and initial generation query through RV64 syscall 77")
expect(rv64_syscall_handler_state(_sys_args(77u64, 0u64, 4u64, 0u64), sched, ipc, klog).result.value).to_equal(1)
expect(rv64_syscall_handler_state(_sys_args(77u64, idx, 0u64, 0u64), sched, ipc, klog).result.value).to_equal(1)

step("Update IPv4, MTU, and link_up and confirm generation increments on each mutation")
expect(rv64_syscall_handler_state(_sys_args(77u64, idx, 1u64, 0xC0A80A0Bu32 as u64), sched, ipc, klog).result.value).to_equal(2)
expect(rv64_syscall_handler_state(_sys_args(77u64, idx, 2u64, 1400u64), sched, ipc, klog).result.value).to_equal(3)
expect(rv64_syscall_handler_state(_sys_args(77u64, idx, 3u64, 1u64), sched, ipc, klog).result.value).to_equal(4)

val updated = net_if_get(idx).unwrap()
expect(updated.ipv4_addr).to_equal(0xC0A80A0Bu32)
expect(updated.mtu).to_equal(1400u32)
expect(updated.link_up).to_be(true)
expect(updated.generation).to_equal(4u64)

step("Reject unknown interface with -ENOENT and invalid MTU or op with -EINVAL")
expect(rv64_syscall_handler_state(_sys_args(77u64, 99u64, 0u64, 0u64), sched, ipc, klog).result.value).to_equal(-2)
expect(rv64_syscall_handler_state(_sys_args(77u64, idx, 2u64, 50u64), sched, ipc, klog).result.value).to_equal(-22)
expect(rv64_syscall_handler_state(_sys_args(77u64, idx, 77u64, 0u64), sched, ipc, klog).result.value).to_equal(-22)
```

</details>

#### routes RV64 socket syscalls 70-76 through the checked portable owner

- Verify socket creation enforces NetSocketCreate capability before dispatch
   - Expected: rv64_syscall_handler_state(_sys_args(70u64, 2u64, 1u64, 0u64), sched, empty_ipc, klog).result.value equals `-1`
- Verify checked bind/connect/send/recv prechecks reject malformed arguments
   - Expected: rv64_syscall_handler_state(_sys_args(71u64, 3u64, 0u64, 4u64), sched, ipc, klog).result.value equals `-14`
   - Expected: rv64_syscall_handler_state(_sys_args(73u64, 3u64, 0u64, 4u64), sched, ipc, klog).result.value equals `-14`
   - Expected: rv64_syscall_handler_state(_sys_args(75u64, 3u64, 0x10000u64, 2097152u64), sched, ipc, klog).result.value equals `-22`
   - Expected: rv64_syscall_handler_state(_sys_args(76u64, 3u64, 0x10000u64, 2097152u64), sched, ipc, klog).result.value equals `-22`


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify socket creation enforces NetSocketCreate capability before dispatch")
var sched = Scheduler.new()
val caller = sched.create_task(0x1000u64, TaskPriority.Normal, CapabilitySet.empty())
sched.schedule()
val klog = KernelLog.new(8)

val empty_ipc = IpcManager.new()
expect(rv64_syscall_handler_state(_sys_args(70u64, 2u64, 1u64, 0u64), sched, empty_ipc, klog).result.value).to_equal(-1)

var ipc = IpcManager.new()
val minted = ipc.mint_task_capability_set(caller, [
    CapabilityKind.NetSocketCreate,
    CapabilityKind.NetConnect(port: 0u16)
])
expect(minted.is_some()).to_be(true)

val sock = rv64_syscall_handler_state(_sys_args(70u64, 2u64, 1u64, 0u64), sched, ipc, klog).result.value
expect(sock != -38).to_be(true)
expect(sock != -13).to_be(true)
expect(sock != -1).to_be(true)

step("Verify checked bind/connect/send/recv prechecks reject malformed arguments")
expect(rv64_syscall_handler_state(_sys_args(71u64, 3u64, 0u64, 4u64), sched, ipc, klog).result.value).to_equal(-14)
expect(rv64_syscall_handler_state(_sys_args(73u64, 3u64, 0u64, 4u64), sched, ipc, klog).result.value).to_equal(-14)
expect(rv64_syscall_handler_state(_sys_args(75u64, 3u64, 0x10000u64, 2097152u64), sched, ipc, klog).result.value).to_equal(-22)
expect(rv64_syscall_handler_state(_sys_args(76u64, 3u64, 0x10000u64, 2097152u64), sched, ipc, klog).result.value).to_equal(-22)
```

</details>

#### blocks isolated tasks with allow_network false across syscalls 70-77

- Create confined child task with allow_network disabled
- Confirm every network syscall 70 through 77 returns -EACCES (-13)
   - Expected: rv64_syscall_handler_state(_sys_args(sid, 0u64, 0u64, 0u64), sched, ipc, klog).result.value equals `-13`
   - Expected: rv64_syscall_handler_state(_sys_args(77u64, idx, 0u64, 0u64), sched, ipc, klog).result.value equals `-13`
   - Expected: net_if_count() equals `1u64`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create confined child task with allow_network disabled")
net_if_reset_for_test()
val idx = net_if_register("eth0", 0x0A00020Fu32, 0xFFFFFF00u32, 0x0A000202u32, 1500u32, true).unwrap()
val (sched, child) = _confined_nonet_scheduler()
var ipc = IpcManager.new()
val _m = ipc.mint_task_capability_set(child, [CapabilityKind.NetSocketCreate])
val klog = KernelLog.new(8)

step("Confirm every network syscall 70 through 77 returns -EACCES (-13)")
var sid: u64 = 70u64
while sid <= 76u64:
    expect(rv64_syscall_handler_state(_sys_args(sid, 0u64, 0u64, 0u64), sched, ipc, klog).result.value).to_equal(-13)
    sid = sid + 1u64
expect(rv64_syscall_handler_state(_sys_args(77u64, idx, 0u64, 0u64), sched, ipc, klog).result.value).to_equal(-13)
expect(net_if_count()).to_equal(1u64)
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
