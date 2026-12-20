# Kernel G2 Kstack Specification

> Tests covering Kernel G2 — Per-Process Kernel Stacks and Switch Hook.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Kernel G2 Kstack Specification

## Scenarios

### Kernel G2 — Per-Process Kernel Stacks and Switch Hook

#### assigns distinct guarded kernel stacks across create, fork, and reap

- Reset kernel stack pool and create a parent task
   - Expected: parent_kstack & 0xFu64 equals `0u64`
- Verify the guard page sits directly below stack_bottom
   - Expected: kstack_guard_contains(bottom - 1u64) is true
   - Expected: kstack_guard_contains(bottom) is false
- Fork the parent and confirm child gets a distinct kernel stack
   - Expected: child_kstack == parent_kstack is false
   - Expected: kstack_active_count() equals `2u64`
- Exit and reap child to reclaim its stack without allowing double-free
   - Expected: reaped.error equals `0`
   - Expected: kstack_top_for_task(child.id) equals `0u64`
   - Expected: kstack_release_for_task(child.id) is false
   - Expected: kstack_active_count() equals `1u64`


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reset kernel stack pool and create a parent task")
kstack_reset_for_test()
var sched = Scheduler.new()
val parent = sched.create_task(0x1000u64, TaskPriority.Normal, CapabilitySet.full())
val parent_kstack = sched.get_task(parent).unwrap().kernel_stack
expect(parent_kstack).to_be_greater_than(0u64)
expect(parent_kstack & 0xFu64).to_equal(0u64)

step("Verify the guard page sits directly below stack_bottom")
val bottom = parent_kstack - KSTACK_SIZE
expect(kstack_guard_contains(bottom - 1u64)).to_equal(true)
expect(kstack_guard_contains(bottom)).to_equal(false)

step("Fork the parent and confirm child gets a distinct kernel stack")
val child = sched.clone_task(parent)
val child_kstack = sched.get_task(child).unwrap().kernel_stack
expect(child_kstack).to_be_greater_than(0u64)
expect(child_kstack == parent_kstack).to_equal(false)
expect(kstack_active_count()).to_equal(2u64)

step("Exit and reap child to reclaim its stack without allowing double-free")
sched.exit_task_by_id(child, 0)
val reaped = sched.wait_for_collect(parent, child, false)
expect(reaped.error).to_equal(0)
expect(kstack_top_for_task(child.id)).to_equal(0u64)
expect(kstack_release_for_task(child.id)).to_equal(false)
expect(kstack_active_count()).to_equal(1u64)
```

</details>

#### fails closed with -12 when the kernel stack pool is exhausted

- Fill all pool slots
- Verify further allocation fails with -12 and create_task returns id 0
   - Expected: err equals `KSTACK_ERR_NOMEM`
   - Expected: refused.id equals `0u64`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Fill all pool slots")
kstack_reset_for_test()
var i: i32 = 0
while i < KSTACK_POOL_SLOTS:
    val res = kstack_alloc_for_task((i + 1) as u64)
    match res:
        case Ok(top): expect(top).to_be_greater_than(0u64)
        case Err(_): expect(false).to_equal(true)
    i = i + 1

step("Verify further allocation fails with -12 and create_task returns id 0")
var err: i32 = 0
match kstack_alloc_for_task(7777u64):
    case Ok(_): expect(false).to_equal(true)
    case Err(code): err = code
expect(err).to_equal(KSTACK_ERR_NOMEM)

var sched = Scheduler.new()
val refused = sched.create_task(0x2000u64, TaskPriority.Normal, CapabilitySet.full())
expect(refused.id).to_equal(0u64)
```

</details>

#### programs x86 TSS.RSP0 to the incoming task kernel stack on switch

- Create two runnable tasks with valid address spaces
- Dispatch timer tick to preempt current task and verify TSS.RSP0
   - Expected: result.accepted is true
   - Expected: result.decision.task_id equals `next_id.id`
   - Expected: x86_tss_rsp0_current() equals `next_kstack`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create two runnable tasks with valid address spaces")
kstack_reset_for_test()
x86_tss_rsp0_reset_for_test()
var sched = Scheduler.new_bootstrap()
val t1 = sched.create_task(0x1000u64, TaskPriority.Normal, CapabilitySet.full())
val t2 = sched.create_task(0x2000u64, TaskPriority.Normal, CapabilitySet.full())
sched = _prepare_switch_task(sched, t1, 0x100000u64, 1u64)
sched = _prepare_switch_task(sched, t2, 0x200000u64, 10u64)

step("Dispatch timer tick to preempt current task and verify TSS.RSP0")
_ = sched.schedule()
val current_id = sched.get_current()
sched = _prepare_switch_task(sched, current_id, 0x100000u64, 1u64)
val next_id = if current_id.id == t1.id: t2 else: t1
val next_kstack = sched.get_task(next_id).unwrap().kernel_stack

val result = x86_scheduler_timer_tick_dispatch(sched, IpcManager.new(), _empty_context())
expect(result.accepted).to_equal(true)
expect(result.decision.task_id).to_equal(next_id.id)
expect(x86_tss_rsp0_current()).to_equal(next_kstack)
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Hardware & OS |
| Status | Active |
| Source | `test/03_system/os/kernel/kernel_g2_kstack_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering Kernel G2 — Per-Process Kernel Stacks and Switch Hook.
- Kernel G2 — Per-Process Kernel Stacks and Switch Hook

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
