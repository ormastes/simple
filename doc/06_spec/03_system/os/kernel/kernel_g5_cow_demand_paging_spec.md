# Kernel G5 Cow Demand Paging Specification

> Tests covering Kernel G5 — COW fault & error-code dispatch, Kernel G5 — Demand paging & stack auto-grow.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Kernel G5 Cow Demand Paging Specification

## Scenarios

### Kernel G5 — COW fault & error-code dispatch

#### isolates a COW write fault with copied data and clears COW flag

**Manual warnings:**
- invalid manual visibility metadata: # @manual scenario evidence (expected show, folded, detail, or skip)


- Map a read-only shared page with COW flag, then dispatch a user write fault
   - Expected: res.code equals `0`
   - Expected: res.action equals `cow`
   - Expected: res.space.areas[0].flags & VMA_COW equals `0u32`
   - Expected: mmio_read64(new_pa) equals `0x1122334455667788u64`


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-KERNEL-G5-COW-PF-001
step("Map a read-only shared page with COW flag, then dispatch a user write fault")
var space = _g5_fresh_space(101u64)
val vaddr: u64 = 0x500000u64
val old_pa = pmm_alloc_page_raw()
mmio_write64(old_pa, 0x1122334455667788u64)
val as_handle = AddressSpace(phys_root: space.pml4, id: space.id)
expect(vmm_map_page_in(as_handle, VirtAddr(addr: vaddr), PhysAddr(addr: old_pa), VmFlags(bits: 37))).to_be(true)
space = vma_add(space, VmArea(
    start: vaddr,
    len: PAGE_SIZE,
    kind: VMA_ANON,
    flags: VMA_READ | VMA_WRITE | VMA_COW,
    backing: 0u64,
    backing_offset: 0u64
)).space

val res = vmm_dispatch_page_fault(space, vaddr, PF_ERR_PRESENT | PF_ERR_WRITE | PF_ERR_USER)
expect(res.code).to_equal(0)
expect(res.action).to_equal("cow")
expect(res.space.areas[0].flags & VMA_COW).to_equal(0u32)
expect(res.space.areas[0].flags & VMA_WRITE).to_be_greater_than(0u32)
val new_pte = vmm_read_pte_in(as_handle, VirtAddr(addr: vaddr))
val new_pa = new_pte & PTE_ADDR_MASK
expect(new_pa == old_pa).to_be(false)
expect(new_pte & PTE_WRITABLE).to_be_greater_than(0u64)
expect(mmio_read64(new_pa)).to_equal(0x1122334455667788u64)
```

</details>

#### blocks non-COW read-only write fault and user fault into kernel space

- Dispatch non-COW RO write fault and user-mode kernel-address fault
   - Expected: ro_res.code equals `-13`
   - Expected: ro_res.action equals `prot_write_ro`
   - Expected: vmm_read_pte_in(AddressSpace(phys_root: space.pml4, id: space.id), VirtAddr(addr: vaddr)) equals `0u64`
   - Expected: kern_res.code equals `-14`
   - Expected: kern_res.action equals `fault_kernel_from_user`


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-KERNEL-G5-COW-PF-001
step("Dispatch non-COW RO write fault and user-mode kernel-address fault")
var space = _g5_fresh_space(102u64)
val vaddr: u64 = 0x510000u64
space = vma_add(space, VmArea(
    start: vaddr,
    len: PAGE_SIZE,
    kind: VMA_ANON,
    flags: VMA_READ,
    backing: 0u64,
    backing_offset: 0u64
)).space

val ro_res = vmm_dispatch_page_fault(space, vaddr, PF_ERR_PRESENT | PF_ERR_WRITE | PF_ERR_USER)
expect(ro_res.code).to_equal(-13)
expect(ro_res.action).to_equal("prot_write_ro")
expect(vmm_read_pte_in(AddressSpace(phys_root: space.pml4, id: space.id), VirtAddr(addr: vaddr))).to_equal(0u64)

val kern_res = vmm_dispatch_page_fault(space, VMM_KERNEL_SPACE_START, PF_ERR_USER | PF_ERR_PRESENT)
expect(kern_res.code).to_equal(-14)
expect(kern_res.action).to_equal("fault_kernel_from_user")
```

</details>

### Kernel G5 — Demand paging & stack auto-grow

#### demand-pages anonymous and file-backed VMAs on not-present faults

- Trigger anon and file demand faults and verify populated PTEs
   - Expected: anon_res.code equals `0`
   - Expected: anon_res.action equals `anon`
   - Expected: file_res.code equals `0`
   - Expected: file_res.action equals `file`
   - Expected: mmio_read8(file_pa) equals `0x53u8`
   - Expected: mmio_read8(file_pa + 1u64) equals `0x4Fu8`
   - Expected: mmio_read8(file_pa + 2u64) equals `0x53u8`
   - Expected: mmio_read8(file_pa + 3u64) equals `0x35u8`


<details>
<summary>Executable SSpec</summary>

Runnable source: 39 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-KERNEL-G5-COW-PF-001
step("Trigger anon and file demand faults and verify populated PTEs")
var space = _g5_fresh_space(103u64)
val anon_vaddr: u64 = 0x520000u64
val file_vaddr: u64 = 0x530000u64
val file_handle: u64 = 91u64
val bytes: [u8] = [0x53u8, 0x4Fu8, 0x53u8, 0x35u8]
vmm_cache_file_backing(file_handle, bytes)
space = vma_add(space, VmArea(
    start: anon_vaddr,
    len: PAGE_SIZE,
    kind: VMA_ANON,
    flags: VMA_READ | VMA_WRITE,
    backing: 0u64,
    backing_offset: 0u64
)).space
space = vma_add(space, VmArea(
    start: file_vaddr,
    len: PAGE_SIZE,
    kind: VMA_FILE,
    flags: VMA_READ,
    backing: file_handle,
    backing_offset: 0u64
)).space

val as_handle = AddressSpace(phys_root: space.pml4, id: space.id)
val anon_res = vmm_dispatch_page_fault(space, anon_vaddr, PF_ERR_USER)
expect(anon_res.code).to_equal(0)
expect(anon_res.action).to_equal("anon")
expect(vmm_read_pte_in(as_handle, VirtAddr(addr: anon_vaddr)) & PTE_PRESENT).to_be_greater_than(0u64)

val file_res = vmm_dispatch_page_fault(space, file_vaddr, PF_ERR_USER)
expect(file_res.code).to_equal(0)
expect(file_res.action).to_equal("file")
val file_pa = vmm_read_pte_in(as_handle, VirtAddr(addr: file_vaddr)) & PTE_ADDR_MASK
expect(mmio_read8(file_pa)).to_equal(0x53u8)
expect(mmio_read8(file_pa + 1u64)).to_equal(0x4Fu8)
expect(mmio_read8(file_pa + 2u64)).to_equal(0x53u8)
expect(mmio_read8(file_pa + 3u64)).to_equal(0x35u8)
```

</details>

#### auto-grows user stack downward within cap and rejects growth past 8 MiB

- Grow stack VMA by one page, then verify 8 MiB limit stops further growth
   - Expected: grow_res.code equals `0`
   - Expected: grow_res.action equals `stack_grow`
   - Expected: grow_res.space.areas[0].start equals `stack_start - PAGE_SIZE`
   - Expected: grow_res.space.areas[0].len equals `PAGE_SIZE * 2u64`
   - Expected: cap_res.code equals `-14`
   - Expected: cap_res.action equals `unmapped`


<details>
<summary>Executable SSpec</summary>

Runnable source: 31 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-KERNEL-G5-COW-PF-001
step("Grow stack VMA by one page, then verify 8 MiB limit stops further growth")
var space = _g5_fresh_space(104u64)
val stack_start: u64 = 0x70020000u64
space = vma_add(space, VmArea(
    start: stack_start,
    len: PAGE_SIZE,
    kind: VMA_ANON,
    flags: VMA_READ | VMA_WRITE,
    backing: 0u64,
    backing_offset: 0u64
)).space

val grow_res = vmm_dispatch_page_fault(space, stack_start - PAGE_SIZE, PF_ERR_WRITE | PF_ERR_USER)
expect(grow_res.code).to_equal(0)
expect(grow_res.action).to_equal("stack_grow")
expect(grow_res.space.areas[0].start).to_equal(stack_start - PAGE_SIZE)
expect(grow_res.space.areas[0].len).to_equal(PAGE_SIZE * 2u64)

var capped = _g5_fresh_space(105u64)
capped = vma_add(capped, VmArea(
    start: stack_start,
    len: VMM_STACK_GROW_MAX_BYTES,
    kind: VMA_ANON,
    flags: VMA_READ | VMA_WRITE,
    backing: 0u64,
    backing_offset: 0u64
)).space
val cap_res = vmm_dispatch_page_fault(capped, stack_start - PAGE_SIZE, PF_ERR_WRITE | PF_ERR_USER)
expect(cap_res.code).to_equal(-14)
expect(cap_res.action).to_equal("unmapped")
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Hardware & OS |
| Status | Active |
| Source | `test/03_system/os/kernel/kernel_g5_cow_demand_paging_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering Kernel G5 — COW fault & error-code dispatch, Kernel G5 — Demand paging & stack auto-grow.
- Kernel G5 — COW fault & error-code dispatch
- Kernel G5 — Demand paging & stack auto-grow

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
