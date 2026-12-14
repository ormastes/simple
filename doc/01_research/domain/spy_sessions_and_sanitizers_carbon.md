# Domain Research — Spy Sessions & LLVM-Independent Sanitizers

**Date:** 2026-12-11 (KST)
**Audited & Synchronized Base:** `origin/release/1.0.0` at `b3e6a1b885d43faa73739e3d22269f8e115f39ee`
**Companion Reports:** [0. Shared Spy Contract](../../03_plan/release/1.0.0/simple_00_spy_contract.md) · [1. LLVM-Independent Sanitizers](../../03_plan/release/1.0.0/simple_01_spy_sanitizers.md)

---

## 1. Dynamic Instrumentation & Live Consistency Models

### 1.1 LLVM XRay vs Data-Cell Joinpoint Dispatch (`W^X`)
- **LLVM XRay precedent (`https://llvm.org/docs/XRay.html`):** Emits NOP sleds at function prologues/epilogues plus `.xray_instr_map` metadata; runtime activation patches sled code bytes (`RX -> RWX -> RX`) and flushes icache.
- **Simple Carbon adaptation:** Simple already separates static preparation (`--xray` / `--spy`) from runtime activation, and provides `JoinpointSlotTable` (`src/compiler/99.loader/joinpoint_slots.spl`) as a **pure RW data pointer table** (`protection_transitions == 0`). Runtime activation swaps a naturally aligned 64-bit function pointer via `rt_par_atomic_xchg_i64` (`SeqCst`), avoiding self-modifying code, avoiding W^X policy violations on hardened OSes/SimpleOS, and preserving zero hot-path overhead on erased builds (`SPY-02`).

### 1.2 Linux Livepatch Consistency vs Fiber Generation Pinning
- **Linux Livepatch precedent (`https://www.kernel.org/doc/html/latest/livepatch/livepatch.html`):** Cannot atomically cut over threads already executing inside a patched function; tracks per-task universe state (`KLP_UNPATCHED` vs `KLP_PATCHED`) across safe checkpoints (`schedule`, syscall boundary) and preserves old code until every in-flight frame exits.
- **Simple Carbon adaptation:** `HotSwapSlot` (`src/compiler/99.loader/hot_swap_pin.spl`, `HOT_SWAP_CAPACITY = 8`) models each prepared/JIT function body as an immutable generation entry. An entering call or fiber pins its entry via `hot_swap_read_begin()`, carries that `HotSwapRead` handle inside suspended fiber frames, and releases it only on return, unwind, or cancellation (`SPY-04`, `SPY-06`, `S11`). The 8-slot limit surfaces `SMF-E-HOTSWAP-FULL` backpressure rather than prematurely reclaiming a live frame's code or provenance map.

---

## 2. LLVM-Independent Memory & Lifetime Checking (ASan / Pool Generations)

### 2.1 Why Compiler-RT Shadow Redzones Alone Are Insufficient for Simple
- **LLVM ASan / HWASan (`https://clang.llvm.org/docs/AddressSanitizer.html`):** Uses 1:8 shadow memory (redzones + quarantine) or pointer top-byte tags (`HWASan`) injected via LLVM IR passes (`-fsanitize=address`). Requires `compiler-rt` / LLVM passes and misses logical pool-slot reuse when storage is immediately recycled by an application pool before OS `free()`.
- **Simple Carbon adaptation:**
  - Must operate **with LLVM, Clang, and `compiler-rt` completely absent** (`SPY-12`, `S19`).
  - Tracks logical objects in a generational **Object Directory** keyed by `(address_space, allocator_instance, slot_id, lifetime_generation)` plus a separate physical range index for raw-address checks.
  - Because typed pool handles carry their expected generation, a stale-handle read is diagnosed **before** any physical load or address calculation executes — even when the physical slot was immediately reused by handle B (`S02`, `REQ-JNT-001`).
  - Overflow-safe bounds predicate: reject `offset < 0` or `width < 0`, then verify `offset <= extent and width <= extent - offset` without adding `offset + width` (`S03`).

---

## 3. Two-Plane Byte/Bit Initialization Tracking (MSan with Unknown History)

- **LLVM MSan (`https://clang.llvm.org/docs/MemorySanitizer.html`):** Maintains a 1:1 shadow bitmask (`1` = poisoned/uninitialized, `0` = initialized) requiring full-program instrumentation from process launch; any uninstrumented library write causes false positives unless explicitly suppressed/summarized.
- **Simple Carbon adaptation:** Simple supports late attachment (`SPY-04`, `SPY-10`) and opaque FFI boundaries (`S12`, `S26`). A single bit per byte cannot distinguish *"known uninitialized"* from *"written before attach / by opaque FFI"*.
- Therefore, each lazy 4 KiB payload page (`MsanTwoPlaneLeafV1`) uses **two disjoint 512-byte (`64 x u64`) bit planes**:
  - `defined_plane[bit] == 1`: proved initialized.
  - `uninit_plane[bit] == 1`: proved uninitialized (`KnownUninit`).
  - Both `0`: `UnknownHistory` (emits an explicit uncertain/coverage-gap classification instead of fabricating a confirmed uninitialized-read defect).
- Overlapping `memmove` (`S26`) snapshots the source shadow mask (or walks in copy direction) before overwriting destination shadow bits across 4 KiB leaf boundaries.

---

## 4. FastTrack Happens-Before Race Detection Across Migrating Tasks

- **FastTrack (`Flanagan & Freund, PLDI 2009`, `https://doi.org/10.1145/1543135.1542490`):** Replaces $O(T)$ vector-clock comparisons on every memory access with $O(1)$ scalar **epoch** `(task_id, clock)` comparisons in the common single-reader/ordered-reader case, upgrading a byte-range cell to a full `ReaderVector` only when concurrent unordered reads occur.
- **Simple Carbon adaptation:**
  - Simple programs run logical tasks/actors/fibers that migrate across OS worker threads (`S15`). Clocks and epochs are keyed by **logical task generation**, never OS thread ID.
  - Synchronization edges are driven explicitly by runtime scheduler/mutex/channel/atomic adapters (`task_create`/`join`, `mutex_lock`/`unlock`, `channel_send`/`recv` completion tokens, `Release`/`Acquire` atomic tokens). Relaxed atomics do **not** establish happens-before for unrelated plain memory (`S15`).
  - Byte-range cells split cleanly at unaligned/mixed-width endpoints (`S16`), and shard locks are acquired in canonical address order to prevent checker-induced deadlocks (`NFR-SPY-003`).

---

## 5. Dual-Tier Leak & Reachability Qualification (LSan)

- **LLVM LSan (`https://clang.llvm.org/docs/LeakSanitizer.html`):** Pauses mutators at exit/checkpoint and scans registers, stack, globals, and TLS as roots to find unreachable heap blocks.
- **Simple Carbon adaptation:** Root-map availability varies by backend (MIR interpreter vs prepared native vs bare-metal/SimpleOS). To avoid false "zero leaks" claims on partial platforms (`S17`, `S29`):
  - **Tier 1 (Always Available):** Named checkpoint deltas (`mem_snapshot` + `TrackerConsumerLeaseV1`) grouped by owner and allocation origin, reporting outstanding bytes / policy breaches honestly.
  - **Tier 2 (Qualified Root Scan Only):** Enabled only when consistent mutator stop, stack/global/TLS root inventories, and interior-pointer policies are verified. Classifies allocations into `PreciselyReachable`, `ConservativelyReachable`, `Unmarked` (unreachable), or `DowngradedIncomplete` (if the bounded mark queue overflows, a thread omits roots, or a device holds a live buffer).

---

## 6. Fixed-Width Arithmetic & Masked SIMD Predication

- **UBSan & Language Semantics (`https://clang.llvm.org/docs/UndefinedBehaviorSanitizer.html`):** Signed overflow, `INT_MIN / -1`, divide-by-zero, and over-wide shifts are UB in C/C++, so checking *after* executing the host instruction is invalid (compiler dead-code/UB assumptions may optimize away the check).
- **Simple Carbon adaptation:**
  - Evaluate side-effect-free exact predicates in `std-rt-base` **before** any host arithmetic instruction (`S05`, `S13`), using double-width/extended intermediates for multiplication and explicit pre-checks for `b == 0`, `a == I64_MIN and b == -1`, and `0 <= shift < bit_width`.
  - For masked SIMD gather/scatter (`S07`, `REQ-JNT-002`), predicate every lane strictly under its mask bit so inactive out-of-bounds lanes neither compute addresses, raise faults, nor emit false findings, while passthrough destination lanes remain intact.


---

## 7. Track 2 (Dynloadable Symbolic MIR Execution) & Track 3 (Highly-Dynloadable Codegen) Research (Appended 2026-12-11)

- **Dynloadable SKLEE vs Monolithic LLVM-Bitcode KLEE:** KLEE 3.3 ties symbolic execution to LLVM 17–19 IR and intrinsics (`klee_make_symbolic`, `klee_assume`, `klee_assert`). Binding Simple symbolic execution instead to typed Simple MIR (`simple.spy/sklee-v1`) behind the lazy `simple_spy_analysis_plugin_v1` dynload boundary keeps LLVM/Clang/`z3` out of normal builds and non-SKLEE Spy runs (`SK-01`, `SK-17`), while hash-consed bit-vector expression arenas (`QF_BV`) with structural collision checking (`SK-11`) and incremental constraint-spine `push`/`pop` (`SK-23`) enable deterministic scalar and pool-generation witnesses (`bucket_boundary` `0x09 -> 11` and `gen 1 -> gen 2`).
- **Host-Default Static Binary Gen + Highly-Dynloadable Codegen:** Retaining only the host architecture's default `native` scalar binary generator statically resident (`HostDefaultStaticResident`) guarantees self-contained LLVM-free host binary emission (`CG01`), while treating cross-ISA emitters, Arm SVE (`https://developer.arm.com/-/media/Arm%20Developer%20Community/Images/White%20Paper%20and%20Webinar%20Images/HPC%20White%20Papers/a-sneak-peek-into-sve-and-vla-programming.pdf`), RISC-V Vector `vsetvl`/`vl`/`vtype` (`https://docs.riscv.org/reference/isa/unpriv/v-st-ext`), GPU kernel emitters (CUDA PTX / Vulkan SPIR-V), source emitters, and heavy IR compilers as dynamically loadable plugins (`simple_backend_plugin_v1`) bounds core compiler closure growth and enforces fail-closed V2 capability attestation (`CG02`, `CG09`, `CG24`).
