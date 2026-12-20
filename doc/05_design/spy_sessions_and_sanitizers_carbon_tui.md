# TUI Design — Spy Session Inspector, Sanitizer Findings & Joint Track Verdict (Carbon)

**Date:** 2026-12-11 (KST)
**Audited & Synchronized Base:** `origin/release/1.0.0` at `b3e6a1b885d43faa73739e3d22269f8e115f39ee`
**Companion Detail Design:** [spy_sessions_and_sanitizers_carbon_design_2026-12-11.md](spy_sessions_and_sanitizers_carbon_design_2026-12-11.md)
**UI Guide Baseline:** [gui_guide.md](../07_guide/ui/gui_guide.md) (24-bit TrueColor TUI 4-theme parity, WCAG AAA `>= 7.0:1`)

---

## 1. 24-Bit TrueColor ANSI Palette Mapping

| Semantic Role | `liquid_dark` | `aqua_dark` | `liquid_light` | `aqua_light` |
|---|---|---|---|---|
| **Primary Text** | `#F1F5F9` (`rgb(241,245,249)`) | `#F5F5F7` (`rgb(245,245,247)`) | `#0F172A` (`rgb(15,23,42)`) | `#1D1D1F` (`rgb(29,29,31)`) |
| **Content Well BG** | `#0D1322` (`rgb(13,19,34)`) | `#1E1E20` (`rgb(30,30,32)`) | `#FCFDFE` (`rgb(252,253,254)`) | `#FFFFFF` (`rgb(255,255,255)`) |
| **Accent / Header** | `#38BDF8` (`rgb(56,189,248)`) | `#0A84FF` (`rgb(10,132,255)`) | `#0071E3` (`rgb(0,113,227)`) | `#007AFF` (`rgb(0,122,255)`) |
| **Pass / Complete** | `#34D399` | `#30D158` | `#047857` | `#15803D` |
| **Warn / Partial** | `#FBBF24` | `#FFD60A` | `#B45309` | `#B45309` |
| **Defect / Error** | `#F87171` | `#FF453A` | `#B91C1C` | `#DC2626` |

---

## 2. `simple spy status --session local/s-042 --format=tui`

```text
+------------------------------------------------------------------------------+
| [SPY] Session: local/s-042   Provider: mir_interpreter   Build: sha256:9f8e  |
+------------------------------------------------------------------------------+
| Counters: map_epoch=3  |  code_gen=2  |  activation_epoch=2  |  mode=attach  |
| Pins:     [##......] 2 / 8 HotSwapSlot entries pinned (gen 1: 1, gen 2: 1)   |
+------------------------------------------------------------------------------+
| Verdict (3D):                                                                |
|   Finding:   CONFIRMED_DEFECT (1 sticky, 0 extra, 0 finding_lost)            |
|   Execution: COMPLETED (exit=1, 42 sites executed, 0 trace_lost)             |
|   Coverage:  PARTIAL_PRE_ATTACH_UNKNOWN (14 pre-attach objects unmarked)     |
+------------------------------------------------------------------------------+
| Scope: tests.pool_reuse::stale_read [address]  |  FFI: opaque (unobserved)   |
| [f] Findings (1)   [c] Capabilities   [m] Manifest   [q] Quit                |
+------------------------------------------------------------------------------+
```

---

## 3. `simple spy findings --session local/s-042 --format=tui`

```text
+------------------------------------------------------------------------------+
| [SPY FINDINGS] run-20261211-0042  cursor: 0..2 / 2   [evicted: 0 | ring: OK] |
+------------------------------------------------------------------------------+
| #1 [FATAL] ASAN_STALE_HANDLE   seq=14   epoch=2   site=mod#1:site#7          |
|    Origin:   tests/pool_reuse.spl:48:12 in stale_read (PoolHandleRead)       |
|    Object:   pool#0:slot#0   expected_gen=1   observed_gen=2   exposed=false |
|    Policy:   stop_before_effect (physical_reads_at_site=0; B=41 protected)   |
|    Witness:  sklee-w-001 (use_old=true)                                      |
+------------------------------------------------------------------------------+
| #2 [FATAL] ASAN_MASKED_GATHER  seq=29   epoch=2   site=mod#1:site#19         |
|    Origin:   tests/gather_mask.spl:22:9 in gather_u32x4 (MaskedGather)       |
|    Lane:     active_lane=3  mask=0b1000  index=4  extent=4  passthrough=OK   |
+------------------------------------------------------------------------------+
| [Enter] Source & Provenance   [r] Replay Witness   [n/p] Page   [e] Export   |
+------------------------------------------------------------------------------+
```

---

## 4. `simple spy capabilities --session local/s-042 --format=tui`

```text
+------------------------------------------------------------------------------+
| [SPY CAPABILITIES] Target: x86_64-unknown-linux-gnu   LLVM/Clang: ABSENT     |
+------------------------------------------------------------------------------+
| Producer / Domain            Status          Qualified Checks / Limits       |
|   mir_interpreter            ADMITTED        address, arith, msan, tsan      |
|   prepared_aot (joinpoint)   UNQUALIFIED     UnsupportedProfile (WP-0D gate) |
|   plain_aot_binary           PARTIAL_HOOKS   InstrumentationAbsent (loads)   |
|   ffi_boundary (libc.read)   SUMMARIZED      short-read length validated       |
|   gpu_device_kernel          ABSENT          device coverage NOT claimed     |
+------------------------------------------------------------------------------+
```

---

## 5. Joint 4-Track Root Index View (`simple spy status --run root-jnt-001`)

```text
+------------------------------------------------------------------------------+
| [ROOT INDEX] root-jnt-001   Fixture: REQ-JNT-001 (slot#0: gen1/17 -> gen2/41)|
+------------------------------------------------------------------------------+
| Track 1 (Checked Interp) : DEFECT [expected=1, observed=2, exposed=false]    |
|                            CONTROL [gen=2 -> val=41, findings=0]             |
| Track 2 (SKLEE Offline)  : WITNESS sklee-w-001 (use_old=true, domain=2/2)    |
| Track 3 (Native x86_64)  : DEFECT [expected=1, observed=2, site=mod#3:site#7]|
|                            CONTROL [gen=2 -> val=41, findings=0]             |
| Track 0 (Joined Verdict) : AGREEMENT=MATCHED_ORIGIN_AND_RULE  [COMPLETE]     |
+------------------------------------------------------------------------------+
```


---

## 6. Track 2 SKLEE & Track 3 Codegen Residency Views (`--format=tui`)

```text
+------------------------------------------------------------------------------+
| [SPY SKLEE] analysis=sklee-bucket-01  residency=DYNLOAD_ON_DEMAND (loads=1)  |
|   profile: simple.spy/sklee-v1 (bucket-small)  entry: fixture.bucket_boundary|
|   solver: QF_BV (arms=2, pending=0, domain=complete[0..9])                   |
|   witness: x=0x09 -> ret=11 (post.ret_le_10)  |  replay(mir)=REPRODUCED       |
+------------------------------------------------------------------------------+
| [SPY CODEGEN] host=x86_64-linux-elf64  native_host=STATIC_RESIDENT           |
|   other_targets/gpu/source/llvm/cranelift: DYNLOAD_REQUIRED (simple_backend_plugin_v1) |
|   mach_verify=PASS (cycles=0, sysv_align=16B)  gpu_odd_inc_5={99,2,0,99,6}   |
+------------------------------------------------------------------------------+
```
