# Native codegen: tuple stack-spill clobbered by intervening method call

- **ID:** native_tuple_spill_clobber_across_call_2026-07-19
- **Status:** SOURCE FIXED (verified in tree 2026-11-25; staged platform execution pending; workaround remains)
- **Severity:** high (silent memory corruption → wild pointer dereference)
- **Lane:** native-build (cranelift, x86_64-unknown-none, --entry-closure --mode dynload)

## Symptom
`FontRasterizer._rasterize_selected_outline` faulted dereferencing a pointer
whose bytes were ASCII text from `self.font_cache_identity` (cr2 =
0x3733626461326263 = "cb2adb37", bytes 2–9 of the font sha256). 79,403
exception frames per boot on the SimpleOS desktop (-kernel lane); quiet
glyph skip under OVMF.

## Root cause
Code shape:

```
val parts = sfnt_rasterize_codepoint_parts(...)   # (ptr, [i64], bool) tuple
if not parts.2: return nil
if not self.is_current(): return nil              # <-- intervening call
val metrics: [i64] = parts.1                      # faults here
```

Cranelift's fallback aggregate branch stored tuple literals in a stack slot
and returned that slot's address unchanged. The pointer therefore referred to
the dead callee frame. `is_current()` later built another tuple and reused the
same frame, replacing `parts.1` with `self.font_cache_identity`. No reload rule
could recover the already-dangling pointer. LLVM already avoided this by
allocating tuple words with `rt_alloc`.

Cranelift now mirrors that ownership: tuple words are heap allocated and the
raw base pointer is returned. Tuple locals are runtime handles, so copies and
control-flow reloads carry that pointer instead of inline tuple storage.
Unlike structs, tuples are not heap-tagged.

## Workaround (landed)
Snapshot every `parts.N` / `metrics[N]` into locals immediately after the
`parts.2` check, before any further call — both in
`_rasterize_selected_outline` and its twin `rasterize_glyph_index`
(src/lib/nogc_sync_mut/sffi/spl_fonts.spl). Post-fix disassembly confirms all
tuple reads complete before `is_current()`; runtime confirms 79,403 → 0
exception frames, first-frame-rendered, desktop-ready.

## Repro / evidence
- Kernel: build/os/_wkheap/desktop.elf via seed native-build (see
  scratchpad build_e2d.sh recipe in session notes), boot via -kernel or OVMF.
- Disassembly: faulting rip +0x480 in `_rasterize_selected_outline`;
  before/after dumps preserved in session scratchpad rasterfix2_backup/.

## Regression
The native smoke and shared cross-target fixtures return `(17, 37, true)`, then
call a same-sized tuple producer returning `(91, 99, false)` before rereading
the first tuple. Both producers are multi-block so MIR inlining cannot erase
the call boundary; hosted Cranelift also uses aggressive optimization. Existing
gates run this on hosted Linux/macOS/Windows/FreeBSD and AArch64/RV64 QEMU;
ARM32/RV32 and Windows ARM64 retain compile-only receipts. Output succeeds only
when the first tuple survives the intervening call.

Local verification on 2026-07-19 linked and ran the preserved focused
Cranelift object successfully (`run_rc=1`, the probe's true result). A bounded
current-source one-case rebuild with a newer pure-Simple Stage3 compiler hit
its 180-second cap with an empty build log and no artifact, so it was not
retried and is not counted as staged platform execution.

## Verification note — 2026-11-25 (release/1.0.0)

Verified by code inspection on the release/1.0.0 tree (the native lane this
bug lives on — cranelift `--entry-closure --mode dynload` baremetal — cannot
be exercised on this Windows host):

- The Cranelift backend no longer has a stack-slot fallback aggregate branch
  for tuple literals: `MirInst::TupleLit` lowers to `compile_tuple_lit` →
  `compile_collection_lit(..., &TUPLE_SPEC)`
  (`src/compiler_rust/compiler/src/codegen/instr/mod.rs:777`,
  `instr/collections.rs:52-56,119-126`), which heap-allocates via
  `rt_tuple_new` and fills via `rt_tuple_set` — the exact ownership the
  "Root cause" section prescribed (mirroring LLVM).
- The regression described under "Regression" is in the tree verbatim:
  `cross_target_tuple_parts` returning `(17, 37, true)` and
  `cross_target_tuple_clobber` returning `(91, 99, false)` with the
  intervening call in `cross_target_tuple_return_survives_call`
  (`test/fixtures/native_crossmodule_result_u8/main.spl:200-211`), plus the
  smoke-matrix generator `write_case_tuple_return_across_call`
  (`scripts/check/native-smoke-matrix.shs:348`).

The "staged platform execution pending" caveat stands — no fresh staged
native run was performed here — but the source fix and its regression
coverage are confirmed present, so this entry needs no further source work;
only the platform-execution receipt remains.


## Verification Update (`2026-12-17`, `carbon-p2w2`, `linux_aarch64`, Stage-2 `9320c88e`)

- **Status:** `verification_pending` (hosted `linux_aarch64` LLVM + Cranelift AOT pass; `x86_64-unknown-none` SimpleOS boot pending).
- **Evidence:**
  - Confirmed `src/compiler/70.backend/backend/cranelift_codegen_adapter.spl:1306` heap-allocates tuple literals via `rt_alloc` and `src/lib/nogc_sync_mut/sffi/spl_fonts.spl` already uses `sfnt_measure_glyph_into` with no tuple workaround remaining.
  - Stage-2 LLVM and Cranelift (`--runtime-bundle core-c-bootstrap`) both compiled and passed `test/fixtures/compiler/native_tuple_spill_across_call.spl` (`TUPLE_SPILL_PASS 17,37,true|91,99,false`, `exit=0`), `b3_multi2.spl` (`PASS`, `exit=0`), and `b03_native_bundle.spl` (`PASS`, `exit=0`).
  - Held at `verification_pending` because freestanding `x86_64-unknown-none` SimpleOS desktop QEMU boot cannot run in this `linux_aarch64` host wave (and note `test/fixtures/native_crossmodule_result_u8/main.spl` currently exits `8` at `cross_target_class_array_ok` before reaching `cross_target_tuple_return_survives_call` at line 426).


## Verification Update (2026-12-18, `qsw-q2`, `wsl_ubuntu_p2_x86_64`, `CODE_SHA=c6bb3c78b09936b3e4fcf9caac8da43a3f7274e6`)

- **Checks run (WSL `ubuntu-p2`):** Probed `rc.76` `linux-x86_64` `native-build` on `test/fixtures/compiler/native_tuple_spill_across_call.spl` (`--backend cranelift` refused with `BUILD-MODE-E-CAPABILITY`; `--backend llvm` timed out during cold SCV scan over `/mnt/c`).
- **Disposition:** Held honestly at `verification_pending` on `blk_simpleos_x86_64_qemu` (freestanding `x86_64-unknown-none` SimpleOS desktop QEMU boot requires `grub-mkstandalone` and Stage-3/4 kernel build).

## Verification Update (2026-12-27, `W9-C-fault-tuple-shim`, `linux_aarch64_thor`, `CODE_SHA=959e2cf6a355ad76b41f25e94aefca69e78cbe93`, Stage-4 `rc.87`)

- **Freestanding `x86_64-unknown-none` LLVM + QEMU:** `rc.87 native-build --backend llvm --target x86_64-unknown-none --emit-object` emitted `nb_llvm.o` (`sha256=1123f5a381c20e9b33f4c948f6a83f797ab62d43a4747d81f82bfa4c44d13b20`; `llvm-objdump` confirms `rt_alloc(24)` in both `tuple_parts` and `tuple_clobber`). Linked with a freestanding multiboot1/SSE/serial stub (`probe_llvm32.elf`, `sha256=ac96c76bc8797fe1def6ca26543307416c88597fa63b5c751fdb5bdeacbf71dd`) and booted in `qemu-system-x86_64`: `TUPLE_SPILL_PASS 17,37,true|91,99,false`, `ALLOC_COUNT=27`, `EXIT_RC=0` (`isa-debug-exit` rc=33).
- **Freestanding `x86_64-unknown-none` Cranelift:** `rc.87 native-build --backend cranelift --target x86_64-unknown-none --emit-object` refused with `BUILD-MODE-E-CAPABILITY` (`RC=2`). `rc.87 compile --format=native --backend=cranelift --target=x86_64-unknown-none` compiled `native_tuple_spill_across_call.spl` in 3.7s but refused link on newly fabricated `rt_raw_bool_to_string` (`RC=1`); minimal `cl_probe2.spl` (`spl_start` + `serial_println`) compiled in 0.64s then failed link with `elf_boot_link: section .got overlaps the previous section in the file`.
- **Source check:** `src/lib/nogc_sync_mut/sffi/spl_fonts.spl` remains free of tuple workarounds (uses `sfnt_measure_glyph_into`).
- **Disposition:** Held honestly at `verification_pending` on `tuple_spill_simpleos_x86_64` / `blk_simpleos_x86_64_qemu` (Cranelift freestanding link failure + full SimpleOS desktop OVMF QEMU boot still pending).
