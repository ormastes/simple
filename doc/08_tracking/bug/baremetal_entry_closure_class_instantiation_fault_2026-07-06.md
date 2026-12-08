# Bug: Baremetal --entry-closure imported-class instantiation FAULT

- **Status:** wait-verify (2026-12-08 ARM64: host specs `entry_closure_imported_class_probe_symbols_spec.spl` 6/6 and `class_probe_imported_class_spec.spl` 2/2 PASS; waiting-for native x86_64 `--entry-closure` build and QEMU CLASSOK serial probe)
- **Date:** 2026-07-06
- **Where seen:** `examples/09_embedded/simple_os/arch/x86_64/wm_entry.spl:14-17` — instantiating a class imported from a shared module (e.g. `os.gui.shortcut.ShortcutHandler`) inside an x86_64 `--entry-closure` baremetal kernel faults at runtime. Workaround so far: procedural duplication (the 3603-line WM), factory free-functions in the defining module (`create_fb_engine`), and integer action codes instead of shared enums (arm64 `wm_entry_io`).
- **Impact:** blocks sharing `src/os/compositor` classes (`HostCompositor`, `CompositorBackend` trait impls) into the QEMU guest WM.

## Repro

- Probe entry: `examples/09_embedded/simple_os/arch/x86_64/class_fault_probe_entry.spl`
  (serial markers S1..S5/CLASSOK; commit d99740bcff13)
- Probe shared module: `src/os/gui/class_probe.spl` (scalar + heap-typed module
  globals + class with text field, modeled on `os.compositor.display_backend`)
- Build (same flow as `scripts/check/check-simpleos-wm-fullscreen-evidence.shs:192-202`):

```
SIMPLE_BOOTSTRAP=1 SIMPLE_LIB=$PWD/src SIMPLE_OS_LOG_MODE=off \
SIMPLE_ALLOW_FREESTANDING_STUBS=1 PATH=/usr/lib/llvm-18/bin:$PATH \
bin/release/x86_64-unknown-linux-gnu/simple native-build \
  --source build/os/generated --source src/os --source src/lib \
  --source examples/09_embedded/simple_os/arch/x86_64 \
  --backend cranelift --cpu x86-64-v1 --opt-level=aggressive --log off \
  --entry-closure --entry examples/09_embedded/simple_os/arch/x86_64/class_fault_probe_entry.spl \
  --target x86_64-unknown-none -o build/os/class_fault_probe.elf \
  --linker-script examples/09_embedded/simple_os/arch/x86_64/linker.ld --mode=dynload
qemu-system-x86_64 -no-user-config -monitor none -net none -machine q35 -cpu qemu64 \
  -m 2G -serial file:serial.log -display none -no-reboot -kernel build/os/class_fault_probe.elf \
  -vga std -device isa-debug-exit,iobase=0xf4,iosize=0x04
```

Note: trailing `--mode=dynload` is required — `run_native_build_worker`
(src/app/cli/native_build_main.spl:198) injects `--mode=interpreter` into the
worker argv, which `cli_native_build` rejects
(src/app/io/_CliCompile/compile_targets.spl:595-597). Last-wins parsing makes
the explicit flag override it. This is a separate worker-arg regression.

## Verified findings (binary evidence)

Checked `build/os/simpleos_wm_simple_web_check_32.elf` (real WM kernel built by
the evidence-script flow) with llvm-nm:

1. **Module initializers never run in x86_64 baremetal kernels.**
   - `examples/09_embedded/simple_os/arch/x86_64/boot/crt0.s:305-311` calls
     `__simple_call_module_inits` through a `.weak` reference and jz-skips when
     unresolved.
   - In the kernel ELF the symbol is `w` (weak, undefined) and there are ZERO
     `__module_init_*` symbols → the skip branch is always taken.
   - The pure-Simple backend never emits per-module inits nor the aggregator:
     the only body in `src/compiler/70.backend` is the EMPTY riscv64 stub
     `void __simple_call_module_inits(void){}` at
     `src/compiler/70.backend/backend/llvm_native_link.spl:352`. The real
     emitter exists only in the Rust seed
     (`src/compiler_rust/compiler/src/codegen/llvm/backend_core.rs:322-371`,
     generate_init_caller).
   - Consequence: module globals land in BSS (`llvm-nm` shows e.g. `_auth_db`,
     `_channel_count` as `b`) and stay ZERO at runtime; only const-foldable
     `val`s are materialized (e.g. `_aes_sbox` in rodata).

2. **Unresolved cross-module class methods are silently bound to NIL stubs.**
   - `examples/09_embedded/simple_os/arch/x86_64/boot/auto_stubs.c` (1.1 MB,
     checked in) defines weak `Class_dot_method` stubs returning NIL (0x3)
     "so execution continues past unresolved cross-module refs".
   - A ctor bound to such a stub returns NIL; the following method call on the
     NIL object faults.

3. **Two coexisting method-symbol manglings in the same kernel:** bare
   (`KLogEntry_dot_from_bytes`) and module-qualified
   (`os__services__vfs__vfs_boot_init__VfsFileSize_dot_to_i64`). A call/def
   scheme mismatch binds the call to the weak NIL stub (finding 2).

4. **Per-module MIR lowering with shared, order-dependent class metadata:**
   under `--entry-closure` each module is lowered separately
   (`src/compiler/80.driver/driver_pipeline.spl:331-384`) sharing one
   `MirLowering.field_map` built per module before its functions
   (`src/compiler/50.mir/_MirLowering/module_lowering.spl:277-303`), so a
   module lowered before the defining module of a class it instantiates sees
   no field layout for it.

## Root-cause candidates (to be discriminated by probe markers)

- Fault at S2 (simple imported ctor) → symbol-binding/mangling (findings 2+3)
  or field-map ordering (finding 4).
- S2-S4 pass, fault at S5 (heap-typed module global) → missing module inits
  (finding 1).

## Next steps

- Probe build in progress (full + minimal source-set variants).
- Fix at root cause in pure-Simple compiler; then re-verify CLASSOK marker.

## Update 2026-07-17 — finding-1 (module inits) link-stage fix landed; finding-1 codegen gap + findings 2-4 still open

This pass targeted finding 1 ("Module initializers never run in x86_64
baremetal kernels", the empty `__simple_call_module_inits(void){}` riscv64
stub at what was `llvm_native_link.spl:352`). Findings 2-4 (weak-NIL-stub
cross-module method binding, dual method-symbol mangling, per-module MIR
lowering field-map ordering) are **untouched by this pass** — still open,
still candidates for the S2-S4 fault window described above.

**Landed:** `src/compiler/70.backend/backend/llvm_native_link.spl` now has a
real aggregator (`simpleos_module_init_symbols` scans user objects for
defined `__module_init`/`__module_init_*` via the existing `extract_symbols_nm`
helper, sorted+deduped; `simpleos_module_init_caller_source` mirrors
`generate_init_caller`'s non-clang-cl codegen from
`src/compiler_rust/compiler/src/pipeline/native_project/linker.rs:786-855`,
restored dependency `module_init_symbol()` from commit `4aab3c435b7`). Wired
into both `link_simpleos_riscv64` (replacing the always-empty stub; compiled
unconditionally with `-mcmodel=medany` since `src/os/kernel/arch/riscv64/boot.spl`
calls `__simple_call_module_inits()` as a strong, non-weak extern in BOTH the
`stub_o` and `uses_freestanding_runtime` link branches) and
`link_simpleos_x86_64`'s legacy kernel path (crt0.s/baremetal_stubs.c
reference it `.weak`/`__attribute__((weak))` — now resolves to a real
definition instead of staying permanently unresolved).

**Verified without a rebuild** (bootstrap/`bin/simple build` is out of scope
for this pass) by hand-reproducing the exact toolchain calls the new .spl
code issues, in `scratchpad/s13_probes/verify_link_stage.sh`: two synthetic
objects define `__module_init_b`/`__module_init_c` (C simulating module
`val`s, with C's initializer reading B's), the generated aggregator's `nm`/
`objdump` output shows a real, non-empty, defined `T __simple_call_module_inits`
containing two `call`/`jalr` instructions (not an empty `ret`), and running
the linked hosted binary prints `marker_b=42 marker_c=43` — confirming both
the discovery/codegen logic AND alphabetical-sort-by-name ordering are
correct for this dependency shape. Also reproduced with the exact
freestanding compile flags (`-ffreestanding -nostdlib -fno-pic -mno-red-zone`
for x86_64; `-march=rv64gc -mabi=lp64d -mcmodel=medany` for riscv64) and
confirmed the zero-init-names case (today's reality) still resolves the
previously-permanently-unresolved weak symbol.

**Still does NOT close finding 1 end-to-end**, and this is the important
caveat: `simpleos_module_init_symbols` will return an **empty list** for
every real native-build today, because nothing below the link stage ever
emits a `__module_init_*` symbol. Root-caused this pass (see
`doc/08_tracking/bug/freestanding_entry_module_val_initializers_never_run_2026-07-06.md`'s
2026-07-17 update for detail): `src/compiler/50.mir/_MirLowering/module_lowering.spl`'s
`lower_const`/`lower_static` only const-fold literal expressions
(`method_calls_literals.spl:3026` `lower_const_expr`) and silently drop/zero
anything else — there is no MIR/codegen concept of a per-module runtime init
function to emit calls FOR yet. This link-stage change makes the aggregation
mechanism correct and ready (parity with the Rust seed), but a MIR-lowering +
backend-codegen implementation pass is required before finding 1's symptom
(module globals silently zero/garbage under `--entry-closure`) actually
disappears. Freestanding/board verification of the link-stage change itself
remains pending per the board-runnable rule (no QEMU/board boot attempted
this pass).

**Revalidated 2026-11-02: still plausible because INVESTIGATING (root-cause candidates verified in binary artifacts; fix pending probe confirmation); no merged fix commit with a passing regression is cited in this doc.**

## Re-verification 2026-11-07 (work/simpleos-p1-codegen-20261107) — findings 1-3 do not reproduce on current seed; finding 4 and board run unverified

New seed test
`src/compiler_rust/compiler/tests/baremetal_entry_closure_imported_class_x86_64_none.rs`
builds this record's probe shape (shared module: scalar global read by a
static ctor, heap-typed `[u64] = []` global pushed by a `me` method; entry
module instantiates the imported class) through `NativeProjectBuilder` with
`--entry-closure --target x86_64-unknown-none --backend cranelift
--opt-level=aggressive --emit-archive` and inspects every archive member:

- finding 1: `__module_init_class_probe` is DEFINED (plus the
  `__simple_call_module_inits` aggregator) — the heap-typed global gets an
  initializer (`codegen/common_backend.rs::generate_module_init` +
  `native_project/module_global_init.rs`).
- findings 2/3: every non-`rt_*` undefined reference
  (`class_probe__ProbeCounter_dot_new`, `..._dot_bump`,
  `class_probe__probe_events_len`, ...) has a matching definition in the
  closure under one mangling, so nothing falls through to an `auto_stubs.c`
  weak NIL stub.

`cargo test --release -p simple-compiler --test baremetal_entry_closure_imported_class_x86_64_none`
-> 1 passed. No product code changed (no red state existed to fix).

Unverified: finding 4 (field-layout ordering) is not exercised at runtime by
this static check, and the real `class_fault_probe_entry.spl` QEMU/board run
(S1..S5/CLASSOK) was not performed (no QEMU-system/board in this session).
Status stays INVESTIGATING until that run is done.

These tests are local-only: CI `rust-tests.yml:112` excludes `simple-compiler`
from `cargo test`, and they need clang/ld.lld (X86 target) and `qemu-x86_64`.

## 2026-11-12 fix attempt (baremetal lane, work/fix-baremetal-20261112)

Reviewed at 7a06b4aafd5 within the lane's file scope
(`examples/09_embedded/simple_os/**` + baremetal runtime C; src/compiler and
src/app are out of scope):

- **No new in-scope fix landed.** Per the 2026-11-07 re-verification,
  findings 1-3 (module-init emission, weak-NIL-stub binding, dual mangling)
  do not reproduce on the current seed's static archive inspection; the
  remaining candidates are finding 4 (per-module MIR field-map ordering —
  compiler, out of scope) and the runtime QEMU CLASSOK probe.
- **Probe entry intact.** `class_fault_probe_entry.spl` and the S1..S5/CLASSOK
  markers are present. `crt0.s:323-328` still calls
  `__simple_call_module_inits` via `.weak` — which now resolves to the real
  link-stage aggregator from the 2026-07-17 fix instead of staying
  permanently unresolved.
- **Verification blocked:** the QEMU probe needs a native `--entry-closure`
  kernel build; the host has no admitted/working compiler for current source
  (Oct-31 seed predates current src/lib; Nov-7 stage2 fails MIR lowering), and
  the lane scripts are Linux-oriented. One concrete observation from this
  lane's ssh_ring3 audit: dangling externs (e.g.
  `simpleos_fat32_note_preload_size`, fixed in this lane) silently bind to
  weak NIL stubs — the same hazard as finding 2 — so any future probe build
  should diff undefined non-`rt_*` symbols against auto_stubs.c before boot.

**Status: OPEN** (INVESTIGATING; QEMU CLASSOK run + finding 4 pending an
admitted compiler). DB row updated.

## Fix verification

2026-11-12, worktree simple-lfix-baremetal-entry-20261112 (branch work/lfix-baremetal-entry-20261112).

The bug's own regression spec `test/01_unit/compiler/50.mir/entry_closure_imported_class_probe_symbols_spec.spl` was RED on current origin/release/1.0.0 (5/6, seed bootstrap binary): the staged W-HIR-PRIVATE-IMPORT-001 check (2026-11-09/12) flagged the probe entry's cross-directory import of the bare private fn `probe_events_len` in `src/os/gui/class_probe.spl`, and the spec treats any recorded HIR diagnostic as fatal. The worker `--mode=interpreter` argv injection named in the Repro section was already removed upstream (d307a06141b, 2026-07-06). Fix: promote `probe_events_len` to `pub` (same remedy as the 49 promotions in 42001d49e74), which also un-warnings the real probe entry `class_fault_probe_entry.spl`. Results (seed, hosted): probe spec 6/6 PASS; neighbors private_fn_import_cross_module_visibility 7/7, cross_module_unimported_method_surface 4/4, imported_module_val_const 7/7. QEMU CLASSOK run still pending an admitted native compiler.

## Triage note 2026-11-25 (release/1.0.0 @ 76fa786a2b3, worktree wt-p1w1-aa) — remains OPEN, blocked as recorded

Nothing in this lane's environment changes the 2026-11-12 status: the two
outstanding items are (a) the QEMU `class_fault_probe_entry.spl` CLASSOK run
and (b) finding 4 (per-module MIR field-map ordering). Both need an admitted
native `--entry-closure` compiler for current source plus QEMU — neither
exists on this Windows host (the pinned `bin/simple.exe` is the Rust seed
v1.0.0-rc.1, and the known `@representation_boundary` source/binary
inconsistency at HEAD blocks even repo spec runs, let alone a freestanding
kernel build). The 2026-11-07 static re-verification (findings 1-3 do not
reproduce) and the 2026-11-12 probe-spec fix (6/6 PASS) stand as the latest
evidence. The status header (OPEN / INVESTIGATING) is accurate; no code
change.

## W2-4 Update (2026-11-27) — Host runtime contract verified; `fix-implemented-verification-pending`

- **Source verification:** `src/app/cli/native_build_main.spl` contains zero `--mode=interpreter` worker argument injection; `examples/09_embedded/simple_os/arch/x86_64/boot/crt0.s:323-328` calls `__simple_call_module_inits`; `probe_events_len` in `src/os/gui/class_probe.spl:33` is `pub`.
- **Host unit specs:**
  - Added `test/01_unit/os/gui/class_probe_imported_class_spec.spl` exercising `ShortcutHandler` (`alt_held` press/release + `Alt+F4` -> `WmAction.Close`) and `ProbeCounter` + `probe_events_len()` -> `2 total, 2 passed, 0 failed`.
  - Re-ran `test/01_unit/compiler/50.mir/entry_closure_imported_class_probe_symbols_spec.spl --mode=interpreter` -> `6 total, 6 passed, 0 failed`.
- **Waiting-for:** native x86_64 `--entry-closure` build and QEMU `CLASSOK` serial probe of `examples/09_embedded/simple_os/arch/x86_64/class_fault_probe_entry.spl` (and a compiler-lane MIR field-map ordering investigation if S3 still fails under QEMU).
