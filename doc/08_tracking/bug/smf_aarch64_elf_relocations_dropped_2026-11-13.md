# Every compiled `.smf` crashes on aarch64 Linux: ELF AArch64 relocations dropped (2026-11-13)

- **id:** `smf_aarch64_elf_relocations_dropped_2026-11-13`
- **severity:** P1 (every compiled SMF on aarch64 ELF hosts is unrunnable)
- **status:** closed (verified on linux_aarch64 and freebsd_aarch64)
- **file:** `src/compiler_rust/compiler/src/linker/object_parser.rs` (`map_relocation_type`)
- **reported by:** PR #8915 sibling lane, "Still open" section of
  `jit_module_namespace_member_access_unresolved_2026-11-13.md`

## Symptom

On the aarch64 DGX Spark host (Linux, ELF):

```
seed compile -o hi.smf hi.spl     # hi.spl = print("hi")   -> rc 0
seed hi.smf                       # Bus error (SIGBUS), core dumped
seed run hi.smf                   # same, rc 135
```

Reproduced with the release seed `seed-whileval` (release/1.0.0 head
`51ee52465f2`). Both runner spellings take the same path
(`simple_driver::exec_core::run_main` -> runtime `ModuleLoader`).

## Evidence

gdb at the fault:

- `pc = 0x3fda9bf7bfd`, `x0 = 0x910003fda9bf7bfd`, `x30 = <code base> + 0x20`.
- `x0` is the first 8 bytes of the module's own code
  (`a9bf7bfd stp x29,x30,[sp,#-16]!` / `910003fd mov x29,sp`).
- Caller is `run_main+312: blr x8` into the SMF code page.

Disassembly of the code section of `hi.smf`:

```
110: a9bf7bfd  stp  x29, x30, [sp, #-16]!
114: 910003fd  mov  x29, sp
118: 90000000  adrp x0, 0x0        <- never patched
11c: f9400000  ldr  x0, [x0]       <- never patched
124: 90000005  adrp x5, 0x0
128: f94000a5  ldr  x5, [x5]
12c: d63f00a0  blr  x5             <- jumps to the module's own instruction bytes
```

The GOT loads were never relocated, so `ldr` reads the code page base and
`blr` branches to instruction bytes used as an address.

## Root cause

`ParsedObject::parse` converts the Cranelift object into SMF relocations via
`map_relocation_type(kind, encoding, flags)`. The `object` crate (0.36.7)
classifies only a handful of ELF AArch64 relocations
(`ABS64/32/16`, `PREL64/32/16`, `CALL26 -> (PltRelative, AArch64Call)`);
everything else is `RelocationKind::Unknown` with `RelocationFlags::Elf`.
`map_relocation_type` only recovered the arm64 types from **Mach-O** flags, so
on ELF:

- `R_AARCH64_ADR_GOT_PAGE`, `R_AARCH64_LD64_GOT_LO12_NC`,
  `R_AARCH64_ADR_PREL_PG_HI21(_NC)`, `R_AARCH64_ADD_ABS_LO12_NC`,
  `R_AARCH64_LDST*_ABS_LO12_NC`, `R_AARCH64_JUMP26` fell through to
  `RelocationType::None` and were silently skipped by the loader;
- `R_AARCH64_CALL26` hit the generic `(PltRelative, _) => Plt32` arm, so the
  loader would write a raw x86-style i32 displacement over the `bl`
  instruction.

The SMF format and the runtime loader were already correct: the loader
implements `Arm64Branch26/Page21/PageOff12/GotLoadPage21/GotLoadPageOff12`
with a real GOT. Only the object -> SMF mapping was wrong.

## Classification

- Not a stale format version and not a loader/format bug.
- **aarch64-ELF-only by construction** (Linux/FreeBSD arm64). x86-64 ELF
  relocations (`PC32/PLT32/GOTPCREL/64`) are all classified by `object` and
  mapped; Mach-O arm64 was mapped through its flags. Not reproduced on x86 in
  this lane (no x86 host available here).

## Fix

`map_relocation_type` now takes the object's `Architecture`. For aarch64 ELF
it maps by `r_type` before any generic arm:

| ELF r_type | SMF type |
|---|---|
| `ABS64` | `Abs64` |
| `PREL32` | `Pc32` |
| `CALL26`, `JUMP26` | `Arm64Branch26` |
| `ADR_PREL_PG_HI21(_NC)` | `Arm64Page21` |
| `ADD_ABS_LO12_NC`, `LDST{8,16,32,64}_ABS_LO12_NC` | `Arm64PageOff12` |
| `ADR_GOT_PAGE` | `Arm64GotLoadPage21` |
| `LD64_GOT_LO12_NC` | `Arm64GotLoadPageOff12` |
| `NONE` | `None` |

Any other aarch64 ELF relocation fails the compile with
`Unsupported relocation type: <r_type>` instead of being dropped (fail
closed). `LDST128_ABS_LO12_NC` is deliberately left out: the applier derives
the LO12 scale from bits 31:30, which is wrong for 128-bit accesses.

## Verification

aarch64 DGX Spark host, `cargo test --release -p simple-compiler --lib -- linker:: smf`:

- before the fix: `171 passed; 2 failed` — the new specs
  `aarch64_elf_relocations_map_to_arm64_smf_types` (`r_type 283: left Plt32,
  right Arm64Branch26`) and `aarch64_elf_unsupported_relocation_fails_closed`
  (LDST128 parsed as `reloc_type: None`);
- after: `173 passed; 0 failed`.

End to end with the rebuilt seed:

| program | old seed | fixed seed |
|---|---|---|
| `print("hi")`, `seed hi.smf` / `seed run hi.smf` | SIGBUS rc 135 | `hi`, rc 0 / rc 0 |
| fn call + for loop + text concat | SIGSEGV rc 139 | `sum=45`, `smf ok`, rc 0 |

Neighbouring tests (unchanged crates): `simple-common` smf/reloc 2/2,
`simple-runtime --lib` smf/reloc/loader 112/112.

## Verification Update (2026-12-17, Carbon Wave P1-A, Linux ARM64)

- Checked at `8aa7e4e5a4292cb0ba1258b11ebd61709bdfd7ee` (status kept `verification_pending`):
  - `src/compiler_rust/compiler/src/linker/object_parser.rs` (`map_aarch64_elf_relocation`, unsupported `R_AARCH64_LDST128_ABS_LO12_NC` fail-closed) confirmed on branch.
  - Seed compile + execute `.smf` on `linux_aarch64` (`bin/local/simple`, sha256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`): `print("hi")` (`smf_hi.smf`, `hi`, `RC=0`, sha256 `d3d9d82d733fd4c8442d7818498fd270b9063a1b86c3990e56b0dfe4f691b659`) and `fn add + for + sum` (`smf_sum.smf`, `sum=45\nsmf ok`, `RC=0`, sha256 `204eec1b5ce58f2492cc4105b9976d5a65fe20a64c7e42a0a9def9c13b093251`).
  - Seed interpreter specs (5/5 = 39/39 PASS): `smf_reloc_read_spec.spl` (11/11), `smf_reloc_write_spec.spl` (8/8), `smf_reloc_partition_spec.spl` (4/4), `smf_elf_rela_text_section_spec.spl` (7/7), `smf_elf_relocated_data_section_spec.spl` (9/9).
  - Remaining blockers: `cargo test -p simple-compiler --lib -- linker:: smf` barred in P1-A (sibling lane owns Cargo lock), FreeBSD arm64 execution unavailable here, and pure-Simple `stage2 compile --format=smf` fails with `cold-hir-module-source-mismatch`.

## Verification Update (2026-12-29, Lane 3 L3-freebsd-smf-arm64, FreeBSD 14.4 ARM64)

- Checked at `5a71a1847f1fe3b7fcbd0630b417725ff68811bf` (status moved `verification_pending` -> `closed`; evidence: `doc/08_tracking/evidence/rel100_q_l3_freebsd_smf_arm64_2026-12-29.md`):
  - Provisioned FreeBSD 14.4-RELEASE arm64 QEMU guest on `thor` under `accel=tcg,thread=multi` (`yoon` not in `kvm` group, `sudo -n` requires password; admitted base qcow2 SHA-256 `33160f9c6a3047ce57d3f38ffd4e12bfd32866f89c230b2e22ba8eb95981831b`).
  - Built Rust seed inside guest (`rustc 1.99.1`, `llvm23 23.1.7`, `BUILD_RC=0`, binary SHA-256 `b344afdf4fec671f881c4db08e6a000c148b1eafd997d4f9c03d6f4480ac8e98`).
  - Ran `simple compile test/fixtures/repro/vpclean_ci/smf_sum.spl -o /tmp/smf_sum.smf` (`RC=0`, `11K`, SHA-256 `450be02cccd041a7436d2bb4bcaf82fea01cc1644f1a30db4516327807bb07d0`) and `simple run /tmp/smf_sum.smf` (`RC=0`, stdout `sum=45`, zero `SIGBUS`).
  - Cleared `blk_freebsd_arm64_smf_exec` and closed bug with passing `smf_freebsd_arm64_exec` receipt.
