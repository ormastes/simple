# LLVM backend: 64-bit struct fields do not fit on 32-bit targets

- Status: CLOSED 2026-12-25 with the rc.83 compiler (`doc/08_tracking/evidence/vpclean_r3a_2026-12-25.md`); source changed 2026-12-23. Every field is one 64-bit
  slot on every target; see [the design, sections 11 and 13](../../04_architecture/compiler/backend/llvm_32bit_aggregate_slot_layout.md).
  A review then found that a field computed in the constructor call and followed by
  a nested struct, as in `Trio(k: p.k + extra, s: p.s)`, still lost its upper half,
  without an error. The cause and the change are in section 13. Open: run
  `test/fixtures/compiler/llvm_32bit_slots/run.shs` with a compiler built from the
  landed commit. The Cosmos image is still blocked by the second blocker below.
- Found: 2026-12-23, while compiling the Cosmos+ policies for `armv7-unknown-none-eabi`
- Compiler: Stage 2 built from `work/rel100-mcdc-report-only` (LLVM 23.1.0)

## What happens

Every struct field is stored as one native word. On a 32-bit target that word
is `i32`, so storing an `i64` field truncates it and the top half is lost.
Reading it back emits `trunc i32 %x to i64`, which clang rejects:

    error: invalid cast opcode for cast from 'i32' to 'i64'

The build stops, so no wrong code is produced today. Changing the load to an
extension would let it build and return wrong values.

## Reproduce

    struct Pair:
        wide: i64
        narrow: u32

    @export(C, name: "pair_high")
    pub fn pair_high(low: u32) -> u32:
        val p = Pair(wide: 0x100000000, narrow: low)
        (p.wide >> 32).to_u32()

Put it inside the checkout and run `native-build --backend llvm --source <dir>
--entry-closure --entry <file> --target armv7-unknown-none-eabi --emit-object`.

## Where

`src/compiler/70.backend/backend/_MirToLlvm/aggregate_intrinsics.spl`, the
narrow-field branch of the field load (it assumes the field is narrower than
the word), and the matching field store. A fix needs a field layout with two
words for 64-bit fields on 32-bit targets, used by construct, get and set.

## Effect

`cosmos_nfc_ecc.spl`, `cosmos_nfc_policy.spl` and `cosmos_nvme_pcie_policy.spl`
all fail with this error, so the Cosmos+ board image cannot be built with this
compiler.

A second blocker for that image: the generated module-setup function calls
`rt_panic`, also in policies that were not changed here (`cosmos_ftl_policy`,
`cosmos_storage_policy`). `build.shs` accepts only a listed set of undefined
symbols, and `rt_panic` is not among them. `cosmos_nvme_media_policy` also
needs `__aeabi_uldivmod`.
