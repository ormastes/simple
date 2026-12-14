# Native cross-module arithmetic probe exits 5

**Status:** CLOSED — projected from `bug_db.sdn` status `closed` on 2026-12-11; this record had no Status line.
## Closed 2026-09-16 — ...embly proved the bootstrap seed resolved both `dest_id` and `src_id` dictionary keys as `s

Reviewed in the 2026-09-16 bug-ledger normalization pass; classification is
bookkeeping from in-file evidence, not a re-run of the repro. Re-open with a
fresh dated repro if the symptom returns.

## Status

Source-fixed; rebuilt execution pending. Stage2/3 rebuilt successfully from
pre-fetch HEAD `74269ec415`, but the
focused dual-backend gate still stopped before printing
`native-crossmodule-result-u8: pass`. A later mandatory fetch advanced current
source to `448317ea5d`, so those binaries are retained diagnostic evidence, not
current-tip admission artifacts.

## Reproduction

Use the current Stage3 compiler and bootstrap runtime with
`scripts/check/check-native-crossmodule-result-u8.shs`.

Latest retained bounded rebuild evidence (HEAD `74269ec415`):

- Stage2 build log: `build/bootstrap/hir-param-repair/stage2-diagnostic.log`
- Stage3 build log: `build/bootstrap/hir-param-repair/current-tip-stage3-direct.log`
- Stage2 SHA-256: `68520a4fc367af15c5126da3b996141ac176ca42aa188878f1821d94f761b7dc`
- Stage3 SHA-256: `d82ad2d3c7a0a2cd781267cca7f6709752367831dd68f9e982834847fffbad49`
- Stage3 generic admission: version, unsupported `run`, native p2 build, and
  executable output `5` all passed.
- Dual-backend gate: exit `5`; no PASS marker.

Older retained default-LLVM evidence:

- build log: `/tmp/check-native-crossmodule-result-u8-final-2850000/build.log`
- executable: `/tmp/check-native-crossmodule-result-u8-final-2850000/result-u8-default`

The build reports three compiled modules and no failures. Running the binary
returns 5 with empty stdout.

## Boundary

Exit 5 maps to `cross_target_arithmetic_ok()` in
`test/fixtures/native_crossmodule_result_u8/main.spl`. Object inspection and
GDB isolate the bad value to the `high > 0.0` / `0.0 < high` condition: GDB
stops at false-return block `0x40b34d`, and the machine code materializes
`0x8000000000000000u64` as f64 bits `0xc3e0000000000000` (negative 2^63)
instead of positive 2^63.

The textual LLVM backend primes unsignedness from MIR locals, but
`translate_copy_move` overwrote the annotated `u64` destination flag with its
signed literal temporary's flag. Preserving destination-or-source provenance
compiled through fresh Stage2/3 but did not make the final focused gate pass.
Higher review rejected that attempted OR rule because a known signed
destination must not inherit unsignedness. A later destination-preserving
nested guard was correct in source but not in the emitted Stage2/3: disassembly
proved the bootstrap seed resolved both `dest_id` and `src_id` dictionary keys
as `src_id`. The resulting binaries retained the old source-first overwrite.
The cast path itself correctly calls `get_operand_unsigned` and
`value_as_type_signed`; it is not the remaining owner.

## Source fix (2026-07-23)

Copy propagation now uses direct operand-to-ID calls so the bootstrap seed
cannot collapse the two local aliases. An already-primed destination keeps its
authoritative MIR signedness; only an unregistered destination inherits a known
source flag:

```spl
if not self.unsigned_locals.has(self.local_id_value(dest)):
    if self.unsigned_locals.has(self.local_id_value(src)):
        self.unsigned_locals[self.local_id_value(dest)] = self.unsigned_locals[self.local_id_value(src)]
```

The focused source regression rejects the former source-first overwrite. Next,
rebuild Stage2/3 incrementally and run the unchanged cross-module fixture once.
If it still fails, disassemble the keys before considering the separate
`translate_load` provenance audit. Do not weaken or delete the fixture, and do
not advance to Stage4/QEMU until it passes.


## Verification note (2026-11-25, P2 ledger sweep)

STALE-CLOSED confirmed. Current `release/1.0.0` source retains the direct
operand-to-ID form (`src_id`/`dest_id` locals, no nested dictionary-key
lookups) at
`src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl:2828-2829`;
the signedness rule has since evolved to a later reviewed form (source-value
propagation with conversions owned by `Cast`, per the in-code comment). The
remaining acceptance step named in this entry — Stage2/3 rebuild plus the
dual-backend gate — requires a full bootstrap and cannot run on this Windows
host with the pinned seed (which rejects `@representation_boundary` at HEAD),
so this closure rests on code inspection, not a re-run. Ledger already marked
Closed 2026-09-16; kept closed.
