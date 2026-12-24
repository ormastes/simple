# SMF packaging refuses relocated `.rodata`, probably a `match` jump table

- Status: VERIFICATION PENDING (default SMF mode changed in source; needs a retest with a release candidate that contains it)
- Severity: P2
- Owner: `src/compiler/80.driver/smf_elf_parser.spl` (refusal), `src/compiler/70.backend/backend/llvm_backend_tools.spl` (object emission flags)

## Symptom

`ormastes/simple-caret-suite` CI, linux-x86_64, `simple-bootstrap-1.0.0-rc.83-linux-x86_64.spk`,
extra compile check of `tests/standalone_suite_check.spl`
(run https://github.com/ormastes/simple-caret-suite/actions/runs/51483394271, attempt 2):

```
[build] phase=smf_package state=failure unit_kind=modules done=0 total=76 ...
error: SMF part lib.common.process.observation_v4: SMF packaging keeps Code relocations only, but the object relocates non-code section .rodata.lib.common.process.observation_v4.pov4_clock_kind; its relocated constants cannot be represented in --mode=smf output
```

The program only has `use std.io_runtime`; the module arrives through that import.
On rc.81 the same check stopped earlier, at `extracted empty code section`
(fixed by #20119).

## Cause

`pov4_clock_kind` is a `match` on an `i64` with four dense arms and a default.
Dense integer matches are lowered to a switch, and LLVM can emit a switch as a
jump table: relocated code addresses in `.rodata.<function>`. SMF output keeps
only code relocations, so the packager refuses the module.

This is inferred, mainly from the section name; the object was not disassembled.
The function's shape alone does not explain it: the same module has other dense
integer matches before this one (from `pov4_packet_kind` on), and the error names
only one section. Relocated `.data.rel.ro*` sections are already accepted, so a
plain lookup table is less likely. `src/compiler/00.common/cache_contract/canonical_cache_codec_v1.spl`
already uses `if`/`elif` with the comment "to avoid emitting .rodata jump tables
in SMF", so the limit was known but not recorded.

## Effect

Any program compiled to SMF fails when a module it reaches has such a `match`.
User code cannot avoid it when the `match` is in the standard library.

## Fix direction

Do not emit jump tables for objects that will be packaged as SMF (LLVM function
attribute `"no-jump-tables"="true"`, or `-fno-jump-tables` on the clang path).
That covers every module; rewriting single functions as `if`/`elif` does not.

## Done when

The extra compile check of simple-caret-suite passes with a release candidate
that contains the fix, and a spec packages `lib.common.process.observation_v4` itself, not only a small
module with a dense integer `match`.

## Update 2026-12-25: the default SMF mode no longer refuses it

Release changed the default SMF mode to `object_image` (98db7ccfbc3, c22575c52e8). That mode does not call
`smf_object_packaging_error`, the check that raised this error. Both compilers were run on
`tests/standalone_suite_check.spl` of simple-caret-suite 6ca494872b, linux-x86_64
(https://github.com/ormastes/simple/actions/runs/51622130796):

| compiler | result |
|---|---|
| rc-1.0.0-rc.84, without the mode change | refused, same error as above |
| phase 1 built from release c31ed86c4, with it | packaged; `pov4_clock_kind` is in the file |

Not shown: that the packaged SMF runs. The check still applies to the explicit non-default modes and to the macOS
fallback, so a dense `match` can still be refused there. PR #20473 (turn jump tables off for SMF parts) was closed
because the default path does not need it; it is the starting point if one of those modes has to support this.
