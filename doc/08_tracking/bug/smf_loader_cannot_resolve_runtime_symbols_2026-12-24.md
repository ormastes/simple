# SMF loader cannot bind runtime symbols or keep data near code

- Severity: P1 (blocks the SDK: `simple smf-run hello.smf` must print)
- Found: 2026-12-24, lane rel100-smf-run

## Cause

`load_with_intent` (`src/compiler/99.loader/module_loader_compat.spl`) resolves
a relocation only among the symbols the SMF itself defines ("Unresolved symbol
at index ..."), maps code per symbol, and refuses Data/RoData. Compiled code
calls `rt_println`, `rt_string_new` and friends and reaches strings and globals
with 32-bit PC-relative relocations, so no program that prints could load. The
host binary exports no dynamic symbols, and its code is more than 2 GiB away
from mmap memory.

## Fix

`src/compiler/99.loader/smf_image_exec.spl`: one mapping per program, linked in
a byte array first (bounds checked), then written once and sealed (code and
veneers RX, GOT and read-only data R, data RW). Undefined symbols bind only
through `spl_host_symbol_address_v1` (`src/runtime/runtime_alloc_observer.c`),
a table generated into `src/runtime/runtime_alloc_observer.c` from the standard
library's `extern fn` declarations and the backend's emitted `rt_*` names
(`scripts/check/check-smf-host-symbol-table.shs`, which also verifies it). Whole
objects name functions their program never calls, so a call to a name outside
the table (or one the binary does not contain) is bound to a trap: it prints
`runtime symbol X is not offered to loaded code` and exits 1 when the call is
reached. Any other use of such a name (its address, a data read) is a load
error naming it. `moduleloader_execute_smf` and `simple_smf_run` use this path.

## Open

- ELF x86_64 only. The table is empty on Mach-O and COFF.
- The table is a linking limit, not a sandbox: loaded code is native code in
  the runner's process.
- The lazy loader (`loader/module_loader.spl`) and the grouped Phase 4 route
  are unchanged.
