# SMF loader cannot bind runtime symbols or keep data near code

**Status:** VERIFICATION PENDING (P1)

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

## After review of 98db7ccfbc3

the family exclusions are gone; a name is left out only when the runtime bundle the SDK tools are built with (core-c-bootstrap) gives it no address in a binary that holds the loader (scripts/check/smf_host_symbol_absent_elf.txt, generated from that bundle's libsimple_rt.a). Weak table references do not take archive members into the binary, so the loader roots one function of each member it does not use itself (smf_mmap_native.spl) and check-smf-image-native.shs --check-table verifies the BUILT runner: PASS, 1501 listed names, each has an address in a runner built with --runtime-bundle core-c-bootstrap. Runner 1,447,000 bytes stripped (1,159,944 before). Limit of this mechanism: a root is a strong reference in compiler source, so it is possible only for a member that every runtime profile builds and whose function the seed's interpreter registers. Nine archive members have no root and their names (442, among them spl_dlopen and rt_cuda_* in runtime_dynload) are out although a native program can link them: runtime_dynload, platform/async_driver, counterpart_abi_runtime, runtime_retained_private_credential_v1, runtime_cranelift_bridge_stub, runtime_https_openssl_core, runtime_core_exports (profile-only), runtime_wire_hex and runtime_cache_host_authority_v1 (not in the interpreter registry). A call to one stops with the error naming the function. The fix that does not depend on profiles is on the link line: link libsimple_rt.a with --whole-archive, or one --undefined per table name (retained_symbols, archive_retention.spl), for a binary whose objects reference spl_host_symbol_address_v1. Not done: it cannot be verified without a compiler built from this source.
