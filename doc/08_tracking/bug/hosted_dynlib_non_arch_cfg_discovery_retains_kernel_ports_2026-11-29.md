# Hosted dynlib discovery retains the SimpleOS kernel through a non-arch cfg

Status: source fix implemented; rebuilt native compiler verification pending.

## Retained failure and producer boundary

GitHub Phase Ladder run `46263409535`, Windows job `141347923881`, used source
`4bdea7b1e9731905ba45114ed3d8c16757054936`. Its seed-native attempt compiled
1680/1680 source objects, then failed the GNU Windows compiler link on
`rt_port_inb`, `rt_port_outb`, `rt_port_inw`, `rt_port_outw`, `rt_port_inl`,
`rt_port_outl`, and `rt_port_io_wait`. `SIMPLE_NO_STUB_FALLBACK=1` correctly
prevented publication. The earlier data-observation reader symbol is no longer
reported missing.

The attempt and failure receipts explicitly say `admission: none`,
`exit_status: 1`, and `role: seed-native`. No `PHASE` handoff exists, no new
compiler linked, and its Hello qualification and essentials were not reached.
The retained producer is diagnostic Rust-seed provenance, not a qualified P3.
Local retained evidence is under `build/phase4-ladder-fixed-terminal/`.

Actual object-symbol inspection established this chain:

- `5a0257add9d9d6e7.o` defines the seven
  `os.kernel.arch.x86.port_io_owner` wrappers and references the seven raw
  runtime names through COFF `.refptr` entries.
- Its only archive caller is `891fb5de174c50f2.o`, the mixed
  `os.kernel.arch.x86_64.runtime_hal` owner.
- That owner's only archive caller is `0e17875381828349.o`,
  `os.kernel.memory.vmm_core`, which needs CR3/page-invalidation functions.
- Generated `_init_all.c` explicitly retains the `dylib_async`,
  `dylib_registry`, and `vmm_core` module initializers. Narrow command source
  roots therefore do not remove this already-discovered kernel closure.

## Conditional selection mismatch

`os.posix.dynlib` used `@cfg(baremetal or simpleos)` on its kernel import.
The Rust bootstrap discovery pass in
`compiler/src/pipeline/native_project/discovery.rs` applies
`strip_inactive_cfg_arch_fns`. Its owner, `pipeline/cfg_strip.rs`, deliberately
supports pure architecture conditions only and conservatively retains
non-architecture conditions such as `baremetal` and `simpleos`. Consequently
the conditional import can enter discovery even on Windows; later declaration
selection cannot undo the generated initializer roots.

This is a concrete limitation of using non-arch `@cfg` for early dependency
selection, not evidence that unknown feature conditions should become false.
The fix must not add hosted privileged-I/O stand-ins, disable link checks,
or change freestanding port behavior.

## Correct existing boundary and regression

The production dynlib owner now uses one
`@when(baremetal or simpleos): ... @else: ... @end` block. Both names and the
Boolean expression are supported by the existing early branch-selection
grammar. The Rust owner is `parser/src/cond_compile.rs::select_branches`, used
before import parsing; the Pure-Simple owner is
`src/compiler/10.frontend/core/parser_preprocessor.spl`. Both already share
the conditional-compilation conformance corpus.

The SimpleOS/`none` branch retains the original `dylib_async` import. Hosted
targets retain the original unknown-handle fallback functions. Errno and host
dynamic-loader imports remain outside the branch. No new provider or FFI
declaration is introduced, and the broader non-arch `@cfg` limitation remains
explicit rather than being silently redefined.

The actual production file is added to `owner_files.txt`. Rust parser and
Pure-Simple conformance regressions assert import exclusion, mutually exclusive
fallback declarations, unchanged host-loader visibility, and preserved line
counts for all six corpus OS targets and three architectures. Native compiler
link/Hello qualification remains a separate required gate; authored tests and
branch-selection evidence alone do not establish a new P3 producer.

## Executed boundary evidence

One focused Rust boundary test passed against the actual changed production
file for all 18 OS/architecture combinations. The test linked the unchanged
canonical `parser/src/cond_compile.rs` selector as an rlib, using the installed
`x86_64-pc-windows-gnullvm` Rust target and pinned LLVM-MinGW driver. It did not
invoke a Simple Rust-seed compiler as a test runtime. Result: one test passed,
zero failed; 18 production-source selections checked.

Evidence is retained in `build/phase4-dynlib-guard/run-gnu.log` and
`boundary-verification.sdn`. Initial harness dependency and unavailable local
MSVC linker diagnostics are retained separately, not represented as passes.
The full Rust parser conformance test, Pure-Simple SSpec, native compiler
link/Hello, and freestanding execution remain unexecuted for this change.

## Landed-release integration (2026-11-30)

The production guard retains the landed `baremetal or simpleos` spelling. Both
preprocessors normalize `baremetal` to OS `none`: Pure-Simple
`parser_preprocessor.spl::_pp_os_name` and Rust `cond_compile.rs::normalize_os`.
The actual-owner conformance tests additionally preprocess the same complete
source with the explicit `os="none" or os="simpleos"` guard and compare selected
source across the existing OS/architecture corpus. This preserves the explicit
Boolean OS-comparison regression without changing the landed production guard.
The newly combined conformance cases are UNRUN; no Rust seed is used as a test runtime.
