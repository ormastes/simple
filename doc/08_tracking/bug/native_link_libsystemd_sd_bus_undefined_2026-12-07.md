# Native link fails with undefined `sd_bus_*` for binaries reaching the installed-supervisor ABI

- **Date:** 2026-12-07
- **Status:** fixed (PR #15026)
- **Blocks:** native builds of `src/app/llm_caret/main.spl` and
  `src/app/simple_orchestrator/main.spl` on Linux under every runtime bundle
  (release/1.0.0 bootstrap peer rebuilds).

## Symptom

`simple native-build src/app/llm_caret/main.spl` on Linux failed the link
with 22 undefined `sd_bus_*` symbols, under the dynload bundle and the
core-C bundle alike:

```
ld.lld: error: undefined symbol: sd_bus_unref
>>> referenced by lib.nogc_sync_mut.io.linux_installed_supervisor_bus_v1.spl
ld.lld: error: undefined symbol: sd_bus_message_at_end
... (too many errors emitted, stopping now)
```

Red evidence: p4rel lane logs `peers/llm_caret.fix9.log` (dynload) and
`peers/llm_caret.fix8.log` (2026-12-06). The lane worked around it by
hand-appending the `/usr/lib/aarch64-linux-gnu/libsystemd.so.0` path to the
link line.

## Root cause

`src/lib/nogc_sync_mut/io/linux_installed_supervisor_abi_v1.spl` binds
libsystemd with plain `extern fn sd_bus_*` declarations (exported for the
supervisor bus/owner modules). Nothing in the native link named libsystemd,
so any binary whose closure reaches those externs left them undefined. The
affected hosts ship only the runtime soname `libsystemd.so.0` — no
`libsystemd.so` dev symlink — so a plain `-lsystemd` would not resolve there
either.

## Fix

`runtime_host_libsystemd_link_flags_v1` (pure) +
`runtime_host_libsystemd_present_v1` (host library-dir probe over the Debian
multiarch, lib64 and plain layouts) in
`src/compiler/70.backend/backend/runtime_compiler.spl`; the LLVM link
orchestrator appends

```
-Wl,--as-needed -l:libsystemd.so.0 -Wl,--no-as-needed
```

on host-targeted Linux links when the soname exists (PR #15026, commit
`1bcf55d7d8d`). `-l:` names the runtime soname directly, so no dev symlink is
needed; `--as-needed` records no `DT_NEEDED` for programs that never call
`sd_bus_*`. No flags off Linux, on cross-target links, or when the library is
absent — the unconditional-hard-`-lsystemd` anti-pattern the SDL precedent
(`doc/08_tracking/bug/linux_native_link_unconditional_lsdl2_2026-09-06.md`)
forbids is avoided.

The module's public API and its plain-extern shape are unchanged, so the
change is body-only for the ABI module.

## Design choice: soname link instead of dlopen

The original fix direction was a dlopen/dlsym binding of the ~35 `sd_bus_*`
entry points (the `runtime_sdl2.c` pattern), so binaries would link with zero
undefined symbols even on hosts without libsystemd and report unsupported at
runtime. The landed fix instead links by soname under `--as-needed`: it is a
compiler-side-only change, keeps the ABI module's direct externs (no
indirection on every call, no mutable function-pointer table), and covers the
actual failure — every affected deployment target is a systemd host where
`libsystemd.so.0` is present. The residual difference: on a host with no
`libsystemd.so.0` at all (non-systemd distros), a binary that calls
`sd_bus_*` still fails at link rather than degrading at runtime.

## Tests

- Red: `runtime_source_list_completeness_spec.spl` 10/11 before the fix
  (the libsystemd flag-selection case absent); llm_caret link failures in
  the lane logs above.
- Green: `runtime_source_list_completeness_spec.spl` 11/11 (Rust seed)
  pinning the flag selection (present/absent soname, non-Linux targets); a
  minimal probe importing
  `std.nogc_sync_mut.io.linux_installed_supervisor_abi_v1.sd_bus_unref`
  links with zero undefined `sd_bus_*` symbols with the post-fix compiler.

## Follow-up (not in this change)

If a non-systemd Linux host ever needs to build these binaries, convert the
ABI module to a dlopen binding per the original direction. The full
llm_caret/orchestrator peer rebuilds that exercise the wired path run in the
p4rel lane.
