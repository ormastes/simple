# The `context <object>:` specs cannot link on Windows

- Id: context_object_specs_cannot_link_on_windows_2026-12-30
- Status: closed
- Specs: `test/01_unit/compiler/10.frontend/context_object_block_repro_spec.spl`
  (0 of 1 pass) and `context_object_block_prevention_spec.spl` (1 of 4 pass)

Measured 2026-12-30 on Windows x86_64 with LLVM 23.1.1 on the path:

```
lld-link: warning: ignoring unknown argument '--gc-sections'
lld-link: error: could not open 'm.lib': no such file or directory
lld-link: error: could not open 'pthread.lib': no such file or directory
lld-link: error: could not open 'dl.lib': no such file or directory
```

`test/helpers/native_program_run.spl` links with Linux flags and says that its
callers skip on other hosts. These two specs, added by fe73c603f31, have no
`host_os()` guard. The compiler is not at fault: the failure is after the LLVM
IR is made. The lowering checks of the same specs do not need the link.

Repair: guard the native part as other callers do (for example
`test/01_unit/compiler/50.mir/array_local_overwrite_push_release_spec.spl`), or
give the helper Windows link flags, which would also cover its other callers.

Fixed 2026-12-30: updated `test/helpers/native_program_run.spl` to link the 4 required Windows runtime C units (`runtime_simd_dispatch`, `runtime_process`, `runtime_process_tree`, `runtime_process_owned`) plus Windows import libraries and `-Wl,/OPT:REF` when `host_os() == "windows"` (leaving POSIX flags unchanged). Verified with MSVC LLVM 23.1.1 `clang.exe`: `context_object_block_repro_spec.spl` 1/1 PASS, `context_object_block_prevention_spec.spl` 4/4 PASS, `compound_assign_struct_operator_spec.spl` 1/1 PASS (1 skipped).
