# Simple Native Build Modes

Executable acceptance: [simple_native_build_modes_spec.spl](../../../../../../test/03_system/app/compiler/feature/simple_native_build_modes_spec.spl).

Exposes three public build presets via `--profile=dev|debug|release` while keeping `--mode` strictly for packaging (`dynload` | `one-binary`) and preserving legacy `--profile=prod`, `--release`, `-g`/`--debug`, and `--xray` compatibility across coordinator and positional routes.

| SSpec scenario | Verified controls |
|---|---|
| resolves canonical dev, debug, and release presets with packaging --mode orthogonal | `dev`, `debug`, `release`, legacy `prod`, and `--mode=one-binary` preset defaults |
| enforces preset -> project -> target -> env -> cli precedence and renders --explain-profile SDN | `simple.sdn` `profiles:` override inheritance, `SIMPLE_LINKER` env override, explicit CLI precedence, canonical SDN provenance |
| enforces positional and coordinator validation parity and fails closed on contradictions | `native_build_flag_needs_value` operand skipping, `cli_native_build_parse_options_v1` `-g`/`--release` O3 + `--debug-info` preservation, `which`-free `probe_build_mode_capability_v1`, invalid `--lto`, contradictory `--profile=release --spy=balanced`, unsupported capability gates |
| connects LTO, Spy, debug-info/storage, and linker selection to compiler options and cache identity | `driver_xray_policy.spy_mode_resolve_v1` & `xray_policy_apply` (`balanced` vs `full_functions`), `llvm_clang_object_args`, raw/MSVC linker flag translation, `compile_options_hash_compute`, `NATIVE_BUILD_SEMANTIC_ENVIRONMENT_FIELDS_V1`, `native_link_options_text_v1`, and internal linker debug/LTO policy |

> Note: PR 2 covers the `--explain-profile` fast-exit and `which`-free linker probing foundation for `REQ-012`; the full `dev` compile-speed optimizations and Stage 4 re-benchmarks land in PR 3.

## Preset Summary

| Preset | Backend (qualified) | Opt Level | Linker Default | Debug Info / Storage | Spy | LTO |
|---|---|---|---|---|---|---|
| `dev` | `cranelift` (fallback `llvm`) | `standard` (`O2`) | `internal` (falls back to `lld` when `debug_info != none` or internal unqualified; `spy` falls back `off` on LLVM) | `line-tables` / `external` | `balanced` | `off` |
| `debug` | `llvm` | `none` (`O0`) | `internal` (falls back to `lld` until internal debug-section preservation qualifies) | `full` / `external` | `full_functions` | `off` |
| `release` | `llvm` | `aggressive` (`O3`) | `native_prefer_mold` (`lld` for LTO) | `none` / `external` | `off` | `thin` |
