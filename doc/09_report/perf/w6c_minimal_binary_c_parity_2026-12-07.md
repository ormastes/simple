# Wave 6C Report — Minimal Native Binary Size C-Parity (2026-12-07)

**Date:** 2026-12-07 (KST)  
**Branch / Base:** `work/perf-w6c-min-binary-parity-20261207` on `origin/release/1.0.0` (`b6f4a4dfe078`)  
**Host:** `Linux 6.17.0-1032-nvidia aarch64` (ARM64)  
**Honesty Rule:** All binary sizes, `llvm-size -A` breakdowns, `DT_NEEDED`, SHA-256 digests, and `fork` + `execvp` + `wait4(RUSAGE)` + `CLOCK_MONOTONIC` timings (`2` warmups, `30` measured runs, exact stdout + exit-code oracle verification) were directly measured on this host.

---

## 1. Root-Cause Diagnosis (Why Wave 5A `exit` = `7,096 B` & `hello` = `27,800 B` vs C `4,384–4,792 B`)

Inspection of baseline `main.o` relocations (`readelf -r`), link maps (`-Wl,--Map`), and `llvm-size -A` / `nm` revealed four distinct sources of unnecessary ELF size:

1. **Cranelift unreferenced `UND` symbols triggered full runtime shim wiring (`stubs.rs`):**
   - `exit` (`fn main() -> i64: 0`) emits `UND` symbols in `.symtab` (`nm -u` non-empty) even though `readelf -r main.o` contains **0 relocations**.
   - Pure-stdout `hello` (`println("Hello World")`) only relocates `rt_string_new_literal` and `rt_println_value` — zero CLI-args symbols (`rt_get_args`, `rt_cli_get_args`, `sys_get_args`, `spl_arg_count`, etc.).
   - Because `build_main_shim` previously gated on `nm -u` (`object_has_undefined_symbols`), both `exit` and `hello` unconditionally emitted calls to `spl_init_args(argc, argv)`, `__simple_runtime_init()`, `__simple_runtime_shutdown()`, and weak `__module_init`, dragging `spl_init_args` -> `simple_runtime_filter_startup_args` + `rt_install_crash_handler` (`_spl_crash_handler`, `_spl_fault_class` strings, `backtrace`, `backtrace_symbols_fd`, `snprintf`, `sigaction`) and `fflush(stdout/stderr)` into `exit` (`1,176 B` `.text`, `444 B` `.rodata`, `20` `.dynsym` entries) and `hello`.
2. **`rt_core_format_enum` / `rt_core_format_array_like` pulled `rt_value_float` + `core_float_slab` + `rt_array_get` (`runtime_native.c`):**
   - `rt_println_value` -> `rt_core_print_value_to` -> `rt_to_string` -> `rt_core_format_enum` called `rt_array_len` / `rt_array_get`, whose `RT_CORE_ARRAY_FLAG_F64_PACKED` branch called `rt_value_float(...)`, dragging the entire `core_float_slab` allocator (`rt_value_float` `1,520 B` + slab helpers + `pthread_key_create`/`pthread_setspecific`/`mmap`/`munmap`/`madvise` + `.tbss`) into `hello`.
   - `rt_core_format_array_like` similarly boxed `F64_PACKED` elements with `rt_value_float` only to unbox them immediately via `rt_to_string`.
3. **Co-located `SPL_BSS_SECTION` / `SPL_TEXT_SECTION` groups prevented per-symbol GC (`runtime_native.c`):**
   - Remaining un-annotated static tables (`rt_host_gpu_queue_in_flight_*` `4 MiB`, `rt_core_immortal_shards`, `rt_core_immortal_readers`, `core_float_slab_dir`, `rt_enum_name_slots`, `rt_enum_intern_table`, `sha256`/`sha512`/`xxh3c`/`glyph` constant tables) needed isolated `SPL_BSS_SECTION` / `SPL_RODATA_SECTION` / `SPL_TEXT_SECTION` attributes, with distinct sections for `spl_enum_names` vs `spl_enum_intern` (`114 KiB` `.bss` savings) and distinct per-function sections for `rt_print_value` / `rt_println_value` / `rt_eprintln_value`.
4. **Build-ID note / non-uniform `--icf=all` on stripped minimal links (`native.rs` & `llvm_native_link_hosted_support.spl`):**
   - `native.rs` (`link_with_target`) and `llvm_native_link_hosted_support.spl` did not pass `--build-id=none` (nor `-Wl,--icf=all` on the hosted explicit link options path) for stripped minimal ELF links while guarding GNU `ld` (`ld.bfd`), which rejects `--icf=*`.

---

## 2. Implemented Changes

- [stubs.rs](file:///tmp/simple-perf-w6-min-bin/src/compiler_rust/compiler/src/linker/native_binary/stubs.rs): Added `scan_object_reloc_requirements` (`object::ObjectSection::relocations`), `is_cli_args_symbol`, and `generate_main_shim_source` inside `build_main_shim` so `spl_init_args(argc, argv)`, `__simple_runtime_init()`, `__simple_runtime_shutdown()`, and `__module_init()` are emitted only when referenced by `main.o` relocations (or extra linked objects/archives), while preserving full `spl_init_args(argc, argv)` wiring for `hello-args` and `hello-file`.
- [native.rs](file:///tmp/simple-perf-w6-min-bin/src/compiler_rust/compiler/src/linker/native.rs): Added `add_elf_minimal_strip_flags` in `link_with_target` to emit `--build-id=none` on stripped Linux/FreeBSD ELF links (`Mold`, `Lld`, `Ld` when `--build-id` is not already specified), alongside existing `--icf=all` on `Mold`/`Lld` (GNU `Ld` remains guarded against `--icf=all`).
- [llvm_native_link_hosted_support.spl](file:///tmp/simple-perf-w6-min-bin/src/compiler/70.backend/backend/llvm_native_link_hosted_support.spl): Added `llvm_native_minimal_strip_size_flags_enabled_v1` and `llvm_native_icf_all_supported_v1`; `llvm_apply_explicit_link_options` now appends `-Wl,--build-id=none` and (when not GNU `ld`/cross) `-Wl,--icf=all` on stripped non-debug minimal ELF links.
- [runtime_native.c](file:///tmp/simple-perf-w6-min-bin/src/runtime/runtime_native.c): Defined `SPL_RODATA_SECTION` and `SPL_TEXT_SECTION`; isolated remaining static `.bss`/`.data`/`.rodata` tables and startup/stdio/crash helpers into distinct sections (`spl_enum_names` vs `spl_enum_intern`, `spl_immortal_*`, `spl_crypto_*`, `spl_xxh3`, `spl_glyph`, `spl_println_str`, `spl_println_value`, `spl_init_args`, etc.); extracted shared `rt_core_push_array_elements` using `rt_raw_f64_to_string` directly so `rt_to_string` / `rt_core_format_enum` / `rt_core_format_array_like` no longer pull `rt_value_float` + `core_float_slab` + `rt_array_len` + `rt_array_get`.

---

## 3. Before -> After Stripped ELF Size, `llvm-size -A`, Startup, RSS & `DT_NEEDED`

### 3.1 `simple-seed-native` (`compile --native` on ARM64, `2` warmups / `30` runs)

| Tier | Config | Status | Launch p50 (ms) | Launch p95 (ms) | Peak RSS (KiB) | Unstripped (B) | Stripped (B) | `DT_NEEDED` | Stripped Binary SHA-256 |
|---|---|---|---:|---:|---:|---:|---:|---|---|
| `exit` (`M00`) | Wave 5A (`lld`, §4.1) | complete | 0.671 | 0.765 | 932 | 7,392 | 7,096 | `libc.so.6` | — |
| `exit` (`M00`) | **W6-C After (`lld`)** | complete | **0.629** | **0.755** | **876** | **5,648** | **3,816** | `libc.so.6` | `84af67d77cfae2673d9ab194e9cd127db03a972e719f6e08bf585aef8f43762f` |
| `exit` (`M00`) | **W6-C After (`mold`)** | complete | **0.593** | **0.700** | **888** | 28,624 | **15,832** | `libc.so.6` | `649233518cdc4edc513313646a78bded1317ec88b1b6c821ab7d76e120897dee` |
| `hello` (`M01`) | Wave 5A (`lld`, §4.1) | complete | 0.712 | 0.841 | 1,092 | 28,088 | 27,800 | `libc.so.6` | — |
| `hello` (`M01`) | **W6-C After (`lld`)** | complete | **0.689** | **0.833** | **1,080** | **24,184** | **16,320** | `libc.so.6` | `ff40dda273ff9b5495d8808959db8542184b166dbd58a068aa60493090f954cc` |
| `hello` (`M01`) | **W6-C After (`mold`)** | complete | 0.735 | 0.851 | 1,092 | 47,368 | **27,712** | `libc.so.6` | `b4b0224d4ae633948a3f4133b618b6ca981c0eb7dee8c2c4cd3cfa81b27c390a` |
| `hello-args` (`M02`) | Wave 5A (`lld`, §4.1) | complete (`exit_0`) | 0.499 | 0.845 | 1,092 | 31,888 | 31,600 | `libc.so.6` | — |
| `hello-args` (`M02`) | **W6-C After (`lld`)** | **complete (`exit_0`)** | 0.717 | 0.817 | 1,084 | 31,472 | **21,784** | `libc.so.6` | `fe65e83d7589f7d44b0e137cf22b3814120c856499636ba787cd3ceae678442e` |
| `hello-args` (`M02`) | **W6-C After (`mold`)** | **complete (`exit_0`)** | 0.748 | 0.957 | 1,096 | 54,552 | **32,696** | `libc.so.6` | `4a694a3744fc8924bf9a4bf91043fb2fe2d01c16add88b31fc16e64eb53812b1` |
| `hello-file` (`M03`) | Wave 5A (`lld`, §4.1) | complete (`exit_0`) | 0.762 | 1.048 | 1,100 | 38,496 | 38,208 | `libc.so.6` | — |
| `hello-file` (`M03`) | **W6-C After (`lld`)** | **complete (`exit_0`)** | **0.716** | **0.820** | 1,136 | 37,840 | **26,152** | `libc.so.6` | `ee075b46615d588713cd9037f9b5021ee20df427ca5d03076bb4d4a4fc9eeaa9` |
| `hello-file` (`M03`) | **W6-C After (`mold`)** | **complete (`exit_0`)** | **0.695** | **0.859** | 1,100 | 60,840 | **36,752** | `libc.so.6` | `1b5600a2465028ad35d1a55da2581d60b2b241641c2dc0254a0e0140071e7ff8` |
| `tui-core` | Wave 5A (`lld`, §4.1) | complete | 0.457 | 0.814 | 1,256 | 33,168 | 32,880 | `libc.so.6` | — |
| `tui-core` | **W6-C After (`lld`)** | complete | 0.703 | **0.794** | **1,244** | 32,872 | **21,432** | `libc.so.6` | `bf5b0d7a0c357493d9f99120cc47441b3bd390ffe73f356f91fcb0848c1627e9` |
| `tui-core` | **W6-C After (`mold`)** | complete | 0.690 | 0.890 | 1,252 | 52,224 | **30,680** | `libc.so.6` | `72206cb1502daa8c72f0358d6a0ae073ae3f1ed7e2d88d70e4b379bdc229e1c0` |
| `tui-heavy` | W6-C (`lld`) | unavailable (`seed-native-compile-failed`) | — | — | — | — | — | `semantic: native binary requires a main function` | — |

### 3.2 Direct C & `simple-c-rt` Opponents on Same Host

| Tier | `c-clang-mold` Stripped (B) | `c-gcc-o3` Stripped (B) | `c-clang-lld` Stripped (B) | `simple-c-rt-clang-lld` Stripped (B) | `simple-seed-native(lld)` Stripped (B) | Ratio vs `c-clang-lld` |
|---|---:|---:|---:|---:|---:|---:|
| `exit` (`M00`) | 4,384 | 4,560 | 4,600 | **7,040** (`0.636 ms`) | **3,816** (`0.629 ms`, `876 KiB`) | **0.83× (smaller than C)** |
| `hello` (`M01`) | 4,632 | 4,728 | 4,792 | **7,504** (`0.625 ms`) | **16,320** (`0.689 ms`, `1,080 KiB`) | 3.41× |
| `hello-args` (`M02`) | 4,648 | 4,760 | 4,808 | **7,720** (`0.640 ms`) | **21,784** (`0.717 ms`, `1,084 KiB`) | 4.53× |
| `hello-file` (`M03`) | 5,040 | 5,520 | 5,184 | **7,728** (`0.673 ms`) | **26,152** (`0.716 ms`, `1,136 KiB`) | 5.04× |
| `tui-core` | 4,760 | 4,856 | 4,904 | — | **21,432** (`0.703 ms`, `1,244 KiB`) | 4.37× |

### 3.3 `llvm-size -A` Section Breakdown (`simple-seed-native` with `lld`)

| Tier | `.text` (B) | `.rodata` (B) | `.dynsym` (B) | `.data` (B) | `.tbss`/`.tdata` (B) | `.bss` (B) | Stripped Total (B) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `exit` (Before `b6f4a4d`) | 1,176 | 444 | 480 | 0 | 0 | 96 | 6,968 |
| `exit` (**W6-C After**) | **140** | **0** | **96** | **0** | **0** | **0** | **3,816** |
| `hello` (Before `b6f4a4d`) | 14,676 | 1,100 | 864 | 24 | 160 | 184,672 | 23,016 |
| `hello` (**W6-C After**) | **9,800** | **656** | **528** | 24 | **120** | **184,600** | **16,320** |
| `hello-args` (**W6-C After**) | 13,624 | 1,389 | 744 | 24 | 120 | 184,672 | 21,784 |
| `hello-file` (**W6-C After**) | 17,388 | 1,392 | 864 | 24 | 208 | 184,672 | 26,152 |
| `tui-core` (**W6-C After**) | 12,120 | 988 | 552 | 24 | 120 | 184,856 | 21,432 |

Note: `readelf -n` confirms zero `.note.gnu.build-id` sections in both `lld` and `mold` stripped binaries.

---

## 4. Verification Verdicts

- `cargo test --locked -p simple-compiler --lib linker::native`: **67 passed, 0 failed, 1 ignored** (`linker::native` + `linker::native_binary`).
- `test/01_unit/compiler/backend/hosted_c_target_guard_spec.spl`: **26/26 passed**.
- `test/05_perf/startup/binary_size_slim_closure_spec.spl`: **7/7 passed**.
- `test/05_perf/qualification/statistical_and_storage_gates_spec.spl`: **9/9 passed** (`0` stubs; `doc/06_spec/05_perf/qualification/statistical_and_storage_gates_spec.md` regenerated via `spipe-docgen`).
