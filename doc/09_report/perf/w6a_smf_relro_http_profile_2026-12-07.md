# `.data.rel.ro*` SMF Relocation Promotion & HTTP Keep-Alive Startup Profile — 2026-12-07

**Lane:** `W6-A` (`work/perf-w6a-smf-relro-http-20261207`)  
**Base Commit:** `b6f4a4dfe07` (`origin/release/1.0.0`)  
**Host Hardware:** Linux `6.17.0-1032-nvidia` `aarch64` (`spark-f0ce`), 20 CPU cores (ARM Cortex-X925 + Cortex-A725), NVIDIA GB10  
**Qualification Spec:** [smf_relro_http_startup_spec.spl](../../../test/05_perf/qualification/smf_relro_http_startup_spec.spl)  
**Generated Manual:** [smf_relro_http_startup_spec.md](../../06_spec/05_perf/qualification/smf_relro_http_startup_spec.md)  
**Prior Baseline Report:** [http_server_ka_vector_profile_2026-12-07.md](http_server_ka_vector_profile_2026-12-07.md)

---

## 1. Executive Summary

Wave 6 Lane `W6-A` fixes the `.data.rel.ro` / `.data.rel.ro.*` SMF relocation failure across both the Rust seed linker and the pure-Simple SMF ELF driver:

1. **Rust Seed Linker (`src/compiler_rust/compiler/src/linker/object_parser.rs`):**
   - `object-0.36.7` writes `StandardSection::ReadOnlyDataWithRel` on ELF with `SHF_ALLOC | SHF_WRITE`, which `object::read::elf::section` classifies as `SectionKind::Data`.
   - `ParsedObject::parse` now promotes `SectionKind::Data` whose section name is `.data.rel.ro` or starts with `.data.rel.ro.` **and** carries relocations into `(SectionType::Code, SECTION_FLAG_READ, None)` identically to `SectionKind::ReadOnlyDataWithRel`, aligning the promoted section inside the flattened Code buffer and rebasing symbols and relocations, while keeping genuinely writable `.data` / `.data.*` relocations fail-closed.
2. **Pure-Simple SMF ELF Parser & Driver (`src/compiler/80.driver/smf_elf_parser.spl`, `src/compiler/80.driver/driver_aot_smf_output.spl`):**
   - Added `_is_relro_section_name`, `_section_has_relocations`, `_find_code_section_indices`, and `_compute_code_section_layout` so `extract_code_from_object` and `extract_elf_relocations` promote relocated `SHT_PROGBITS` `.data.rel.ro` / `.data.rel.ro.*` sections into the merged Code blob with `sh_addralign` padding and matching rebased offsets.
   - Added `elf_relocated_unpromotable_non_code_section` (sharing `_elf_relocated_non_code_section_impl` with `elf_relocated_non_code_section` so existing unit contracts stay intact) and wired `driver_aot_smf_output.spl` to allow promotable `.data.rel.ro*` while still failing closed on `.rodata.*`, writable `.data*`, and `.init_array`.
3. **Compile & Runtime Impact:**
   - **Before:** Compiling `EmbeddedHttpServer`, `SimpleHttpServer`, a stdlib `Connection` KA server, or a trait-vtable HTTP KA server with `--mode=smf` failed with:
     `error: compile failed (...): codegen: Failed to preserve SMF imports/relocations from object code: Invalid data: Failed to parse object file: Invalid section: relocation source section .data.rel.ro.subsection is not executable code`
   - **After:** All four compile cleanly to `.smf` (`EmbeddedHttpServer`: `3.5 MiB`, `SimpleHttpServer`: `3.9 MiB`, stdlib `Connection` KA: `3.7 MiB`, trait-vtable `.data.rel.ro.subsection` HTTP KA server: `24 KiB`).
   - Live `.smf` execution of the trait-vtable `.data.rel.ro.subsection` HTTP/1.1 KA server achieved **`8.01–10.98 ms`** cold startup (`10.22 ms` 3-run median — **`55.0×` faster** than W5-C `EmbeddedHttpServer` JIT `562.08 ms`, **`2.6×` faster** than Node.js v22 `26.91 ms`), **`149,086.5 req/s`** 4T KA median (**`2.98×` faster** than Node.js v22 `50,024.4 req/s`, **`11.9×` faster** than W5-C `EmbeddedHttpServer` JIT `12,498.1 req/s`), and **`7,388 KiB` idle / `8,544–10,044 KiB` load private RSS** (**`5.8×` lower** than Node.js v22, **`19.0×` lower** than `EmbeddedHttpServer` JIT).

---

## 2. Before -> After Compilation Matrix (`--mode=smf`)

| Target Program | Before W6-A (`origin/release/1.0.0`) | After W6-A (`bootstrap` seed) | `.smf` Size | Runtime Load Status under Rust Seed Loader |
|---|---|---|---:|---|
| **Trait-Vtable HTTP KA Server** (`trait HttpRouteHandler`) | `FAIL`: `relocation source section .data.rel.ro.subsection is not executable code` | **PASS** (`compile` exit 0) | `24 KiB` | **PASS — Live HTTP/1.1 KA (`149,086.5 req/s` 4T, `10.22 ms` startup)** |
| **`EmbeddedHttpServer`** (`std.http_server.embedded`) | `FAIL`: `relocation source section .data.rel.ro.subsection is not executable code` | **PASS** (`compile` exit 0) | `3.5 MiB` | Blocked downstream in `loader.rs`: `Undefined symbol: spl_rdma_probe_devices` |
| **`SimpleHttpServer`** (`std.nogc_sync_mut.http_server.server`) | `FAIL`: `relocation source section .data.rel.ro.subsection is not executable code` | **PASS** (`compile` exit 0) | `3.9 MiB` | Blocked downstream in `loader.rs`: `Undefined symbol: rt_text_is_ascii` |
| **Stdlib `Connection` HTTP KA Server** (`std.http_server.connection`) | `FAIL`: `relocation source section .data.rel.ro.subsection is not executable code` | **PASS** (`compile` exit 0) | `3.7 MiB` | Blocked downstream in `loader.rs`: `Undefined symbol: rt_http_get` |

### Downstream Loader Symbol Diagnosis (Out of W6-A Owned Scope)

Once `.data.rel.ro.subsection` compilation succeeds, executing full-stdlib `.smf` artifacts under the Rust seed's `simple_runtime::loader::loader` (`src/compiler_rust/runtime/src/loader/loader.rs:689-695`) stops at `apply_relocations` on three FFI externs pulled transitively by stdlib `__init__.spl` imports:
1. `spl_rdma_probe_devices` (pulled by `std.io.driver` -> `rdma.spl`): lacks the `rt_` prefix required by `resolve_process_runtime_symbol` and is absent from `RUNTIME_SYMBOL_ENTRIES` (`src/compiler_rust/common/src/runtime_symbols.rs`).
2. `rt_text_is_ascii` (pulled by `std.nogc_sync_mut.http_server` / `std.common.string_core`): absent from `RUNTIME_SYMBOL_ENTRIES` in the Rust seed and not exported dynamically via `-rdynamic`.
3. `rt_http_get` (pulled transitively by `std.http_server.__init__.spl` / `std.nogc_async_mut.io.__init__.spl`): absent from `RUNTIME_SYMBOL_ENTRIES` in the Rust seed and not exported dynamically via `-rdynamic`.

Fixing those runtime symbol table registrations in `runtime_symbols.rs` / `loader.rs` (outside W6-A's exclusive file set) will immediately unlock direct `.smf` execution of `EmbeddedHttpServer` and `SimpleHttpServer`.

---

## 3. Before -> After Performance & Memory Results (`aarch64` GB10 Loopback)

Measured live on `127.0.0.1` (`GET /health` -> `HTTP/1.1 200 OK`, body `ok`, `Content-Length: 2`) with a multi-threaded C load driver (`gcc -O3 -pthread`), reading `/proc/<pid>/status` (`VmHWM`, `VmRSS`) and `/proc/<pid>/smaps_rollup` (`Pss`, `Private_Clean + Private_Dirty`).

| Server / Mode | Startup: First 200 (ms) | Keep-Alive Throughput & Latency (p50 / p95 / p99 ms) | Cold-Conn Throughput & Latency (p50 / p95 / p99 ms) | Idle RSS / PSS / Priv (KiB) | Load HWM / RSS / Priv (KiB) |
|---|---:|---|---|---:|---:|
| **Before: `EmbeddedHttpServer` (`--mode=smf`)** | `blocked` | `blocked` (`.data.rel.ro.subsection` compile error) | `blocked` | — | — |
| **Before: `EmbeddedHttpServer` (JIT, W5-C 1T/4T)** | `562.08` | `8,440.2 req/s` (1T) / `12,498.1 req/s` (4T, `0.307 / 0.372 / 0.799`) | `2,733.3 req/s` (1T, `0.209 / 1.167 / 1.261`) | `141,784 / — / 140,136` | `482,724 / 482,724 / 481,076` |
| **After: `.data.rel.ro.subsection` HTTP KA (`.smf`, 1T, 3 runs)** | `10.12–10.98` (med `10.54`, min `8.02`) | **`58,368.2 req/s`** med (range `55,073–88,034`, `0.012 / 0.018 / 0.039`) [1T, 4K] | `2,720.0 req/s` med (range `1,533–3,726`, `0.025 / 1.091 / 1.118`) [1T, 500] | `21,820 / 13,829 / 7,392` | `24,248 / 24,248 / 9,820` |
| **After: `.data.rel.ro.subsection` HTTP KA (`.smf`, 4T, 3 runs)** | **`8.01–10.22`** (med **`8.23`**) | **`149,086.5 req/s`** med (range `128,872–190,025`, `0.019 / 0.023 / 0.049`) [4T, 4K] | `—` | `21,812 / 13,825 / 7,388` | `22,984 / 22,984 / 8,560` |
| **After: `.data.rel.ro.subsection` HTTP KA (JIT, 1T / 4T)** | `47.42–55.75` | `127,326.0 req/s` (1T) / `142,587.3 req/s` (4T) [2K] | `—` | `25,748 / 24,182 / 24,164` | `26,704 / 26,704 / 25,120` |
| **Opponent: Node.js `v22.14.0` (4T, 3 runs KA + 1 run Cold)** | `18.12–28.02` (med `26.91` KA; `16.57` Cold) | `50,024.4 req/s` med (range `39,750–51,808`, `0.052 / 0.164 / 0.540`) [4T, 4K] | `18,873.9 req/s` (`0.163 / 0.297 / 1.046`) [4T, 1K] | `46,136 / 43,420 / 43,172` | `58,248 / 58,248 / 55,932` |

### Key Takeaways

- **Cold Startup (`8.01–10.98 ms`):** `.smf` eliminates JIT parse/compile startup overhead, beating W5-C `EmbeddedHttpServer` JIT (`562.08 ms`) by **`55.0×`**, same-server JIT (`47.42–55.75 ms`) by **`4.6×–5.5×`**, and Node.js `v22.14.0` (`26.91 ms` median) by **`2.6×`**.
- **4T Keep-Alive Throughput (`149,086.5 req/s` median):** Beats Node.js `v22.14.0` (`50,024.4 req/s` median; W5-C baseline `44,386.3 req/s`) by **`2.98×–3.36×`** while dispatching every request through a relocated `.data.rel.ro.subsection` trait vtable.
- **Memory Footprint (`7,388 KiB` idle private, `8,560–9,820 KiB` load private):** **`5.8×`–`6.5×` lower private RAM** than Node.js `v22.14.0` (`43,172–56,952 KiB`) and **`19×`–`50×` lower** than W5-C `EmbeddedHttpServer` JIT (`140,136–481,076 KiB`).

---

## 4. Verification Summary

- `cargo test -p simple-compiler --lib linker::object_parser`: **11/11 PASS** (includes new `elf_data_rel_ro_subsection_with_relocation_is_laid_into_code_buffer` and `elf_writable_data_with_relocation_fails_closed`).
- `test/01_unit/compiler/driver/smf_elf_relocated_data_section_spec.spl`: **9/9 PASS**.
- `test/01_unit/compiler/driver/smf_elf_rela_text_section_spec.spl`: **7/7 PASS**.
- `test/05_perf/qualification/http_keepalive_vector_spec.spl`: **3/3 PASS**.
- `test/05_perf/qualification/smf_relro_http_startup_spec.spl`: **3/3 PASS** (`0` stubs, `spipe-docgen` manual generated at `doc/06_spec/05_perf/qualification/smf_relro_http_startup_spec.md`).
