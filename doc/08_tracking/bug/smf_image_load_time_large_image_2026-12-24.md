# SMF image loader needs 1.3 s for a 3.4 MB image

**Status:** CLOSED (P2)

- Severity: P2, closed (2026-12-31; opened 2026-12-24)
- File: `src/compiler/99.loader/smf_image_exec.spl`

simple_smf_run needs 1.28 s and 45 MB to load the 3,430,889-byte image made of the runner's own 117 module objects before the first instruction of the program runs; a small program loads in under 5 ms. A native binary of the same code starts in 2 to 3 ms.

2026-12-24 rel100-smf-run: review of 98db7ccfbc3 measured 1.35 s for a 2.4 MB image. One cause is fixed in the follow-up commit: host and GOT slot lookups were linear scans per relocation (_smf_image_index_of); per-symbol index arrays took the 3.4 MB image from 2.48 s to 1.28 s. The rest was not profiled (perf and ptrace are blocked on this host). Candidates by reading: SmfReaderMemory builds one object per symbol and per relocation, smf_image_plan_v1 and smf_image_link_v1 walk them in Simple code, and relocation values are written one field at a time with native_write calls. A timing print per phase in smf_image_execute_main_v1 would name the share of each.

## Resolution (2026-12-31)

- **2026-12-31 Lane P (`7e5cb31e0e49be6669be8bbd2d6ab5694bc71882`)**: Landed four pure-Simple fast-load optimizations in `src/compiler/99.loader/smf_image_exec.spl` (direct-to-mmap linking via `_smf_image_link_into_mapping_v1`, lazy zero-alloc symbol scanning via `_smf_image_plan_fast_v1`, zero-alloc raw 24-byte relocation streaming, and fast LE pointer reads plus hoisted `.data.rel.ro` / `note.image` checks) with bit-for-bit x86_64 and AArch64 parity tests in `test/01_unit/compiler/loader/smf_image_fast_load_spec.spl`.
- **2026-12-31 Wave 5F-69 (`linux-x86_64`, Stage-2 `S2_V4` `bf4a6ea820`, `sha256: 970cac46e3870774fe6b69be11c50df26cb298dad2046173b39dc462d5b06fe1`)**: Built live Stage-2 `simple_smf_run` (`core-c-bootstrap`, `--release`, `--threads 1`, `SIMPLE_FILE_WORKERS=1`, `MemoryMax=6G`) and profiled live large-image loads. Eliminated remaining native value-semantics deep copies of `data: [u8]` (`_smf_fast_parse_header_meta` replacing `SmfReaderMemory.from_data`, borrowed-data `_smf_image_plan_fast_core_v1(data, false)` + `_smf_image_link_into_mapping_with_data_v1` with empty `plan.data`) and ~360k per-relocation `Result` enum allocations (`_smf_fast_decode_sym_section_raw`) in `src/compiler/99.loader/smf_image_exec.spl` (`version_bump_required: 0`).
- **Live Linux `x86_64` Stage-2 Verification (`simple_smf_run` `sha256: 5e7ba804f916c788b3e9c8072f4e37c1ffeaca87268dd78a19cc3b79fed3e6da`)**:
  - `large_runnable.smf` (`7,494,282` bytes / `7.15 MiB`, 83 modules, 1,640 sections, 5,952 symbols, 141,520 relocations; 2.18x larger than the 3.43 MB baseline; prints `wave5f69-large-ok linux x86_64` and exits 0): `/usr/bin/time -v` wall time **`0.03 s` (30 ms)** across 5/5 runs (42.7x faster than `1.28 s` baseline; subprocess median `56.72 ms`) and peak RSS **`21,788-22,632 KiB` (median `21.69 MiB`)** (2.07x lower than `45 MB` baseline even at 2.18x file size).
  - `smf_run.smf` (`10,551,684` bytes / `10.06 MiB`, 122 modules, 2,489 sections, 8,783 symbols, 198,299 relocations; 3.08x larger than baseline): `/usr/bin/time -v` wall time **`0.08 s` (80 ms)** across 4 warm runs (down from `100-110 ms`; includes recursive inner load until host symbol guard) and peak RSS dropped from `155,444 KiB` to `93,008-93,472 KiB`.
  - `sha.smf` (`312,811` bytes, 12 modules, 220 sections, 552 symbols, 4,175 relocations; exit 0): median **`3.28 ms`**, peak RSS **`7,744 KiB` (`7.56 MiB`)**.
- **Unit Specs**: `test/01_unit/compiler/loader/smf_image_fast_load_spec.spl` (14/14 PASS) and `test/01_unit/compiler/loader/smf_image_exec_spec.spl` (33/33 PASS).
- **Evidence**: `doc/08_tracking/evidence/wave5f69_smf_image_load_time_s2v4_2026-12-31.md`.
