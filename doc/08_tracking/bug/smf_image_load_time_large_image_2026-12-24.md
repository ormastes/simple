# SMF image loader needs 1.3 s for a 3.4 MB image

**Status:** OPEN (P2)

- Severity: P2, open (2026-12-24)
- File: `src/compiler/99.loader/smf_image_exec.spl`

simple_smf_run needs 1.28 s and 45 MB to load the 3,430,889-byte image made of the runner's own 117 module objects before the first instruction of the program runs; a small program loads in under 5 ms. A native binary of the same code starts in 2 to 3 ms.

2026-12-24 rel100-smf-run: review of 98db7ccfbc3 measured 1.35 s for a 2.4 MB image. One cause is fixed in the follow-up commit: host and GOT slot lookups were linear scans per relocation (_smf_image_index_of); per-symbol index arrays took the 3.4 MB image from 2.48 s to 1.28 s. The rest was not profiled (perf and ptrace are blocked on this host). Candidates by reading: SmfReaderMemory builds one object per symbol and per relocation, smf_image_plan_v1 and smf_image_link_v1 walk them in Simple code, and relocation values are written one field at a time with native_write calls. A timing print per phase in smf_image_execute_main_v1 would name the share of each.
