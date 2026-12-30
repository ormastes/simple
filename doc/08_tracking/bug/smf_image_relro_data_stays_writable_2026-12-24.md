# SMF image loader leaves .data.rel.ro writable after relocation

**Status:** FIXED (P2)

- Severity: P2, fixed (2026-12-28)
- File: `src/compiler/99.loader/smf_image_exec.spl:255`

The object-image SMF writer puts .data.rel.ro (constant tables that hold addresses) into the Data section, and smf_image_execute_main_v1 maps Data read-write for the whole run. A native link makes these pages read-only after relocation (RELRO). Loaded code can therefore overwrite a table of function addresses that a native binary protects. Code is read-execute and RoData read-only; only this class is weaker than native.

2026-12-24 rel100-smf-run: found in review of 98db7ccfbc3. Fix: a fourth image region between RoData and Data for sections named .data.rel.ro*, mprotect read-only after smf_image_link_v1. Needs a section kind or name rule in smf_object_image_writer and one more extent in SmfImagePlanV1. Not done in the first loader commit.
