# A library module compiled to SMF is not loadable by the dynsmf reader, before and after the object-image layout

**Status:** BLOCKED (P2)

- Severity: P2, blocked (2026-12-26)
- File: `src/os/smf/smf_dynlib.spl:469`

A module without main (pub fn three, pub fn four) compiled to .smf cannot be loaded as a library. This was so with the old code-only layout and is so with the object image. dynsmf_session.spl and packed_lib_builder.spl plan bin/simple compile <module> -o <file.smf> and expect a loadable library.

2026-12-24 rel100-smf-run: smf_dlopen_admitted under bin/seed-new. Old code-only file (Stage 2 efde393263a, 907 bytes): error:lib3 smf target mismatch: platform 17 arch 97; the file holds the single symbol main and no export. Object-image file (1644 bytes): error:lib3 section 0 escapes admitted bytes; smf_dynlib_validate_sections refuses a section of size 0 or outside the file, which of the two was not analysed. smf_artifact_has_export is false for three, four and main in both files. The packed-library command native-build --emit-shared -o lib.so <file.smf> stops at SCV-E-ADMISSION: extra-root-admitted-nothing for both, before any SMF reader runs. src/os is frozen for this lane; the writer side is smf_object_image_writer in src/compiler/80.driver/smf_group_object_adapter.spl.
