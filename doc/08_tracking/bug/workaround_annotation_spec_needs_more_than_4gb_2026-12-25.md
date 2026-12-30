# workaround_annotation_format_spec has no result within 4 GB (2026-12-25)

Status: verification_pending

`test/01_unit/app/bug/workaround_annotation_format_spec.spl`, run alone on the Rust
seed (`SIMPLE_JIT_SPEC_ENTRY=1 simple run <spec>`) under a memory limit of 4 GB:

- commit feb4fea384c: killed by its own limit at 4,180,840 kB resident after 35 s of
  processor time; no case had printed a result.
- the same commit with the changes of the pure-Simple database that followed: the same end.

So the spec neither passes nor fails there, and the later changes are not the reason.
Which case needs the memory was not measured. The last two load the whole merged bug
database and parse every file under `src/` that has an annotation.
