# Seed JIT: struct `==` returns false for equal structs holding an enum and `[u8]`

- Status: open
- Found: 2026-12-13, distributed textual database lane (`simple_distributed_textual_databases_spec.spl`)
- Seed: `simple-local-20261205-lazyjit-beta.exe`, Windows x86_64
- Symptom: comparing two equal struct values with an enum field and a `[u8]` field yields false under the JIT.
- Effect: paged database reads fail with `SCVDB_TYPED_NONCANONICAL`.
- Evidence level: reported from the lane run; no minimal reproducer yet.
