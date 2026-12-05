# Cross-language compile output and cache-lane contract

Executable acceptance: [cross_language_compile_output_contract_spec.spl](../../../../../../test/03_system/app/compiler/feature/cross_language_compile_output_contract_spec.spl).

The benchmark accepts a native application only after the complete expected byte output, empty stderr and successful exit are checked outside the compile timing interval. An exit-zero program with wrong output is not a complete sample.

| SSpec scenario | Actual controls |
|---|---|
| admits only exact stdout, empty stderr and successful child exit | Empty output and exact Hello LF pass; CRLF, missing LF, extra/wrong bytes, stderr and nonzero exit fail; captures truncate stale output. |
| distinguishes fresh, unchanged and changed project compilation | Isolated project/cache paths and distinct source identities; unchanged source identity, edited source identity and changed expected bytes; reject exact-restore signal on fresh/changed project, changed warm source, unchanged edit, or restored-artifact digest mismatch; direct child validation; SDN quoting and optional JSON interoperability export. |

The shell and Python contracts call the production harness helpers. They test orchestration and correctness, not language speed. The integrated modern SSpec requires an admitted Simple test runner; no integrated pass is inferred from the direct shell/Python controls.

Real qualification additionally requires the canonical Stage 3/4 compiler provenance gate, exact artifact hashes, all requested interleaved samples, valid output, cache-state disclosure, and an uncrowded host. Missing peers remain unavailable and no ratio is emitted for incomplete cohorts.

The direct controller additionally rejects unavailable provenance, distinguishes partial controls from complete qualification, and requires canonical content revalidation after measurement before admitting any comparison.

Windows extensionless MSYS tool discovery is resolved to the physical executable before SHA-256 admission.

The fresh-app target is 500 ms for every measured Simple compile and link. The first warmup starts with empty campaign-owned caches. Later fresh projects must start with empty app caches, emit one complete runtime fast-path trace whose entry count fits the preexisting object inventory in the reported cache directory, preserve the nonempty runtime object set byte-for-byte, and pass executable output validation. The receipt records the maximum measured duration. The warm dependency in this fixture is the compiler runtime.
