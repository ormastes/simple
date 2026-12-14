# Parent-authenticated ordinary SCV alias authority

Executable specification: `test/02_integration/compiler/driver/native_build_alias_generation_cache_spec.spl`.

**Evidence status: NOT_RUN** ? source review only, requires source-matched full self-hosted runtime.

Parent request v2 binds ordered physical-to-logical records and exact source digests/counts. A mutable alias index may only reproduce those records; changed physical targets under an unchanged stamp fail closed. The loader verifies raw row bytes/provenance before memoization; AOT revalidates owner rows against the request-bound digest and projects a separate semantic alias mapping digest into the ordinary file-worker witness. Explicit proof modes and legacy requests retain their prior full authority.

Native criterion: actual multi-batch worker claims with source generations differing in transport but equal projected mapping, named verified hits for part_1, part_2 and main without a final executable restore; changed provider recompilation, unaffected part_2 hit, edited native output and independent clean binary-byte parity; and no claim of success before executing the fixture.

This fixture requires the actual unified file-pool integration, which is not yet present at the standalone bac660-based prototype. Execute only with the integrated source-matched compiler.
