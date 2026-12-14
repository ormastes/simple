# Parent-authenticated ordinary SCV alias authority

Executable specification: `test/01_unit/compiler/driver/preclosed_alias_authority_v2_spec.spl`.

**Evidence status: NOT_RUN** ? source review only, requires source-matched full self-hosted runtime.

Parent request v2 binds ordered physical-to-logical records and exact source digests/counts. A mutable alias index may only reproduce those records; changed physical targets under an unchanged stamp fail closed. The loader verifies raw row bytes/provenance before memoization; AOT revalidates owner rows against the request-bound digest and projects a separate semantic alias mapping digest into the ordinary file-worker witness. Explicit proof modes and legacy requests retain their prior full authority.

Native criterion: actual multi-batch worker claims with source generations differing in transport but equal projected mapping, a verified module cache hit without a final executable restore, changed provider native output, and no claim of success before executing the fixture.

The resolver regression creates competing local and source-root modules, obtains independent raw relative and absolute resolutions, then requires distinct memo keys and identical uncached decisions in either order. Since both spellings claim the same logical alias for different targets, the parent finalizer must reject both edge orders.
