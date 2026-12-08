# No-cache coordinator closure transport

Executable: `test/02_integration/compiler/driver/native_build_no_cache_closure_transport_spec.spl`.

**Native execution pending.** Use a source-matched full self-hosted compiler and
an isolated checkout. Do not run this fixture using the Rust seed.

1. Disable persistent frontend/HIR cache, clear inherited transport, force the
   real coordinator and final native subprocess on the existing three-module
   Hello fixture without passing `--cache-dir`.
2. Require exactly one actual selected-closure publication, the child closure
   reuse trace, a successfully linked executable, exit zero and exact
   `hello cache 42` stdout.
3. Opt in to retained diagnostic transport, open the actual request and selection
   files, confirm the logged request SHA and the exact current source inventory
   generation/digest. This detects child-side reacquisition.
4. Retire the retained directory after confirmed process exit.

Production ownership: the invocation creates a secure temporary parent separate
from the cache namespace, passes it only to the existing closure publisher and
keeps it alive through all child joins. The outer coordinator retires it on
normal or early return after confirmed quiescence; unconfirmed joins preserve
the directory and fail the invocation rather than removing live child input.
Diagnostic retention is explicit. No persistent frontend cache is enabled by
this transport.


## Grouped coordinator regression

The second scenario enters the actual grouped coordinator with clean inherited
closure fields, an explicit cache, and a deliberately invalid downstream group
manifest. It requires exactly one valid parent closure publication, real child
closure-reuse trace, and the independent group-manifest rejection. The stale
group result must be removed; no parse shard child may start. The retained
request and selection are real files whose SHA, generation and current pointer
are compared. This is a negative grouped-result test with a positive closure
admission oracle, **not** grouped product qualification.
