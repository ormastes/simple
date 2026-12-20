# Executable lifetime: fail-closed source slice

Source base: `12c4576dea8a47c3d1675e5d2bc4f9764d57f4ad` as checked out for
`work/jit-loader-lifetime-20261202`. This is an implementation draft, not native
execution qualification. No new build or test was run in this lane.

The inspected mapper exposes raw addresses; image-byte hot-swap readers do not
retain those mappings, GOT/data, return addresses, callbacks or direct callers.
Neither elapsed epochs nor a successful candidate relocation proves that an old
generation has drained. Adding a load-then-increment reader counter would also
leave a reclamation race, so this slice adds no alleged call lease.

The mapper records retained executable ownership by exact internal mapping key
and generation, checking the address when retaining one symbol. A retained key
cannot be replaced or unmapped. Successful cold module publication retains its
owner, including segment/data/GOT resources; successful JIT mapping retains its
exact key before exposing the address. The retained state has no release API.
Generation exhaustion refuses mapping rather than wrapping its identity.

Live module replacement is explicitly unsupported until executable call/export/
dependency draining is integrated. It returns `SMF-E-LIFETIME-UNQUALIFIED` before
reading or allocating a candidate, preserving the old valid module. Thus repeated
replacement requests cannot grow a retired-generation queue. This is a necessary
restriction of an unsafe path, not completion of REQ-08 or concurrent hot reload.

`moduleloader_try_unload_v1` exposes typed refusal for retained owners; the old
void unload facade delegates and leaves a refused owner intact. The matching
`moduleloader_try_destroy_v1` returns typed refusal while the void destroy facade
retains services when executable owners remain. Direct GOT/data release helpers
also refuse retained owners. Unpublished construction cleanup
still uses the existing release paths before a successful publication is marked.
The age sweeper removes absent tracking entries but never requests code unmapping.
An unsuccessful byte intake no longer maps legacy symbols and inserts a module
before returning its original error; it returns that error without publishing a
failed candidate. This preserves the existing failure result and removes its
observable partial state.

The native group loader stages export addresses in a fresh private dictionary
for SCC relocation and installs public bindings only after relocation, sealing,
identity-slot preparation and retention of every batch owner. Existing imported
module owners are retained as outgoing direct-call/data dependencies. An import
with only a raw address and no consistent loaded-module owner is refused during
preflight. Failed batches are still unretained, so rollback can release their
exact staged owners. All members of a published cyclic group remain resident;
the former test expectation that unload frees cross-referenced code/data is
replaced by typed-refusal and retained-address/readback assertions.

Pinned replacement still checks the existing cached-unit identity authority
against fresh artifact bytes before lifetime refusal. ABI mismatch keeps its
specific error. An identity-matching replacement preserves the old module,
symbol addresses, image generation and executable allocation count. It neither
invalidates provider caches nor mutates image slots while checking admission.

Invariants for the scoped composition with serialized loader mutation/resolution:

- A retained key continues to name the same executable generation and GOT.
- Refused replacement allocates no candidate and does not change dispatch.
- Refused unload/destroy does not release code, data, GOT or metadata services.
- Age alone never calls the mapper's reclamation operation.
- No counter or image-byte pin is presented as executable-lifetime evidence.

The focused spec exercises actual mapper/sweeper policy with inert records; it
does not count as machine-code execution, OS memory, active-frame, exception,
callback, GC, observer-map or native thread-safety evidence. The source still
needs the required compiler/lib/MCP checks and native smoke gates on an identified
source-aligned runtime. Existing direct low-level mapping users and other loader
publication entry points, including the separate root compatibility mapper,
require a caller audit before broad qualification. The existing cold-module
closure has no admitted byte budget; `max_cache_size` is not repurposed as one.
Immutable generation descriptors, bounded code-cache admission, metadata leases,
race-safe acquisition and a proven drain protocol remain follow-up work.
