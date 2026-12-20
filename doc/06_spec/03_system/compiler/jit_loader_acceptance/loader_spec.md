# Loader ownership, file reuse and resource admission

**Status:** AUTHORED_UNRUN. **Document kind:** AUTHORED_MANUAL, not generated output.

**Requirements:** REQ-08, REQ-10, REQ-11. **Authored scenarios:** 10; no executed-case result is inferred.

**Source:** [loader_spec.spl](../../../../../test/03_system/compiler/jit_loader_acceptance/loader_spec.spl).

**Source SHA-256:** `5f7dfbf1e036149079c84098b5200117bd2487a6cbf7296fd0d532c8a22f2d31`.

These workflows target host loader/file-cache behavior and explicit refusal while code lacks a drain proof. No actual native outputs are claimed. Canonical docgen is BLOCKED: one RC71 smoke requested 180 seconds, loaded a 2,110-file closure and reached parsing 10 before supervisor termination; observed wall including termination was 196.295 seconds. No manual was produced; stub status is UNKNOWN. Local-only receipt: `build/jit-loader-evidence/manual-docgen-smoke-20261202/receipt.sdn` (ignored artifact; not a GitHub link).

The [retained diagnostic receipt](../../../../../doc/09_report/compiler/evidence/jit_loader_acceptance_docgen_2026-12-02.sdn) preserves the actual supervisor result without reclassifying it as generator success.

## Scenarios

### should keep both callable owners and cyclic data edges after refused unload

1. Create two target-pinned native functions with reciprocal data relocations.
2. Call the published native entries and verify both relocated dependencies.
   - Expected: native calls return `7` and `11`; each eight-byte data edge equals the independent little-endian encoding of the other function's retained address.
3. Refuse unload without draining evidence and keep the same code and data callable.
   - Expected: both unload errors begin `SMF-E-LIFETIME-UNQUALIFIED:`; function addresses, executable-memory count and reciprocal data bytes remain unchanged; the subsequent call returns `7`. This does not exercise an active frame during concurrent unloading.

### should leave services cold when unloading an absent module

1. Create an empty loader without executable mappings.
2. Unload a missing module through the production typed API.
   - Expected: success, zero modules and heavy services remain uncreated before and after the request.

### should reject a raw import address without a lifetime owner before mapping

1. Create a real artifact whose import has an address but no retained module owner.
2. Require an ownership refusal without allocating executable memory.
   - Expected: an error, no heavy services, zero modules and unchanged executable-memory count.

### should reuse the same file mapping and preserve complete artifact bytes on a hit

1. Write a valid SMF into a fresh exclusively owned directory.
2. Read the same artifact again through the production cache.
   - Expected: identical mapping address, one cache miss, one hit, one cached entry and every mapped byte equal to the complete written artifact.
3. Release the owned file mapping after all byte comparisons.
   - Expected: zero cached entries and zero cache-accounted memory.

### should reload changed artifact bytes after an explicit cache eviction

1. Cache the original file and release its mapping before replacing owned bytes.
   - Expected: eviction succeeds and the path is no longer cached.
2. Map the changed file and compare against its new complete bytes.
   - Expected: exact new artifact bytes, inequality with the old artifact, two misses and zero hits; clearing leaves zero entries. This is explicit eviction, not automatic semantic invalidation.

### should return a cache miss error without retaining a missing file mapping

1. Select an absent child path inside a fresh owned directory.
2. Request the missing file through the production cache owner.
   - Expected: error, path not cached, zero entries/memory and one recorded miss.

### should admit a one-module batch at its bound and retain its callable resource

1. Create one native function within the explicit one-module admission bound.
   - Expected: one module, a retained executable record and a positive increase over the sampled resource count.
2. Call the admitted entry and refuse destruction without a drain proof.
   - Expected: successful constant return `23`; destruction error begins `SMF-E-LIFETIME-UNQUALIFIED:`; entry address and sampled resident resource count remain unchanged.

### should refuse generation exhaustion before allocating or recording new code

1. Place the real mapper at its declared generation-capacity boundary.
2. Request one further mapping and keep allocation and ownership unchanged.
   - Expected: error beginning `SMF-E-LIFETIME-CAPACITY:`, zero records/bytes and unchanged executable-memory count. The generation `2147483647` is injected boundary state, not billions of executed generations.

### should reject an invalid batch bound before initializing loader services

1. Create a cold loader and submit an invalid zero-module capacity.
   - Expected: error containing `module bound is invalid`.
2. Confirm admission did not start services or allocate executable resources.
   - Expected: heavy services remain cold, module count stays zero and executable-memory count is unchanged.

### should release unpublished code and data when a mapped batch fails relocation

1. Build two real artifacts with an overflowing data relocation in the second.
2. Let the production relocation owner reject the overflowing Abs32 value.
   - Expected: an error containing `relocation failed` for an addend of `4294967296` in a 32-bit field.
3. Verify rollback removed every unpublished module, data section and code record.
   - Expected: zero module/global-symbol/address/data-section/mapper-record entries and original executable-memory count. The test also requires evidence that mapping occurred before rollback; an earlier refusal cannot satisfy this case.

<details>
<summary>Native fixture, ownership discipline and remaining gates</summary>

The existing `secure_temp_dir` owner creates private fixture directories, which remain for diagnosis. `SmfWriter` produces actual artifacts. Native bodies are x86-64 `mov eax, imm32; ret` zero-argument integer functions. Compile-time process ISA must be x86-64; OS selection admits Windows, Linux or FreeBSD provider paths. Unsupported setup fails rather than skipping or passing. Raw reads/calls require a checked retained code/data owner; comparisons precede eviction and no stale address is reused after successful destruction.

No active native frame, concurrent replacement, callback/unwind or race-safe lease acquisition is tested here. File-cache hits do not establish compiler-free persistent native reuse. No overhead, RSS budget, cache-invalidation completeness, CPU/OS matrix, Bun or HotSpot result is established by these authored scenarios.

</details>
