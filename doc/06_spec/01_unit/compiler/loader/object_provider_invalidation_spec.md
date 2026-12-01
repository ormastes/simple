# Object provider exact module invalidation

Source specification:
`test/01_unit/compiler/loader/object_provider_invalidation_spec.spl`.
Requirement: REQ-10, precise invalidation and native artifact reuse.

Status: authored review companion; generator and executable evidence are
pending. This document is not a generated-manual or test PASS receipt.

## Preserve unrelated cached modules

Populate both provider caches with a removed module and a retained module.
Invalidate the removed module through `ObjectProvider.invalidate_module`.
The removed key must be absent from both caches, with one entry remaining
in each. Normal `get_module_bytes` and `get_object` hit paths must return
the retained module's exact bytes.

## Missing and repeated invalidation

Populate both caches with one module. Invalidating a missing key must leave
both counts unchanged. Invalidating the populated module twice must leave
both dictionaries empty and both counts zero.

## Independent cache membership

Populate the SMF cache with one module and the object cache with another.
Invalidating the SMF-only module must preserve the object-only module and
its byte content. Invalidating the latter must empty both caches without
decrementing an already empty cache.

## Evidence boundary

No execution accompanies this companion. Run the same production-provider
specification against identified interpreter and native producers before
claiming parity. Provider construction creates a real compiler context;
these scenarios do not establish compiler-free first-load startup or a
persistent cache admission contract.
