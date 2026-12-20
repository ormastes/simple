# A type alias to `any` passes the generic-instance `any` check

- **Date:** 2026-11-30
- **Status:** OPEN. This is latent: no producer fills `open_needs` or writes `needed-instance|` yet.
- **Owner stage:** S2-C typed-HIR producer (needs plan write-back). The other affected stage is S3-F2 (`generic_concrete_view_v1.spl`).
- **Found by:** Opus review of S3-F2.

## What happens

The owner rule says `any` may appear only in unsafe and script code. S3-F2 enforces it on type **keys**.

The frontend projector (`src/compiler/10.frontend/cache_artifact/generic_tldr_projector.spl:143`) turns type **text** into a key. It recognises only the spellings in `GENERIC_NEED_ANY_NAMES_V1` (`Any`, `any`, `__any`) and keys them as `c3:Any`.

An alias such as

```
type Dyn = any
struct Box<T>:
    value: Dyn
```

reaches the projector as the text `Dyn`, so it is keyed as `c3:Dyn`. Every later check sees a closed, `any`-free key, which means:

- the field check in `acquire_concrete_tldr_v1` misses it;
- the safe-origin refusal at encode and decode misses it;
- the resolved-needs admission rule misses it.

A safe origin can therefore name an instance whose field is `any`.

## Why it is not fixed in S3-F2

The projector works on declaration text and has no alias resolution. Resolving aliases needs typed HIR, which is exactly what the S2-C producer will have.

## Fix obligation

The S2-C producer must build keys from **resolved** types. That makes an alias to `any` key as `c3:Any`, and the existing key checks then refuse it from a safe origin.

The fix must add a spec: `type Dyn = any` used as a field and as an argument from safe code is refused. Until then, the text projector must not be treated as an admission boundary.

See `doc/05_design/compiler/cache/generic_instance_tldr_trace.md` §12, "Obligations S3-F2 leaves on S3-F3", item 3.
