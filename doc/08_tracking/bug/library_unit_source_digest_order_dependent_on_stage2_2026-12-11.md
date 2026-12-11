# library_unit_source_digest_v1 is order-dependent on the stage2-admitted binary

- **Severity:** P2 (a cache identity that depends on directory-listing order
  gives spurious misses and non-reproducible unit keys)
- **Found:** 2026-12-11, lane sub4-remaining (`fd1e1692036`), while verifying
  `library_unit_iface_digest_ignores_kept_bodies_2026-12-10`
- **Code:** `src/compiler/80.driver/driver_build/library_unit_iface_v1.spl:137`
  (`library_unit_source_digest_v1`)
- **Status:** open

## Reproduction

Binary: the stage2-admitted self-hosted
`/home/yoon/dev/simple-stage2-unblock/build/s2tip/stage3/aarch64-unknown-linux-gnu/stage2-admitted/simple`
(sha256 prefix `b7e200439cbbe154`), capped with
`systemd-run --user --scope -p MemoryMax=8G`:

```
<bin> run test/01_unit/compiler/80.driver/library_unit_iface_v1_spec.spl
```

```
library_unit_source_digest_v1
    it is deterministic and independent of entry order ... FAILED
      Error: Expected a35c7cbb766feef58f8af45d35af876f528310adae3de74d38fe7e7b706981f3, got 24cc5049db7c3ba57e475a6772ae20e2acbc22753751b49c698c8a2818d4740a
```

The two inputs differ only in entry order:
`[("a.spl","fn a()"),("sub/b.spl","fn b()")]` and
`[("sub/b.spl","fn b()"),("a.spl","fn a()")]`. The same example passes on the
Rust seed (27/27, recorded in the iface-digest bug), so the defect is in the
self-hosted lane, not in the function's specification.

## Suspects (not yet isolated)

The function collects paths, sorts them with `canonical_identity_sort_texts`,
and frames each path with `sha256(content_by_path[path])`. Any of these
running wrongly in the self-hosted backend interpreter would make the result
order-dependent:

1. `canonical_identity_sort_texts` returning its input unsorted;
2. the tuple destructuring `for (path, content) in entries`;
3. the `{text: text}` dict lookup.

Note also that `text.rfind` was unbound in this interpreter until the
sub4-remaining fix (`interpreter_text_rfind_spec.spl`), so other text helpers
on the sort path may also be missing.

## Prevention

The existing example in `library_unit_iface_v1_spec.spl` is the regression
pin. It must pass on a self-hosted binary, not only on the seed.
