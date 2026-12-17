# Compiler-CLI native-build: interface-only HIR loads and summary fallbacks per unit

- **Date:** 2026-12-17
- **Status:** fix-implemented-verification-pending. The source fixes are on
  `work/native-build-interface-load-20261217`. Every change is in compiler
  code that is compiled into Stage 2, so the real row needs a Stage 2 rebuild
  to see them.
- **Severity:** P1. The `compiler_cli_build` row times out at 14,400 s.
- **Follows:** `compiler_cli_native_build_unit_reparse_2026-12-17.md` (#17998).
- **Evidence:** boot-s6 `stage2-compiler-tests/.../verification/logs/compiler_cli_build.log`
  (binary `d562b7826cb3`), the HIR cache `.../full-cli/hir` (1,957 entries,
  mean 942 KB) and the queue `.../full-cli/hir/queue-1305462-0` (7,645-row
  inventory, 1.8 MB).

## Where the interface loads come from

Late unit h12 loads about 1,860 modules per worker:

- 1,382 through `hir_unit_import_interface_load_v1`, the TLDR import rows
  (`[unit-tldr] import interface-hir loads=1382`);
- 413 through the streaming loop, interface-only;
- 64 as full target rows.

## Attribution

Probe `test/01_unit/compiler/driver/hir_interface_load_probe.spl` replays
`hir_cache_load(..., interface_only)` step by step over the real entries.
Seed `d818d4325575`, `--backend llvm`, MemoryMax=8G. Per load, before the fix:

| step | ms |
|---|---|
| read | 5-7 |
| envelope (`hir_cache_entry_parse`) | 49-60, of which sha256 is 5 |
| decode | 45-61 (split 13, intern 15, generated decode the rest) |
| interface projection | 0.4 |
| promote | 17-21 |
| scope end (frees the decode) | 28-39 |

Before any of that, an import row ran `hir_shard_provider_settle_wait_v1`.
The driver passes the remaining unit budget
(`unit_import_iface_deadline_ms`, loop start + 60 s), so only rows reached in
the first 60 s of a unit's HIR loop wait. At 0.15-0.28 s per load that is
about 200-400 rows of h12's 1,382, not all of them. Each of those read and
split the whole 1.8 MB inventory before it checked for the sidecar: about
6 ms and 11.4 MB of scratch per row on the probe, which is never freed. That
is up to about 2-4.5 GB per late unit if the call site is unscoped. The
boot-s6 log has no per-worker HIR RSS line to confirm it.

**Bodies are not the bulk.** The interface projection of an entry re-encodes
to 825 KB of its 942 KB, and decoding it takes 31 ms against 45 ms for the
full entry. A body-free sidecar entry, or a decode that skips bodies, would
save at most about 15% and add about 1.6 GB to the cache dir, so neither was
built.

## Fixes

1. **Settle wait answers from a published sidecar first**
   (`driver_hir_cache.spl`). The inventory is read only when the sidecar is
   absent, and the returned verdict is unchanged. The counter
   `hir_shard_settle_inventory_reads_v1` pins this. Spec:
   `unit_import_interface_hir_spec.spl` went red at 1/2/3 inventory reads and
   is now green at 0/1/2.
2. **Envelope parse splits once** (`hir_cache_envelope_reader_v1.spl`). It
   used to split the frame twice and join it three times. It now does one
   split and one identity join, and takes the covered bytes and the body as
   suffix cuts of the raw frame. A cut is used only when the prefix reads back
   exactly and the byte lengths add up; otherwise it falls back to the join.
   The checksum is still checked before framing is classified. Counters
   `hir_cache_envelope_splits_v1` / `_joins_v1`: red at 2/3, green at 1/1.
   A non-ASCII header and warnings case and a bit-flip case were added.
   Differential over all 1,957 entries: every field is identical.
3. **Summary rejections are logged.** The `[tldr-fallback]` line now carries
   `fact=<reason>`. For a clean summary that the stub builder still refuses,
   the reason is `summary-rejected:<rule>`, where the rule is one of
   `fallback-row`, `malformed-decl`, `untyped-fn`, `cfg-conditional`,
   `stub-parse-error` or `surface-build-error`
   (`module_surface_tldr_reject_reason_v1`, computed only on the refusal path).
4. **The non-streaming fn-value gate reads one project type index**
   (`run_fn_value_typecheck_gate_pass`). Before, it re-registered the whole
   project for every module. `SIMPLE_HIR_PROJECT_TYPE_INDEX=0` restores the
   old path. Counter `fn_value_gate_layered_receipts_v1`: red at 0, green at 3.

## Numbers

All runs replay real boot-s6 rows on the same seed and lane. Before and after
are on the same binary build lane, and the order was alternated.

| probe | before | after | peak RSS before / after |
|---|---|---|---|
| settle + sidecar read, 200 import rows | 6,164 / 5,865 us/row | 19 / 19 us/row | 2.30 GB / 21 MB |
| same, 1,400 rows | killed by the 8 GB cap (exit 137) | 23 us/row | >8 GB / 65 MB |
| full interface load, 400 entries | 161.4 / 152.3 ms/load | 117.2 / 125.1 ms/load | 2.03 GB / 2.00 GB |
| envelope only, 1,957 entries | 27.1 ms | 11.4 ms | n/a |
| fn-value gate shape: 300 modules, all targets (`pti_probe_v2` `ffcb02f8d3c637f3`) | 159.3 s | 24.1 s | 3.18 / 3.03 GB (end delta 258 / 148 MB) |

The gate pass runs in `lower_and_check_retained_owner_impl`. The
compiler-CLI units use the streaming impl, which the #17998 index already
covers, so term 4 does not move this row.

**Projected effect on h12, seed lane.**

- The envelope saves about 16-25 ms on each of about 1,860 loads, which is
  30-45 s of the roughly 520 s per worker.
- The settle fix saves about 1-3 s per unit, plus the scratch noted above.

The row still times out.

Probe sha256 (first 16 hex digits): `probe_i` `c244be14358ff31d` / `probe_i2` `0bf603c2f91a688c`;
`probe_base` `587f0665d0756d63` / `probe_e` `2a43482ca2a8f4b2`.

Disk is unchanged: no new cache artifact. Invalidation is unchanged too: the
cache key and the envelope checksum are untouched.

## The 486 `no-summary-surface` fallbacks

138 of them carry producer fallback rows. The other 348 have clean summaries
that the stub builder refused. An offline census of their boot-s6 `.tldrs`
files gives:

- 323 `untyped-fn`: a non-extern `fn` with no `->`;
- 13 with no summary file at the module path;
- 12 other.

**`untyped-fn` is not closed.** HIR infers an untyped fn's return type from
its body (`infer_untyped_return_type`, consumed at
`declaration_lowering.spl:432`), and a `pass` stub would make it Unit. The
summary-only route gives MIR its call origins from the surface. The safe
route is to treat an untyped fn like `needs_decl_hir`: use the summary
surface plus a required interface-HIR sidecar. Before that can land, two
things need proving:

- surface-from-stub equals surface-from-source for all 323 modules;
- native-build output is equivalent.

The net time is also unclear, because it trades a source parse for an
interface load.

## What remains

- **Stage 2 rebuild.** The real per-row cost on Stage 2 (0.28 s against
  0.15 s on the seed probe) has not been re-measured.
- **The row likely still times out.** About 1,860 loads at roughly 0.1 s each
  is still several minutes per late unit. Decode, promote and scope end scale
  with the interface size, which is about 88% of the entry. The levers that
  scale are fewer loads and a smaller interface, for example the
  imported-replica rows that the MIR-shard arm already prunes. Neither is
  proven safe for the per-file unit arm.
- **Decode re-splits the body.** The envelope already split it once. Handing
  the line array to the decoder would save about 13 ms per load.
- **The non-ASCII fallback lane is unmeasured.** The suffix cut falls back to
  the join on a lane whose `substring` units are characters.
- **The settle-wait slow path still leaks** about 11 MB per call. Only rows
  without a sidecar take it: 1 to 18 per unit in h12.
