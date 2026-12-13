# Engine2D text blit cache

The four scenarios in [helpers_text_cache_spec.spl](../../../../../../test/01_unit/lib/gpu/engine2d/helpers_text_cache_spec.spl)
exercise REQ-SSPEC-UNIT for renderer maintainers. Run the spec from the
repository root with the standard library available. No GPU is required.

| Scenario | Expected behavior |
|---|---|
| Repeat a label | A hot hit avoids scanning. Returning after a different bucket uses the direct slot. |
| Overwrite a bucket | A collision forces one comparison for the first entry. The next lookup uses the repaired slot. |
| Fill 64 entries | Inserting 65 distinct keys inspects 0 through 64 entries, totaling 2080. Eviction removes the oldest entry. |
| Change color or size | Each distinct rendering has its own cache entry. |

## Verification

All four examples passed in the compiler-library interpreter on 2026-12-14.
If the collision case fails, check signed bucket normalization and the key
format before checking scan counts. The test selects two labels sharing
one of 128 slots and verifies the actual hit counters after insertion.
The hash value itself may differ by runtime.

## Executable scenarios

```simple
# Purpose and audience: executable specification evidence for the owning engineering team.
# @req REQ-SSPEC-UNIT
# research: doc/01_research/domain/sspec_documentization_maintenance.md ; plan: doc/03_plan/sspec_modernization_plan.md ; architecture: doc/04_architecture/sspec_documentization_maintenance.md ; design: doc/05_design/infra/sspec/modern_sspec_typed_evidence_design.md

# @cover src/lib/gc_async_mut/gpu/engine2d/helpers_text.spl 80%
# @tag: unit, gpu, engine2d, text, blit, cache

use std.spec.step
use std.nogc_sync_mut.hash_prim.{hash_text}

use std.spec.{describe, it, expect}
use std.gpu.engine2d.helpers_text.{TextBlitCache}


# Choose inputs without rendering a glyph buffer on each search step.
# The cache counters below independently verify the actual hit paths.
fn _test_bucket(label: text, fg: u32, size: i32) -> i64:
    hash_text("{fg}:{size}:{label}") & 127

fn _label_in_other_bucket(base: text, fg: u32, size: i32) -> text:
    val target = _test_bucket(base, fg, size)
    for n in 0..128:
        if _test_bucket("L{n}", fg, size) != target:
            return "L{n}"
    fail("text hash did not produce a distinct bucket")
    ""

fn _collision_pair(fg: u32, size: i32) -> (text, text):
    var seen = [-1; 128]
    for n in 0..129:
        val bucket = _test_bucket("S{n}", fg, size)
        if seen[bucket] >= 0:
            val prev = seen[bucket]
            return ("S{prev}", "S{n}")
        seen[bucket] = n
    fail("129 keys must collide in 128 buckets")
    ("", "")

describe "Engine2D text blit cache":
    # @manual scenario evidence

    it "keeps repeated Draw IR labels on the hot cache path without rescanning entries":
        # @req REQ-SSPEC-UNIT
        step("keeps repeated Draw IR labels on the hot cache path without rescanning entries")
        var cache = TextBlitCache.new()
        val first = cache.transparent_blit_buffer("Repeat", 0xff111111u32, 14)
        val scans_after_miss = cache.lookup_scan_count
        val second = cache.transparent_blit_buffer("Repeat", 0xff111111u32, 14)

        expect(first.is_empty()).to_equal(false)
        expect(second.width).to_equal(first.width)
        expect(second.height).to_equal(first.height)
        expect(cache.cache_misses).to_equal(1)
        expect(cache.cache_hits).to_equal(1)
        expect(cache.lookup_scan_count).to_equal(scans_after_miss)

        val other = _label_in_other_bucket("Repeat", 0xff111111u32, 14)
        val third = cache.transparent_blit_buffer(other, 0xff111111u32, 14)
        expect(third.is_empty()).to_equal(false)
        expect(cache.lookup_scan_count > scans_after_miss).to_equal(true)
        val scans_after_other = cache.lookup_scan_count
        val fourth = cache.transparent_blit_buffer("Repeat", 0xff111111u32, 14)
        expect(fourth.width).to_equal(first.width)
        expect(cache.bucket_hits).to_equal(1)
        expect(cache.cache_hits).to_equal(2)
        expect(cache.lookup_scan_count).to_equal(scans_after_other)

    it "repairs a bucket a colliding key overwrote when a scan finds the entry":
        # @req REQ-SSPEC-UNIT
        step("repairs a bucket a colliding key overwrote when a scan finds the entry")
        val fg = 0xff111111u32
        var cache = TextBlitCache.new()
        val pair = _collision_pair(fg, 14)
        val a = pair.0
        val b = pair.1
        val c = _label_in_other_bucket(a, fg, 14)
        cache.transparent_blit_buffer(a, fg, 14)
        cache.transparent_blit_buffer(b, fg, 14)
        cache.transparent_blit_buffer(c, fg, 14)
        val scans_before = cache.lookup_scan_count
        cache.transparent_blit_buffer(a, fg, 14)
        expect(cache.lookup_scan_count).to_equal(scans_before + 1)
        cache.transparent_blit_buffer(c, fg, 14)
        val scans_repaired = cache.lookup_scan_count
        val bucket_before = cache.bucket_hits
        cache.transparent_blit_buffer(a, fg, 14)
        expect(cache.bucket_hits).to_equal(bucket_before + 1)
        expect(cache.lookup_scan_count).to_equal(scans_repaired)
        expect(cache.cache_misses).to_equal(3)

    it "evicts the oldest entry once the 64-entry capacity is full":
        # @req REQ-SSPEC-UNIT
        step("evicts the oldest entry once the 64-entry capacity is full")
        val fg = 0xff111111u32
        var cache = TextBlitCache.new()
        var n = 0
        while n < 65:
            cache.transparent_blit_buffer("k{n}", fg, 14)
            n = n + 1
        expect(cache.cache_misses).to_equal(65)
        expect(cache.keys.len()).to_equal(64)
        expect(cache.lookup_scan_count).to_equal(2080)
        cache.transparent_blit_buffer("k63", fg, 14)
        expect(cache.cache_hits).to_equal(1)
        cache.transparent_blit_buffer("k0", fg, 14)
        expect(cache.cache_misses).to_equal(66)

    it "keeps entries for the same text apart by color and size":
        # @req REQ-SSPEC-UNIT
        step("keeps entries for the same text apart by color and size")
        var cache = TextBlitCache.new()
        cache.transparent_blit_buffer("Same", 0xff111111u32, 14)
        cache.transparent_blit_buffer("Same", 0xff222222u32, 14)
        cache.transparent_blit_buffer("Same", 0xff111111u32, 28)
        expect(cache.cache_misses).to_equal(3)
        expect(cache.cache_hits).to_equal(0)
        cache.transparent_blit_buffer("Same", 0xff111111u32, 14)
        expect(cache.cache_hits).to_equal(1)
```

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `aba8539fc9ec7c265fda50bf4b7aed251bc622d0ebb4e416a7f6bac0e2beb534`; maintenance tool `1`, rules `ssdoc-rules/1`.

Previous generated source SHA-256: `aba8539fc9ec7c265fda50bf4b7aed251bc622d0ebb4e416a7f6bac0e2beb534`.
<!-- sspec-maintain:provenance:end -->
