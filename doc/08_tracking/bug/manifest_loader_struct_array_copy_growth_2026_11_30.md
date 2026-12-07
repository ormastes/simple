# Manifest loader repeatedly copies struct array fields

- **Status:** FIXED (P2) — verified local accumulators in `test_manifest.spl`; `manifest_loader_disk_spec.spl` (4/4 PASS) and `test_manifest_spec.spl` (29/29 PASS, seed interpreter)

`manifest_load` appended each parsed root, spec entry and source-documentation entry directly through a `TestManifest` array field. The scanner already documents this interpreter value-semantics hazard and uses local accumulators assigned once. The loader now follows that same pattern. Parsing, schema, ordering, duplicate handling, defaults, optional duration fields and complete-root coverage remain unchanged.

This is a narrow warm-loader allocation repair. The frozen f58 campaign started without its eventual index, so this hazard is not established as the cause of that cold campaign's memory growth. A five-minute freshness TTL also means loading an old index does not itself admit a warm discovery run. No timestamp renewal, TTL relaxation or frozen cache mutation is part of this fix.

The repair lives only in isolated branch `work/manifest-loader-20261130`, based on `45b62aa24e8690c1c011bb2adddeb8f36075ba8d`. A previously authorized fixes-worktree edit was reversed immediately when the parent changed concurrency ownership; its four passing disk scenarios remain prior-scope diagnostic evidence, not isolated-lane qualification. No framework change remains in the shared fixes worktree.

Qualification uses real disk loader/writer scenarios and bounded 500/1000/2000-entry loads, followed by one read-only copied 23227-entry index load. Every executable diagnostic physically resides under the isolated checkout's `.simple/test`. An external process-tree observer enforces the unchanged 12GiB memory and 300-second limits for each diagnostic and records actual outcomes. Native provider and MC/DC qualification are not implied.

Isolated results: four disk scenarios passed (5028ms test duration); standalone 500/1000/2000-entry loads passed with measured loader times 62884/141071/246944 microseconds. The copied 23227-spec/29-documentation index loaded and passed metadata assertions in 2227713 microseconds, with peak aggregate RSS 230494208 bytes. Every diagnostic finished below both guards. Original/copy SHA-256 remained equal and the original timestamp was preserved. These four standalone programs are not additional SSpec cases, and no before/after performance ratio is claimed.

Pinned inputs, per-program process-tree memory receipts, source-affinity evidence, logs and limitations are retained in `C:/dev/simple/build/verify/windows-whole-tests-20261130/manifest-loader-isolated/qualification.sdn` and its sibling logs. The final source SHA-256 is `be21ca8a1759c01e5c8d9b680e485a18c24ba97f234611a2d37583e82b1ff3b4`.
