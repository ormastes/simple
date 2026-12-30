# check-rt-dual-implementation-ratchet gives a false FAIL from its shared census cache

**Status:** CLOSED (P3, 2026-12-26)

- Severity: P3, open (2026-12-24)
- File: `scripts/check/check-rt-dual-implementation-ratchet.shs:1342`

With the content-keyed census cache under /mnt/data/.rt-dual-census the gate reported FAIL, 1 new (rt_linux_group_collect_v1) for a range in which that symbol is unchanged in C and in Simple, with comm: file is not in sorted order on stderr. The same run with LC_ALL=C and the cache reported 101 new; with RT_DUAL_CENSUS_DIR=none LC_ALL=C it reports PASS, 0 new.

2026-12-24 rel100-smf-run: base f618b35bc8e, tip c22575c52e8. Likely cause by reading: the cached base census was written under one locale and is compared with comm under another, so the sort orders differ. Not confirmed. A fix would sort and compare under LC_ALL=C everywhere, or key the cache by locale.
