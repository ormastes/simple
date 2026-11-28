# collection_site_alt_v1_spec

> A compiler collection site that the config selected does not use its builtin

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 13 | 13 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# collection_site_alt_v1_spec

A compiler collection site that the config selected does not use its builtin

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/data/collection_site_alt_v1_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
A compiler collection site that the config selected does not use its builtin
Dict. At construction it opens one alternative map here, pinned to the selected
algorithm (linear, hash or ordered), and keeps the returned i64 handle in a
plain field. A site that is not selected gets handle -1 and its use sites test
`handle < 0` inline and run the original Dict code, so an unselected site IS
its Dict and never calls this module again. The maps live in three pools, one
per key and value shape: i64 to bool, text to bool and text to text. Readers
are compiler authors who convert a Dict field to a site and need to know what
the handle API promises, and operators who want to know what a selected
algorithm changes. This spec states that a selected map answers has, get, set,
remove and len exactly like a builtin Dict on every algorithm, that the
algorithm is fixed when the map is opened, that clear and copy behave as the
sites rely on, and that maps never share entries.
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/compiler/data/collection_site_alt_v1_spec.spl
The selection is process state kept in collection_site_select_v1 (see its
spec); every example installs the selection it needs and clears it at the end.
## Compatibility and limitations
Interpreter lane. Only point operations exist, so a site that iterates its Dict
depends on insertion order, which the algorithms do not all keep, and must not
be converted. A pool only grows: handles are indexes, so the absolute value of
a handle depends on how many maps the process opened before, and the examples
compare handles only relative to each other. Handle arguments are not checked:
a handle that no open returned is a bug in the caller, not an input.
## Verification guidance and troubleshooting
If a converted site answers differently from its Dict, run the parity example
of its pool and read the first differing step of the transcript: the step names
say which operation diverged and for which algorithm. If an open returns -1 the
site was not selected when the map was built; ask `collection_site_token_v1`.

## Scenarios

### an unselected site is not given a map

#### returns -1 from every pool and creates nothing

- A selected site gets the next handle of each pool
   - Expected: first_ib >= 0 is true
   - Expected: first_tb >= 0 is true
   - Expected: first_tt >= 0 is true
- A site the registry does not hold is -1 in every pool
   - Expected: site_alt_i64_bool_open_v1(OTHER_SITE) equals `-1)  # oracle: -1 is the unselected handle the sites test with handle < 0`
   - Expected: site_alt_text_bool_open_v1(OTHER_SITE) equals `-1)  # oracle: -1 is the unselected handle the sites test with handle < 0`
   - Expected: site_alt_text_text_open_v1(OTHER_SITE) equals `-1)  # oracle: -1 is the unselected handle the sites test with handle < 0`
- The refused opens added nothing: the next handle follows the previous one directly
   - Expected: site_alt_i64_bool_open_v1(SITE) equals `first_ib + 1)  # oracle: pools only grow by one per selected open`
   - Expected: site_alt_text_bool_open_v1(SITE) equals `first_tb + 1)  # oracle: pools only grow by one per selected open`
   - Expected: site_alt_text_text_open_v1(SITE) equals `first_tt + 1)  # oracle: pools only grow by one per selected open`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLALT-01
select_only("hash")
step("A selected site gets the next handle of each pool")
val first_ib = site_alt_i64_bool_open_v1(SITE)
val first_tb = site_alt_text_bool_open_v1(SITE)
val first_tt = site_alt_text_text_open_v1(SITE)
expect(first_ib >= 0).to_equal(true)  # oracle: a handle is an index into its pool
expect(first_tb >= 0).to_equal(true)  # oracle: a handle is an index into its pool
expect(first_tt >= 0).to_equal(true)  # oracle: a handle is an index into its pool
step("A site the registry does not hold is -1 in every pool")
expect(site_alt_i64_bool_open_v1(OTHER_SITE)).to_equal(-1)  # oracle: -1 is the unselected handle the sites test with handle < 0
expect(site_alt_text_bool_open_v1(OTHER_SITE)).to_equal(-1)  # oracle: -1 is the unselected handle the sites test with handle < 0
expect(site_alt_text_text_open_v1(OTHER_SITE)).to_equal(-1)  # oracle: -1 is the unselected handle the sites test with handle < 0
step("The refused opens added nothing: the next handle follows the previous one directly")
expect(site_alt_i64_bool_open_v1(SITE)).to_equal(first_ib + 1)  # oracle: pools only grow by one per selected open
expect(site_alt_text_bool_open_v1(SITE)).to_equal(first_tb + 1)  # oracle: pools only grow by one per selected open
expect(site_alt_text_text_open_v1(SITE)).to_equal(first_tt + 1)  # oracle: pools only grow by one per selected open
collection_site_select_clear_v1()
```

</details>

#### returns -1 for every site once the registry is cleared

- With the registry cleared every pool refuses
   - Expected: site_alt_i64_bool_open_v1(SITE) equals `-1)  # oracle: nothing is selected`
   - Expected: site_alt_text_bool_open_v1(SITE) equals `-1)  # oracle: nothing is selected`
   - Expected: site_alt_text_text_open_v1(SITE) equals `-1)  # oracle: nothing is selected`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLALT-01
step("With the registry cleared every pool refuses")
collection_site_select_clear_v1()
expect(site_alt_i64_bool_open_v1(SITE)).to_equal(-1)  # oracle: nothing is selected
expect(site_alt_text_bool_open_v1(SITE)).to_equal(-1)  # oracle: nothing is selected
expect(site_alt_text_text_open_v1(SITE)).to_equal(-1)  # oracle: nothing is selected
```

</details>

### a selected map answers like a builtin Dict

#### matches the Dict for i64 keys and bool values on linear, hash and ordered

- Read the Dict transcript once as the reference
   - Expected: reference contains `empty len=0 has1=false`
   - Expected: reference contains `three len=3 has1=true has2=true hasneg=true has9=false`
   - Expected: reference contains `overwrite len=3 has1=true`
   - Expected: reference contains `bulk len=303`
- Same steps on {token}
   - Expected: i64_bool_alt(h) equals `reference`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLALT-02
val reference = i64_bool_dict()
step("Read the Dict transcript once as the reference")
expect(reference.contains("empty len=0 has1=false")).to_equal(true)  # oracle: a new Dict is empty
expect(reference.contains("three len=3 has1=true has2=true hasneg=true has9=false")).to_equal(true)  # oracle: a key holding false is still present
expect(reference.contains("overwrite len=3 has1=true")).to_equal(true)  # oracle: rewriting key 1 adds no entry
expect(reference.contains("bulk len=303")).to_equal(true)  # oracle: 3 small keys plus 300 distinct keys i*7-100; none of them equals 1, 2 or -5 (7 does not divide 101, 102 or 95)
for token in ALGORITHMS:
    step("Same steps on {token}")
    select_only(token)
    val h = site_alt_i64_bool_open_v1(SITE)
    expect(i64_bool_alt(h)).to_equal(reference)
collection_site_select_clear_v1()
```

</details>

#### matches the Dict for text keys and bool values on linear, hash and ordered

- Read the Dict transcript once as the reference
   - Expected: reference contains `empty len=0 has=false get=none`
   - Expected: reference contains `a=false b=true c=true has_a=true has_z=false`
   - Expected: reference contains `bulk len=123 present=120 k7=false k8=true k130=none`
- Same steps on {token}
   - Expected: text_bool_alt(h) equals `reference`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLALT-02
val reference = text_bool_dict()
step("Read the Dict transcript once as the reference")
expect(reference.contains("empty len=0 has=false get=none")).to_equal(true)  # oracle: a new Dict is empty
expect(reference.contains("a=false b=true c=true has_a=true has_z=false")).to_equal(true)  # oracle: values as set; false is a stored value, none is absence
expect(reference.contains("bulk len=123 present=120 k7=false k8=true k130=none")).to_equal(true)  # oracle: a, b, c plus 120 k-keys; odd i stores false, even i stores true
for token in ALGORITHMS:
    step("Same steps on {token}")
    select_only(token)
    val h = site_alt_text_bool_open_v1(SITE)
    expect(text_bool_alt(h)).to_equal(reference)
collection_site_select_clear_v1()
```

</details>

#### matches the Dict for text keys and text values on linear, hash and ordered, remove included

- Read the Dict transcript once as the reference
   - Expected: reference contains `removed len=2 has_a=false get_a=none`
   - Expected: reference contains `absent-remove len=2`
   - Expected: reference contains `reinsert len=4 a=7 empty= has_empty=true`
   - Expected: reference contains `bulk len=64 present=60 k4=v4 k5=none`
- Same steps on {token}
   - Expected: text_text_alt(h) equals `reference`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLALT-02
val reference = text_text_dict()
step("Read the Dict transcript once as the reference")
expect(reference.contains("removed len=2 has_a=false get_a=none")).to_equal(true)  # oracle: b and c remain after a is removed
expect(reference.contains("absent-remove len=2")).to_equal(true)  # oracle: removing a missing key changes nothing
expect(reference.contains("reinsert len=4 a=7 empty= has_empty=true")).to_equal(true)  # oracle: b, c, a and empty; an empty text value is present
expect(reference.contains("bulk len=64 present=60 k4=v4 k5=none")).to_equal(true)  # oracle: b, c, a, empty plus the 60 even k-keys left after the 60 odd ones were removed
for token in ALGORITHMS:
    step("Same steps on {token}")
    select_only(token)
    val h = site_alt_text_text_open_v1(SITE)
    expect(text_text_alt(h)).to_equal(reference)
collection_site_select_clear_v1()
```

</details>

### the algorithm is fixed when the map is opened

#### reports the selected algorithm from every pool

- {token}: each pool reports what the registry said at open time
   - Expected: site_alt_i64_bool_algorithm_v1(site_alt_i64_bool_open_v1(SITE)) equals `token`
   - Expected: site_alt_text_bool_algorithm_v1(site_alt_text_bool_open_v1(SITE)) equals `token`
   - Expected: site_alt_text_text_algorithm_v1(site_alt_text_text_open_v1(SITE)) equals `token`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLALT-03
for token in ALGORITHMS:
    select_only(token)
    step("{token}: each pool reports what the registry said at open time")
    expect(site_alt_i64_bool_algorithm_v1(site_alt_i64_bool_open_v1(SITE))).to_equal(token)
    expect(site_alt_text_bool_algorithm_v1(site_alt_text_bool_open_v1(SITE))).to_equal(token)
    expect(site_alt_text_text_algorithm_v1(site_alt_text_text_open_v1(SITE))).to_equal(token)
collection_site_select_clear_v1()
```

</details>

#### does not move an open map when the selection changes or is cleared

- A later install of another algorithm leaves the open maps on hash
   - Expected: site_alt_i64_bool_algorithm_v1(ib) equals `hash`
   - Expected: site_alt_text_bool_algorithm_v1(tb) equals `hash`
   - Expected: site_alt_text_text_algorithm_v1(tt) equals `hash`
- A clear of the registry does not touch them either, and their entries stay
   - Expected: site_alt_i64_bool_algorithm_v1(ib) equals `hash`
   - Expected: site_alt_i64_bool_has_v1(ib, 1) is true
   - Expected: bool_text(site_alt_text_bool_get_v1(tb, "k")) equals `"true")  # oracle: value set before the selection changed`
   - Expected: text_text_of(site_alt_text_text_get_v1(tt, "k")) equals `"kept")  # oracle: value set before the selection changed`
- A map opened after the clear is refused, a map opened after a new install gets the new algorithm
   - Expected: site_alt_text_text_open_v1(SITE) equals `-1)  # oracle: nothing selected`
   - Expected: site_alt_text_text_algorithm_v1(site_alt_text_text_open_v1(SITE)) equals `ordered`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLALT-03
select_only("hash")
val ib = site_alt_i64_bool_open_v1(SITE)
val tb = site_alt_text_bool_open_v1(SITE)
val tt = site_alt_text_text_open_v1(SITE)
site_alt_i64_bool_set_v1(ib, 1, true)
site_alt_text_bool_set_v1(tb, "k", true)
site_alt_text_text_set_v1(tt, "k", "kept")
step("A later install of another algorithm leaves the open maps on hash")
select_only("linear")
expect(site_alt_i64_bool_algorithm_v1(ib)).to_equal("hash")
expect(site_alt_text_bool_algorithm_v1(tb)).to_equal("hash")
expect(site_alt_text_text_algorithm_v1(tt)).to_equal("hash")
step("A clear of the registry does not touch them either, and their entries stay")
collection_site_select_clear_v1()
expect(site_alt_i64_bool_algorithm_v1(ib)).to_equal("hash")
expect(site_alt_i64_bool_has_v1(ib, 1)).to_equal(true)  # oracle: key 1 was set before the selection changed
expect(bool_text(site_alt_text_bool_get_v1(tb, "k"))).to_equal("true")  # oracle: value set before the selection changed
expect(text_text_of(site_alt_text_text_get_v1(tt, "k"))).to_equal("kept")  # oracle: value set before the selection changed
step("A map opened after the clear is refused, a map opened after a new install gets the new algorithm")
expect(site_alt_text_text_open_v1(SITE)).to_equal(-1)  # oracle: nothing selected
select_only("ordered")
expect(site_alt_text_text_algorithm_v1(site_alt_text_text_open_v1(SITE))).to_equal("ordered")
collection_site_select_clear_v1()
```

</details>

### clearing a map

#### empties it and keeps the handle and the algorithm

- {token}: clear drops the entries
   - Expected: site_alt_i64_bool_len_v1(h) equals `0)  # oracle: clear leaves no entry`
   - Expected: site_alt_i64_bool_has_v1(h, 1) is false
   - Expected: site_alt_i64_bool_has_v1(h, 2) is false
- {token}: the same handle still names a map of the same algorithm, and it takes new entries
   - Expected: site_alt_i64_bool_algorithm_v1(h) equals `token`
   - Expected: site_alt_i64_bool_len_v1(h) equals `1)  # oracle: only the entry set after the clear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLALT-04
for token in ALGORITHMS:
    select_only(token)
    val h = site_alt_i64_bool_open_v1(SITE)
    site_alt_i64_bool_set_v1(h, 1, true)
    site_alt_i64_bool_set_v1(h, 2, false)
    expect(site_alt_i64_bool_len_v1(h)).to_equal(2)  # oracle: two keys were set
    step("{token}: clear drops the entries")
    site_alt_i64_bool_clear_v1(h)
    expect(site_alt_i64_bool_len_v1(h)).to_equal(0)  # oracle: clear leaves no entry
    expect(site_alt_i64_bool_has_v1(h, 1)).to_equal(false)
    expect(site_alt_i64_bool_has_v1(h, 2)).to_equal(false)
    step("{token}: the same handle still names a map of the same algorithm, and it takes new entries")
    expect(site_alt_i64_bool_algorithm_v1(h)).to_equal(token)
    site_alt_i64_bool_set_v1(h, 3, true)
    expect(site_alt_i64_bool_len_v1(h)).to_equal(1)  # oracle: only the entry set after the clear
collection_site_select_clear_v1()
```

</details>

#### keeps the algorithm it was opened with even if the selection moved meanwhile

- Move the selection, then clear the open map
   - Expected: site_alt_i64_bool_algorithm_v1(h) equals `ordered`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLALT-04
select_only("ordered")
val h = site_alt_i64_bool_open_v1(SITE)
site_alt_i64_bool_set_v1(h, 1, true)
step("Move the selection, then clear the open map")
select_only("linear")
site_alt_i64_bool_clear_v1(h)
expect(site_alt_i64_bool_algorithm_v1(h)).to_equal("ordered")
collection_site_select_clear_v1()
```

</details>

### copying a map

#### copies the entries and the algorithm of the source for every algorithm

- {token}: a new handle with the same entries and algorithm
   - Expected: copy != source is true
   - Expected: site_alt_i64_bool_algorithm_v1(copy) equals `token`
   - Expected: site_alt_i64_bool_len_v1(copy) equals `2)  # oracle: both source entries were copied`
   - Expected: site_alt_i64_bool_has_v1(copy, 1) is true
   - Expected: site_alt_i64_bool_has_v1(copy, 2) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLALT-05
for token in ALGORITHMS:
    select_only(token)
    val source = site_alt_i64_bool_open_v1(SITE)
    site_alt_i64_bool_set_v1(source, 1, true)
    site_alt_i64_bool_set_v1(source, 2, false)
    val copy = site_alt_i64_bool_copy_v1(source)
    step("{token}: a new handle with the same entries and algorithm")
    expect(copy != source).to_equal(true)  # oracle: the copy is a map of its own
    expect(site_alt_i64_bool_algorithm_v1(copy)).to_equal(token)
    expect(site_alt_i64_bool_len_v1(copy)).to_equal(2)  # oracle: both source entries were copied
    expect(site_alt_i64_bool_has_v1(copy, 1)).to_equal(true)
    expect(site_alt_i64_bool_has_v1(copy, 2)).to_equal(true)  # oracle: a false value is a copied entry too
collection_site_select_clear_v1()
```

</details>

#### is independent of its source in both directions

- Adding to the copy leaves the source alone
   - Expected: site_alt_i64_bool_has_v1(source, 2) is false
   - Expected: site_alt_i64_bool_len_v1(source) equals `1)  # oracle: the source still holds only key 1`
- Adding to the source and clearing it leave the copy alone
   - Expected: site_alt_i64_bool_len_v1(copy) equals `2)  # oracle: keys 1 and 2 of the copy`
   - Expected: site_alt_i64_bool_has_v1(copy, 1) is true
   - Expected: site_alt_i64_bool_has_v1(copy, 3) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLALT-05
select_only("hash")
val source = site_alt_i64_bool_open_v1(SITE)
site_alt_i64_bool_set_v1(source, 1, true)
val copy = site_alt_i64_bool_copy_v1(source)
step("Adding to the copy leaves the source alone")
site_alt_i64_bool_set_v1(copy, 2, true)
expect(site_alt_i64_bool_has_v1(source, 2)).to_equal(false)
expect(site_alt_i64_bool_len_v1(source)).to_equal(1)  # oracle: the source still holds only key 1
step("Adding to the source and clearing it leave the copy alone")
site_alt_i64_bool_set_v1(source, 3, true)
site_alt_i64_bool_clear_v1(source)
expect(site_alt_i64_bool_len_v1(copy)).to_equal(2)  # oracle: keys 1 and 2 of the copy
expect(site_alt_i64_bool_has_v1(copy, 1)).to_equal(true)
expect(site_alt_i64_bool_has_v1(copy, 3)).to_equal(false)
collection_site_select_clear_v1()
```

</details>

#### copies an empty map and keeps the source algorithm after the selection changed

- Move the selection, then copy the open source
   - Expected: site_alt_i64_bool_len_v1(copy) equals `0)  # oracle: the source had no entry`
   - Expected: site_alt_i64_bool_algorithm_v1(copy) equals `ordered`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLALT-05
select_only("ordered")
val source = site_alt_i64_bool_open_v1(SITE)
step("Move the selection, then copy the open source")
select_only("linear")
val copy = site_alt_i64_bool_copy_v1(source)
expect(site_alt_i64_bool_len_v1(copy)).to_equal(0)  # oracle: the source had no entry
expect(site_alt_i64_bool_algorithm_v1(copy)).to_equal("ordered")
collection_site_select_clear_v1()
```

</details>

### two opens of one site

#### give independent maps in every pool

- Distinct handles in each pool
   - Expected: ib1 != ib2 is true
   - Expected: tb1 != tb2 is true
   - Expected: tt1 != tt2 is true
- An entry in the first map is not in the second
   - Expected: site_alt_i64_bool_has_v1(ib2, 1) is false
   - Expected: site_alt_text_bool_has_v1(tb2, "k") is false
   - Expected: site_alt_text_text_has_v1(tt2, "k") is false
   - Expected: site_alt_i64_bool_len_v1(ib2) equals `0)  # oracle: nothing was written to the second map`
   - Expected: site_alt_text_bool_len_v1(tb2) equals `0)  # oracle: nothing was written to the second map`
   - Expected: site_alt_text_text_len_v1(tt2) equals `0)  # oracle: nothing was written to the second map`


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLALT-06
select_only("linear")
val ib1 = site_alt_i64_bool_open_v1(SITE)
val ib2 = site_alt_i64_bool_open_v1(SITE)
val tb1 = site_alt_text_bool_open_v1(SITE)
val tb2 = site_alt_text_bool_open_v1(SITE)
val tt1 = site_alt_text_text_open_v1(SITE)
val tt2 = site_alt_text_text_open_v1(SITE)
step("Distinct handles in each pool")
expect(ib1 != ib2).to_equal(true)  # oracle: every selected open creates its own map
expect(tb1 != tb2).to_equal(true)  # oracle: every selected open creates its own map
expect(tt1 != tt2).to_equal(true)  # oracle: every selected open creates its own map
step("An entry in the first map is not in the second")
site_alt_i64_bool_set_v1(ib1, 1, true)
site_alt_text_bool_set_v1(tb1, "k", true)
site_alt_text_text_set_v1(tt1, "k", "v")
expect(site_alt_i64_bool_has_v1(ib2, 1)).to_equal(false)
expect(site_alt_text_bool_has_v1(tb2, "k")).to_equal(false)
expect(site_alt_text_text_has_v1(tt2, "k")).to_equal(false)
expect(site_alt_i64_bool_len_v1(ib2)).to_equal(0)  # oracle: nothing was written to the second map
expect(site_alt_text_bool_len_v1(tb2)).to_equal(0)  # oracle: nothing was written to the second map
expect(site_alt_text_text_len_v1(tt2)).to_equal(0)  # oracle: nothing was written to the second map
collection_site_select_clear_v1()
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 13 |
| Active scenarios | 13 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-COLLALT-01`
- `REQ-COLLALT-02`
- `REQ-COLLALT-03`
- `REQ-COLLALT-04`
- `REQ-COLLALT-05`
- `REQ-COLLALT-06`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `14165889c651a58a1752337359b21dbce9d9a4aed82b9abaed26a562de724f2e`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `14165889c651a58a1752337359b21dbce9d9a4aed82b9abaed26a562de724f2e`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `14165889c651a58a1752337359b21dbce9d9a4aed82b9abaed26a562de724f2e`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **92/100**; effective score: **92/100**; blockers: **0**.

SSpec documentization score: 92/100
source: 01_unit/compiler/data/collection_site_alt_v1_spec.spl
mirror: doc/06_spec/01_unit/compiler/data/collection_site_alt_v1_spec.md (current)
findings: 5 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/data/collection_site_alt_v1_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/compiler/data/collection_site_alt_v1_spec.spl:230:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'returns -1 from every pool and creates nothing' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/data/collection_site_alt_v1_spec.spl:250:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'returns -1 for every site once the registry is cleared' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/data/collection_site_alt_v1_spec.spl:259:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'matches the Dict for i64 keys and bool values on linear, hash and ordered' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/data/collection_site_alt_v1_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
