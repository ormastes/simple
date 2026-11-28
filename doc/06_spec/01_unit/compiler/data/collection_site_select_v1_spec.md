# collection_site_select_v1_spec

> A compiler collection site is one Dict-typed field of the compiler, named by a

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 12 | 12 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# collection_site_select_v1_spec

A compiler collection site is one Dict-typed field of the compiler, named by a

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/data/collection_site_select_v1_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
A compiler collection site is one Dict-typed field of the compiler, named by a
site id. `SiteMapV1<K, V>` stands where that Dict stood. With no selection for
the site (the default) it holds the builtin Dict and every operation goes to
it. When a config selected `linear`, `hash` or `ordered` for the site, it holds
an adaptive map pinned to that algorithm instead. Readers are compiler authors
who convert a Dict field to a site map, and operators who select algorithms;
this spec states that a site map answers like the Dict on every algorithm, that
the algorithm is fixed when the map is built, how a selection is installed and
cleared, and that a copy is independent of its source.
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/compiler/data/collection_site_select_v1_spec.spl
Selections are process state. The driver latch installs them once from SDN
rules (see driver_collection_policy_latch_spec.spl); this spec installs them
directly and clears them at the end of every example.
## Compatibility and limitations
Interpreter lane. Only point operations exist (has, get, set, remove, len): a
site that iterates its Dict depends on insertion order, which `hash` and
`ordered` do not keep the same way, so such a site must not be converted.
## Verification guidance and troubleshooting
If a converted site misbehaves, compare `storage()` with the selection the
config meant: "dict" means the map was built while the site was off, and a map
never changes algorithm afterwards. Then run the parity example to see which
algorithm differs from the Dict.

## Scenarios

### which algorithms a site token may name

#### accepts exactly linear, hash and ordered

- The three pinned algorithms are valid
   - Expected: collection_site_token_valid_v1("linear") is true
   - Expected: collection_site_token_valid_v1("hash") is true
   - Expected: collection_site_token_valid_v1("ordered") is true
- `auto` is a policy word, not an algorithm; case and blanks are not forgiven
   - Expected: collection_site_token_valid_v1("auto") is false
   - Expected: collection_site_token_valid_v1("Hash") is false
   - Expected: collection_site_token_valid_v1("") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLSITE-01
step("The three pinned algorithms are valid")
expect(collection_site_token_valid_v1("linear")).to_equal(true)
expect(collection_site_token_valid_v1("hash")).to_equal(true)
expect(collection_site_token_valid_v1("ordered")).to_equal(true)
step("`auto` is a policy word, not an algorithm; case and blanks are not forgiven")
expect(collection_site_token_valid_v1("auto")).to_equal(false)
expect(collection_site_token_valid_v1("Hash")).to_equal(false)
expect(collection_site_token_valid_v1("")).to_equal(false)
```

</details>

### an unselected site is the builtin Dict

#### holds the Dict and answers set, get, has, remove and len like one

- A site with no selection reports dict storage and no algorithm
   - Expected: m.storage() equals `dict`
   - Expected: collection_site_token_v1(SITE) equals ``
   - Expected: m.len() equals `0)  # oracle: a new map is empty`
   - Expected: m.has("k") is false
   - Expected: text_get(m, "k") equals `none`
- Set stores, a second set overwrites, get and has see it
   - Expected: m.len() equals `1)  # oracle: the overwrite did not add a second entry`
   - Expected: m.has("k") is true
   - Expected: text_get(m, "k") equals `"6")  # oracle: the later set wins`
- Remove drops the key; removing an absent key changes nothing
   - Expected: m.len() equals `0)  # oracle: the only entry was removed`
   - Expected: m.has("k") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLSITE-02
collection_site_select_clear_v1()
var m: SiteMapV1<text, i64> = site_map_new_v1(SITE)
step("A site with no selection reports dict storage and no algorithm")
expect(m.storage()).to_equal("dict")
expect(collection_site_token_v1(SITE)).to_equal("")
expect(m.len()).to_equal(0)  # oracle: a new map is empty
expect(m.has("k")).to_equal(false)
expect(text_get(m, "k")).to_equal("none")
step("Set stores, a second set overwrites, get and has see it")
m.set("k", 5)
m.set("k", 6)
expect(m.len()).to_equal(1)  # oracle: the overwrite did not add a second entry
expect(m.has("k")).to_equal(true)
expect(text_get(m, "k")).to_equal("6")  # oracle: the later set wins
step("Remove drops the key; removing an absent key changes nothing")
m.remove("k")
m.remove("k")
expect(m.len()).to_equal(0)  # oracle: the only entry was removed
expect(m.has("k")).to_equal(false)
```

</details>

#### keeps a site on the Dict when only another site is selected

- Only the named site leaves the Dict
   - Expected: other.storage() equals `dict`
   - Expected: chosen.storage() equals `hash`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLSITE-02
select_only("hash")
var other: SiteMapV1<text, i64> = site_map_new_v1(OTHER_SITE)
var chosen: SiteMapV1<text, i64> = site_map_new_v1(SITE)
step("Only the named site leaves the Dict")
expect(other.storage()).to_equal("dict")
expect(chosen.storage()).to_equal("hash")
collection_site_select_clear_v1()
```

</details>

### a selected site answers like the Dict

#### gives the same answers on linear, hash and ordered as on the Dict

- The Dict transcript is the reference; read it once
   - Expected: on_dict contains `empty len=0 has=false get=none`
   - Expected: on_dict contains `overwrite len=3 b=20`
   - Expected: on_dict contains `absent-remove len=2`
   - Expected: on_dict contains `reinsert len=3 a=7`
- Same operations on {token}
   - Expected: transcript() equals `on_dict`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLSITE-03
collection_site_select_clear_v1()
val on_dict = transcript()
step("The Dict transcript is the reference; read it once")
expect(on_dict.contains("empty len=0 has=false get=none")).to_equal(true)
expect(on_dict.contains("overwrite len=3 b=20")).to_equal(true)  # oracle: three keys, b rewritten from 2 to 20
expect(on_dict.contains("absent-remove len=2")).to_equal(true)  # oracle: a removed once, the second remove and "never" change nothing
expect(on_dict.contains("reinsert len=3 a=7")).to_equal(true)  # oracle: a came back with its new value
for token in ["linear", "hash", "ordered"]:
    step("Same operations on {token}")
    select_only(token)
    expect(transcript()).to_equal(on_dict)
collection_site_select_clear_v1()
```

</details>

#### reports the selected algorithm through storage and token

- {token}: map and registry agree, integer keys work too
   - Expected: m.storage() equals `token`
   - Expected: collection_site_token_v1(SITE) equals `token`
   - Expected: m.has(7) is true
   - Expected: m.has(8) is false
   - Expected: (m.get(7) ?? false) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLSITE-03
for token in ["linear", "hash", "ordered"]:
    select_only(token)
    var m: SiteMapV1<i64, bool> = site_map_new_v1(SITE)
    step("{token}: map and registry agree, integer keys work too")
    expect(m.storage()).to_equal(token)
    expect(collection_site_token_v1(SITE)).to_equal(token)
    m.set(7, true)
    expect(m.has(7)).to_equal(true)
    expect(m.has(8)).to_equal(false)
    expect((m.get(7) ?? false)).to_equal(true)
collection_site_select_clear_v1()
```

</details>

### the algorithm is fixed when the map is built

#### does not move a live map when the selection changes or is cleared

- A later install of another algorithm leaves the live map on hash
   - Expected: live.storage() equals `hash`
   - Expected: collection_site_token_v1(SITE) equals `linear`
- Clearing the selection does not touch it either, and its entries stay
   - Expected: live.storage() equals `hash`
   - Expected: text_get(live, "kept") equals `"1")  # oracle: the value set before the selection changed`
- A map built after the clear is a Dict
   - Expected: fresh.storage() equals `dict`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLSITE-04
select_only("hash")
var live: SiteMapV1<text, i64> = site_map_new_v1(SITE)
live.set("kept", 1)
step("A later install of another algorithm leaves the live map on hash")
select_only("linear")
expect(live.storage()).to_equal("hash")
expect(collection_site_token_v1(SITE)).to_equal("linear")
step("Clearing the selection does not touch it either, and its entries stay")
collection_site_select_clear_v1()
expect(live.storage()).to_equal("hash")
expect(text_get(live, "kept")).to_equal("1")  # oracle: the value set before the selection changed
step("A map built after the clear is a Dict")
var fresh: SiteMapV1<text, i64> = site_map_new_v1(SITE)
expect(fresh.storage()).to_equal("dict")
```

</details>

#### keeps a map built while the site was off on the Dict after a later install

- Select an algorithm for the site after the map was built
- Select an algorithm for the site after the map was built
   - Expected: early.storage() equals `dict`
   - Expected: text_get(early, "e") equals `"1")  # oracle: the value set while the site was off`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLSITE-04
collection_site_select_clear_v1()
var early: SiteMapV1<text, i64> = site_map_new_v1(SITE)
step("Select an algorithm for the site after the map was built")
step("Select an algorithm for the site after the map was built")
early.set("e", 1)
select_only("ordered")
expect(early.storage()).to_equal("dict")
expect(text_get(early, "e")).to_equal("1")  # oracle: the value set while the site was off
collection_site_select_clear_v1()
```

</details>

### installing a selection

#### replaces the whole previous selection and counts the installed sites

- A second install replaces, it does not merge: the first site is gone
   - Expected: describe_install(collection_site_select_install_v1([OTHER_SITE], ["ordered"])) equals `"ok 1")  # oracle: one site installed`
   - Expected: collection_site_selected_count_v1() equals `1)  # oracle: the earlier two were replaced by one`
   - Expected: collection_site_token_v1(SITE) equals ``
   - Expected: collection_site_token_v1(OTHER_SITE) equals `ordered`
- An empty install is the off identity, the same as a clear
   - Expected: describe_install(collection_site_select_install_v1([], [])) equals `"ok 0")  # oracle: zero sites installed`
   - Expected: collection_site_selected_count_v1() equals `0)  # oracle: nothing selected`
- Clear removes every selection
   - Expected: collection_site_selected_count_v1() equals `0)  # oracle: clear empties the registry`
   - Expected: collection_site_token_v1(SITE) equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLSITE-05
collection_site_select_clear_v1()
expect(collection_site_selected_count_v1()).to_equal(0)  # oracle: nothing is selected after a clear
expect(describe_install(collection_site_select_install_v1([SITE, OTHER_SITE], ["linear", "hash"]))).to_equal("ok 2")  # oracle: two sites installed
expect(collection_site_selected_count_v1()).to_equal(2)  # oracle: two sites installed
expect(collection_site_token_v1(SITE)).to_equal("linear")
expect(collection_site_token_v1(OTHER_SITE)).to_equal("hash")
step("A second install replaces, it does not merge: the first site is gone")
expect(describe_install(collection_site_select_install_v1([OTHER_SITE], ["ordered"]))).to_equal("ok 1")  # oracle: one site installed
expect(collection_site_selected_count_v1()).to_equal(1)  # oracle: the earlier two were replaced by one
expect(collection_site_token_v1(SITE)).to_equal("")
expect(collection_site_token_v1(OTHER_SITE)).to_equal("ordered")
step("An empty install is the off identity, the same as a clear")
expect(describe_install(collection_site_select_install_v1([], []))).to_equal("ok 0")  # oracle: zero sites installed
expect(collection_site_selected_count_v1()).to_equal(0)  # oracle: nothing selected
step("Clear removes every selection")
select_only("hash")
collection_site_select_clear_v1()
expect(collection_site_selected_count_v1()).to_equal(0)  # oracle: clear empties the registry
expect(collection_site_token_v1(SITE)).to_equal("")
```

</details>

#### is all-or-nothing: a rejected install keeps the previous selection

- Different number of sites and algorithms
   - Expected: mismatch contains `2 site(s) but 1 algorithm(s)`
- An algorithm outside linear, hash and ordered, naming the site
   - Expected: unknown contains `collection site {OTHER_SITE}: unknown algorithm 'bogus'`
- The same site selected twice
   - Expected: twice contains `collection site {SITE} is selected twice`
- Valid rows before the bad one were not installed either
   - Expected: collection_site_selected_count_v1() equals `1)  # oracle: still the single linear selection made first`
   - Expected: collection_site_token_v1(SITE) equals `linear`
   - Expected: collection_site_token_v1(OTHER_SITE) equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLSITE-06
select_only("linear")
step("Different number of sites and algorithms")
val mismatch = describe_install(collection_site_select_install_v1([SITE, OTHER_SITE], ["hash"]))
expect(mismatch.contains("2 site(s) but 1 algorithm(s)")).to_equal(true)  # oracle: two sites, one algorithm were passed
step("An algorithm outside linear, hash and ordered, naming the site")
val unknown = describe_install(collection_site_select_install_v1([SITE, OTHER_SITE], ["hash", "bogus"]))
expect(unknown.contains("collection site {OTHER_SITE}: unknown algorithm 'bogus'")).to_equal(true)
step("The same site selected twice")
val twice = describe_install(collection_site_select_install_v1([SITE, OTHER_SITE, SITE], ["hash", "hash", "linear"]))
expect(twice.contains("collection site {SITE} is selected twice")).to_equal(true)
step("Valid rows before the bad one were not installed either")
expect(collection_site_selected_count_v1()).to_equal(1)  # oracle: still the single linear selection made first
expect(collection_site_token_v1(SITE)).to_equal("linear")
expect(collection_site_token_v1(OTHER_SITE)).to_equal("")
collection_site_select_clear_v1()
```

</details>

### copying a site map

#### copies the entries on the same storage as the source, for the Dict and every algorithm

- Copy of a {token} source (blank = Dict)
   - Expected: copy.storage() equals `source.storage()`
   - Expected: copy.len() equals `2)  # oracle: both source entries were copied`
   - Expected: text_get(copy, "a") equals `"1")  # oracle: value of a in the source`
   - Expected: text_get(copy, "b") equals `"2")  # oracle: value of b in the source`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLSITE-07
for token in ["", "linear", "hash", "ordered"]:
    collection_site_select_clear_v1()
    if token != "":
        select_only(token)
    var source: SiteMapV1<text, i64> = site_map_new_v1(SITE)
    source.set("a", 1)
    source.set("b", 2)
    val copy = site_map_copy_v1(source)
    step("Copy of a {token} source (blank = Dict)")
    expect(copy.storage()).to_equal(source.storage())
    expect(copy.len()).to_equal(2)  # oracle: both source entries were copied
    expect(text_get(copy, "a")).to_equal("1")  # oracle: value of a in the source
    expect(text_get(copy, "b")).to_equal("2")  # oracle: value of b in the source
collection_site_select_clear_v1()
```

</details>

#### is independent of its source in both directions

- Changing the copy leaves the source alone (storage '{token}', blank = Dict)
   - Expected: text_get(source, "a") equals `"1")  # oracle: the source value before the copy was changed`
   - Expected: source.has("b") is false
- Changing the source leaves the copy alone
   - Expected: text_get(copy, "a") equals `"100")  # oracle: the value written to the copy`
   - Expected: copy.len() equals `2)  # oracle: a and b in the copy`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLSITE-07
for token in ["", "hash"]:
    collection_site_select_clear_v1()
    if token != "":
        select_only(token)
    var source: SiteMapV1<text, i64> = site_map_new_v1(SITE)
    source.set("a", 1)
    var copy = site_map_copy_v1(source)
    step("Changing the copy leaves the source alone (storage '{token}', blank = Dict)")
    copy.set("a", 100)
    copy.set("b", 2)
    expect(text_get(source, "a")).to_equal("1")  # oracle: the source value before the copy was changed
    expect(source.has("b")).to_equal(false)
    step("Changing the source leaves the copy alone")
    source.remove("a")
    expect(text_get(copy, "a")).to_equal("100")  # oracle: the value written to the copy
    expect(copy.len()).to_equal(2)  # oracle: a and b in the copy
collection_site_select_clear_v1()
```

</details>

#### keeps the source algorithm even when the selection changed after the source was built

- Switch the selection to linear, then copy the ordered source
- Switch the selection to linear, then copy the ordered source
   - Expected: copy.storage() equals `ordered`
   - Expected: text_get(copy, "a") equals `"1")  # oracle: value of a in the source`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLSITE-07
select_only("ordered")
var source: SiteMapV1<text, i64> = site_map_new_v1(SITE)
source.set("a", 1)
step("Switch the selection to linear, then copy the ordered source")
step("Switch the selection to linear, then copy the ordered source")
select_only("linear")
val copy = site_map_copy_v1(source)
expect(copy.storage()).to_equal("ordered")
expect(text_get(copy, "a")).to_equal("1")  # oracle: value of a in the source
collection_site_select_clear_v1()
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 12 |
| Active scenarios | 12 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-COLLSITE-01`
- `REQ-COLLSITE-02`
- `REQ-COLLSITE-03`
- `REQ-COLLSITE-04`
- `REQ-COLLSITE-05`
- `REQ-COLLSITE-06`
- `REQ-COLLSITE-07`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `600c9ba25437320a94a504237ccc99a1012d33f1d314050bcd948e19cfaeaa35`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `600c9ba25437320a94a504237ccc99a1012d33f1d314050bcd948e19cfaeaa35`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `600c9ba25437320a94a504237ccc99a1012d33f1d314050bcd948e19cfaeaa35`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **92/100**; effective score: **92/100**; blockers: **0**.

SSpec documentization score: 92/100
source: 01_unit/compiler/data/collection_site_select_v1_spec.spl
mirror: doc/06_spec/01_unit/compiler/data/collection_site_select_v1_spec.md (current)
findings: 5 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/data/collection_site_select_v1_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/compiler/data/collection_site_select_v1_spec.spl:77:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'accepts exactly linear, hash and ordered' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/data/collection_site_select_v1_spec.spl:89:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'holds the Dict and answers set, get, has, remove and len like one' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/data/collection_site_select_v1_spec.spl:111:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'keeps a site on the Dict when only another site is selected' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/data/collection_site_select_v1_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
