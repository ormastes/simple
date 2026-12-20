# collection_site_select_v1_spec

> A compiler collection site is one Dict-typed field of the compiler, named by a

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 8 | 8 | 0 | 0 |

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
site id such as `ast://compiler/50.mir/mir_lowering_types.spl/label/extern_fn_symbols`.
By default a site IS its builtin Dict: the field keeps the `Dict` type and its
use sites run the original Dict code behind an inline `handle < 0` test. A
selected site instead holds a handle to an `AdaptiveMap` pinned to linear,
hash or ordered, chosen once at construction (see
collection_site_alt_v1_spec.spl). This module is only the selection registry
that maps a site id to its algorithm token. Readers are compiler authors who
convert a Dict field to a site, and operators who select algorithms; this spec
states which tokens are valid, what an install does and refuses, and what the
off identity is.
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/compiler/data/collection_site_select_v1_spec.spl
Selections are process state. The driver latch installs them once from SDN
rules (see driver_collection_policy_latch_spec.spl); this spec installs them
directly and clears them at the end of every example.
## Compatibility and limitations
Interpreter lane. The registry holds two parallel arrays and is reached through
functions only, because a module that imports another module's array gets a
private copy in self-hosted native builds. Selecting is not a promise about
maps that already exist: see collection_site_alt_v1_spec.spl for what an open
map keeps.
## Verification guidance and troubleshooting
If a site stays on its Dict although a config names it, ask the registry with
`collection_site_token_v1(site)`: "" means the site is off, which is also the
answer for a misspelled site id. If an install is refused, nothing was changed:
the message names the first bad row, and the previous selection is still live.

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

### the off identity

#### starts empty, answers an unknown site with an empty token and returns to empty on clear

- Nothing is selected after a clear and every site id answers an empty token
   - Expected: collection_site_selected_count_v1() equals `0)  # oracle: a clear leaves no selection`
   - Expected: collection_site_token_v1(SITE) equals ``
- A selected registry answers only for the sites it holds
   - Expected: install_outcome(collection_site_select_install_v1([SITE], ["hash"])) equals `"ok 1")  # oracle: one site installed`
   - Expected: collection_site_token_v1(SITE) equals `hash`
   - Expected: collection_site_token_v1(OTHER_SITE) equals ``
- Clear is the off identity again
   - Expected: collection_site_selected_count_v1() equals `0)  # oracle: clear empties the registry`
   - Expected: collection_site_token_v1(SITE) equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLSITE-02
collection_site_select_clear_v1()
step("Nothing is selected after a clear and every site id answers an empty token")
expect(collection_site_selected_count_v1()).to_equal(0)  # oracle: a clear leaves no selection
expect(collection_site_token_v1(SITE)).to_equal("")
step("A selected registry answers only for the sites it holds")
expect(install_outcome(collection_site_select_install_v1([SITE], ["hash"]))).to_equal("ok 1")  # oracle: one site installed
expect(collection_site_token_v1(SITE)).to_equal("hash")
expect(collection_site_token_v1(OTHER_SITE)).to_equal("")
step("Clear is the off identity again")
collection_site_select_clear_v1()
expect(collection_site_selected_count_v1()).to_equal(0)  # oracle: clear empties the registry
expect(collection_site_token_v1(SITE)).to_equal("")
```

</details>

#### treats an empty install as the off identity too

- Installing no rows replaces the selection with nothing
   - Expected: install_outcome(collection_site_select_install_v1([], [])) equals `"ok 0")  # oracle: zero sites installed`
   - Expected: collection_site_selected_count_v1() equals `0)  # oracle: the earlier selection was replaced by none`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLSITE-02
collection_site_select_clear_v1()
expect(install_outcome(collection_site_select_install_v1([SITE], ["linear"]))).to_equal("ok 1")  # oracle: one site installed
step("Installing no rows replaces the selection with nothing")
expect(install_outcome(collection_site_select_install_v1([], []))).to_equal("ok 0")  # oracle: zero sites installed
expect(collection_site_selected_count_v1()).to_equal(0)  # oracle: the earlier selection was replaced by none
collection_site_select_clear_v1()
```

</details>

### installing a selection

#### replaces the whole previous selection and counts the installed sites

- A second install replaces, it does not merge: the first site is gone
   - Expected: install_outcome(collection_site_select_install_v1([OTHER_SITE], ["hash"])) equals `"ok 1")  # oracle: one site installed`
   - Expected: collection_site_selected_count_v1() equals `1)  # oracle: the earlier two were replaced by one`
   - Expected: collection_site_token_v1(SITE) equals ``
   - Expected: collection_site_token_v1(OTHER_SITE) equals `hash`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLSITE-03
collection_site_select_clear_v1()
expect(install_outcome(collection_site_select_install_v1([SITE, OTHER_SITE], ["linear", "ordered"]))).to_equal("ok 2")  # oracle: two sites installed
expect(collection_site_selected_count_v1()).to_equal(2)  # oracle: two sites installed
expect(collection_site_token_v1(SITE)).to_equal("linear")
expect(collection_site_token_v1(OTHER_SITE)).to_equal("ordered")
step("A second install replaces, it does not merge: the first site is gone")
expect(install_outcome(collection_site_select_install_v1([OTHER_SITE], ["hash"]))).to_equal("ok 1")  # oracle: one site installed
expect(collection_site_selected_count_v1()).to_equal(1)  # oracle: the earlier two were replaced by one
expect(collection_site_token_v1(SITE)).to_equal("")
expect(collection_site_token_v1(OTHER_SITE)).to_equal("hash")
collection_site_select_clear_v1()
```

</details>

#### knows the three converted compiler sites by their exported ids

- Each id answers its own token, so the ids are distinct
   - Expected: collection_site_token_v1(COLLECTION_SITE_DRIVER_PARSED_CLASSIFICATIONS) equals `linear`
   - Expected: collection_site_token_v1(COLLECTION_SITE_DRIVER_PARSED_OBJECTLESS_PROOFS) equals `hash`
   - Expected: collection_site_token_v1(COLLECTION_SITE_MIR_EXTERN_FN_SYMBOLS) equals `ordered`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLSITE-03
collection_site_select_clear_v1()
val sites: [text] = [COLLECTION_SITE_DRIVER_PARSED_CLASSIFICATIONS, COLLECTION_SITE_DRIVER_PARSED_OBJECTLESS_PROOFS, COLLECTION_SITE_MIR_EXTERN_FN_SYMBOLS]
expect(install_outcome(collection_site_select_install_v1(sites, ["linear", "hash", "ordered"]))).to_equal("ok 3")  # oracle: three sites installed
step("Each id answers its own token, so the ids are distinct")
expect(collection_site_token_v1(COLLECTION_SITE_DRIVER_PARSED_CLASSIFICATIONS)).to_equal("linear")
expect(collection_site_token_v1(COLLECTION_SITE_DRIVER_PARSED_OBJECTLESS_PROOFS)).to_equal("hash")
expect(collection_site_token_v1(COLLECTION_SITE_MIR_EXTERN_FN_SYMBOLS)).to_equal("ordered")
collection_site_select_clear_v1()
```

</details>

### an install is all-or-nothing

#### keeps the previous selection when the lengths differ

- Two sites but one algorithm is refused and the earlier selection survives
   - Expected: mismatch contains `2 site(s) but 1 algorithm(s)`
   - Expected: collection_site_token_v1(SITE) equals `linear`
   - Expected: collection_site_selected_count_v1() equals `1)  # oracle: the single earlier selection survived`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLSITE-04
collection_site_select_clear_v1()
expect(install_outcome(collection_site_select_install_v1([SITE], ["linear"]))).to_equal("ok 1")  # oracle: one site installed
step("Two sites but one algorithm is refused and the earlier selection survives")
val mismatch =install_outcome(collection_site_select_install_v1([SITE, OTHER_SITE], ["hash"]))
expect(mismatch.contains("2 site(s) but 1 algorithm(s)")).to_equal(true)  # oracle: two sites, one algorithm were passed
expect(collection_site_token_v1(SITE)).to_equal("linear")
expect(collection_site_selected_count_v1()).to_equal(1)  # oracle: the single earlier selection survived
collection_site_select_clear_v1()
```

</details>

#### keeps the previous selection when an algorithm is unknown, naming the site

- The good first row is not installed when the second row is bad
   - Expected: unknown contains `collection site {SITE}: unknown algorithm 'bogus'`
   - Expected: collection_site_token_v1(OTHER_SITE) equals ``
   - Expected: collection_site_token_v1(SITE) equals `linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLSITE-04
collection_site_select_clear_v1()
expect(install_outcome(collection_site_select_install_v1([SITE], ["linear"]))).to_equal("ok 1")  # oracle: one site installed
step("The good first row is not installed when the second row is bad")
val unknown = install_outcome(collection_site_select_install_v1([OTHER_SITE, SITE], ["hash", "bogus"]))
expect(unknown.contains("collection site {SITE}: unknown algorithm 'bogus'")).to_equal(true)
expect(collection_site_token_v1(OTHER_SITE)).to_equal("")
expect(collection_site_token_v1(SITE)).to_equal("linear")
collection_site_select_clear_v1()
```

</details>

#### keeps the previous selection when a site appears twice

- The earlier selection is intact, the new rows are absent
   - Expected: collection_site_selected_count_v1() equals `1)  # oracle: still the single ordered selection`
   - Expected: collection_site_token_v1(SITE) equals `ordered`
   - Expected: collection_site_token_v1(OTHER_SITE) equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLSITE-04
collection_site_select_clear_v1()
expect(install_outcome(collection_site_select_install_v1([SITE], ["ordered"]))).to_equal("ok 1")  # oracle: one site installed
val twice = install_outcome(collection_site_select_install_v1([SITE, OTHER_SITE, SITE], ["hash", "hash", "linear"]))
expect(twice.contains("collection site {SITE} is selected twice")).to_equal(true)
step("The earlier selection is intact, the new rows are absent")
expect(collection_site_selected_count_v1()).to_equal(1)  # oracle: still the single ordered selection
expect(collection_site_token_v1(SITE)).to_equal("ordered")
expect(collection_site_token_v1(OTHER_SITE)).to_equal("")
collection_site_select_clear_v1()
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 8 |
| Active scenarios | 8 |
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
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `a06439494fe2d1ced6e1c9634512a7a550d8d744d96db76410be7b5b5e84a004`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `a06439494fe2d1ced6e1c9634512a7a550d8d744d96db76410be7b5b5e84a004`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `a06439494fe2d1ced6e1c9634512a7a550d8d744d96db76410be7b5b5e84a004`  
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
01_unit/compiler/data/collection_site_select_v1_spec.spl:52:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'accepts exactly linear, hash and ordered' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/data/collection_site_select_v1_spec.spl:64:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'starts empty, answers an unknown site with an empty token and returns to empty on clear' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/data/collection_site_select_v1_spec.spl:79:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'treats an empty install as the off identity too' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/data/collection_site_select_v1_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
