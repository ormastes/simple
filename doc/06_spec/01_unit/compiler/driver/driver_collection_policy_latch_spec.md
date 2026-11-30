# driver_collection_policy_latch_spec

> The driver latch decides, once per process, which named compiler collection

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 16 | 16 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# driver_collection_policy_latch_spec

The driver latch decides, once per process, which named compiler collection

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/driver/driver_collection_policy_latch_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
The driver latch decides, once per process, which named compiler collection
sites leave the builtin Dict. It reads SDN `data_policy.rules` rows, resolves
each known site through the shared policy chain (source rules, resolved policy,
adapter decision) and installs the sites whose decision is `linear`, `hash` or
`ordered` into the site registry (collection_site_select_v1); a site reads that registry once, when it opens its alternative map (collection_site_alt_v1). Readers are compiler
authors who add a collection site and operators who select algorithms for the
sites with a config file; this spec states which rules select a site, which
inputs select nothing, that a bad file is rejected as a whole, and how the
latch takes its path and its explain switch.
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/compiler/driver/driver_collection_policy_latch_spec.spl
Set SIMPLE_COLLECTION_POLICY_SDN to the path of an SDN file (the shipped example
is config/data_policy/compiler_collections_v1.sdn) before the compiler starts;
CompilerDriver.create calls `driver_collection_policy_latch_v1(path)` only when it is set.
Set SIMPLE_COLLECTION_POLICY_EXPLAIN=1 to print one decision line per site on
stderr. With the path variable unset the latch is never called and every site keeps its builtin Dict.
## Compatibility and limitations
Interpreter lane. Rule files are written under build/ (git-ignored) and the
environment is restored at the end of every example, so examples do not depend
on order. A site selects an algorithm only through an explicit rule or a pin
written at the site; `auto` states no preference and keeps the Dict because no
measured evidence is admitted yet.
## Verification guidance and troubleshooting
If a site stays on the Dict although the file names it, check the site id in
the rule against `collection_policy_known_sites_v1` (an unknown site id is not
an error, it is ignored) and check that the algorithm is not `auto`. If the
whole file is ignored, read the one stderr line `collection-policy: config
rejected`: it names the first error and means every site is on its Dict.

## Scenarios

### the sites the latch knows

#### lists the three converted compiler collections, none of them pinned at the site

- Three sites, the ids the registry module exports
   - Expected: decls.len() equals `3)  # oracle: two driver sites and one MIR site are converted`
   - Expected: decls[0].site equals `CLASSIFICATIONS`
   - Expected: decls[1].site equals `PROOFS`
   - Expected: decls[2].site equals `EXTERN_FNS`
- Each states no preference, so only a config row can move it off the Dict
   - Expected: decl.source_algorithm equals `auto`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLPOLICY-01
val decls = collection_policy_known_sites_v1()
step("Three sites, the ids the registry module exports")
expect(decls.len()).to_equal(3)  # oracle: two driver sites and one MIR site are converted
expect(decls[0].site).to_equal(CLASSIFICATIONS)
expect(decls[1].site).to_equal(PROOFS)
expect(decls[2].site).to_equal(EXTERN_FNS)
step("Each states no preference, so only a config row can move it off the Dict")
for decl in decls:
    expect(decl.source_algorithm).to_equal("auto")
```

</details>

### inputs that select nothing

#### treats an empty or blank SDN source as the off identity

- Empty and whitespace-only sources decide nothing and install nothing
   - Expected: outcome(collection_policy_apply_v1("", "none.sdn", false)) equals `"ok 0")  # oracle: no site selected`
   - Expected: outcome(collection_policy_apply_v1("  \n\t\n", "blank.sdn", false)) equals `"ok 0")  # oracle: no site selected`
   - Expected: collection_site_selected_count_v1() equals `0)  # oracle: registry stays empty`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLPOLICY-02
quiet()
step("Empty and whitespace-only sources decide nothing and install nothing")
expect(outcome(collection_policy_apply_v1("", "none.sdn", false))).to_equal("ok 0")  # oracle: no site selected
expect(outcome(collection_policy_apply_v1("  \n\t\n", "blank.sdn", false))).to_equal("ok 0")  # oracle: no site selected
expect(collection_site_selected_count_v1()).to_equal(0)  # oracle: registry stays empty
match collection_policy_choices_v1(collection_policy_known_sites_v1(), "", "none.sdn"):
    case Ok(choices): expect(choices.len()).to_equal(0)  # oracle: an empty source yields no choice rows at all
    case Err(e): expect(e).to_equal("an empty source is accepted")
quiet()
```

</details>

#### keeps the Dict for an auto rule, for a rule naming an unknown site and for a file without rules

- `auto` states no preference and no evidence is admitted, so the site stays on the Dict
   - Expected: outcome(collection_policy_apply_v1(rules_text(rule_row("r", EXTERN_FNS, "auto")), "auto.sdn", false)) equals `"ok 0")  # oracle: auto selects no algorithm`
   - Expected: collection_site_token_v1(EXTERN_FNS) equals ``
- A rule for a site the compiler does not know is ignored, not an error
   - Expected: outcome(collection_policy_apply_v1(rules_text(rule_row("r", "ast://compiler/nowhere.spl/label/x", "hash")), "unknown.sdn", false)) equals `"ok 0")  # oracle: the unknown site selects nothing for the known ones`
   - Expected: collection_site_selected_count_v1() equals `0)  # oracle: nothing installed`
- A valid SDN document with no data_policy rules is also the off identity
   - Expected: outcome(collection_policy_apply_v1("unrelated: 1\n", "norules.sdn", false)) equals `"ok 0")  # oracle: no rules, no selection`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLPOLICY-03
quiet()
step("`auto` states no preference and no evidence is admitted, so the site stays on the Dict")
expect(outcome(collection_policy_apply_v1(rules_text(rule_row("r", EXTERN_FNS, "auto")), "auto.sdn", false))).to_equal("ok 0")  # oracle: auto selects no algorithm
expect(collection_site_token_v1(EXTERN_FNS)).to_equal("")
step("A rule for a site the compiler does not know is ignored, not an error")
expect(outcome(collection_policy_apply_v1(rules_text(rule_row("r", "ast://compiler/nowhere.spl/label/x", "hash")), "unknown.sdn", false))).to_equal("ok 0")  # oracle: the unknown site selects nothing for the known ones
expect(collection_site_selected_count_v1()).to_equal(0)  # oracle: nothing installed
step("A valid SDN document with no data_policy rules is also the off identity")
expect(outcome(collection_policy_apply_v1("unrelated: 1\n", "norules.sdn", false))).to_equal("ok 0")  # oracle: no rules, no selection
quiet()
```

</details>

### inputs that select sites

#### selects the three known sites with the algorithms the shipped config names

- Read the shipped example and apply it
   - Expected: outcome(collection_policy_apply_v1(source, SHIPPED, false)) equals `"ok 3")  # oracle: the shipped file has one rule per known site`
- Classifications are linear, the other two are hash
   - Expected: tokens_of_known_sites() equals `linear/hash/hash`
- A map opened after the latch stands on the selected algorithm
   - Expected: site_alt_text_bool_algorithm_v1(handle) equals `linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLPOLICY-04
quiet()
step("Read the shipped example and apply it")
val source = file_read(SHIPPED)
expect(outcome(collection_policy_apply_v1(source, SHIPPED, false))).to_equal("ok 3")  # oracle: the shipped file has one rule per known site
step("Classifications are linear, the other two are hash")
expect(tokens_of_known_sites()).to_equal("linear/hash/hash")
step("A map opened after the latch stands on the selected algorithm")
val handle = site_alt_text_bool_open_v1(CLASSIFICATIONS)
expect(site_alt_text_bool_algorithm_v1(handle)).to_equal("linear")
quiet()
```

</details>

#### selects only the sites a file names and leaves the rest on the Dict

- One rule, for the MIR site, ordered
   - Expected: outcome(collection_policy_apply_v1(rules_text(rule_row("only_mir", EXTERN_FNS, "ordered")), "one.sdn", false)) equals `"ok 1")  # oracle: one rule, one site selected`
   - Expected: tokens_of_known_sites() equals `//ordered`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLPOLICY-04
quiet()
step("One rule, for the MIR site, ordered")
expect(outcome(collection_policy_apply_v1(rules_text(rule_row("only_mir", EXTERN_FNS, "ordered")), "one.sdn", false))).to_equal("ok 1")  # oracle: one rule, one site selected
expect(tokens_of_known_sites()).to_equal("//ordered")
quiet()
```

</details>

#### applies a pin written at the site when the file has no rule for it

- Pinned `ordered` at the site, no SDN rules: the site selects ordered
   - Expected: choice.token equals `ordered`
- The explain line names the site, the selection and why
   - Expected: choice.explain contains `collection-policy: site={EXTERN_FNS}`
   - Expected: choice.explain contains `selected=ordered`
   - Expected: choice.explain contains `applied=true`
   - Expected: choice.explain contains `reason=explicit-pin`
   - Expected: e equals `a pinned site resolves`
- A site left on auto keeps the Dict and says no evidence was admitted
   - Expected: choice.token equals ``
   - Expected: choice.explain contains `applied=false`
   - Expected: choice.explain contains `reason=auto-no-admitted-evidence`
   - Expected: e equals `an auto site resolves`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLPOLICY-05
step("Pinned `ordered` at the site, no SDN rules: the site selects ordered")
match collection_policy_site_choice_v1(decl_pinned("ordered"), []):
    case Ok(choice):
        expect(choice.token).to_equal("ordered")
        step("The explain line names the site, the selection and why")
        expect(choice.explain.contains("collection-policy: site={EXTERN_FNS}")).to_equal(true)
        expect(choice.explain.contains("selected=ordered")).to_equal(true)
        expect(choice.explain.contains("applied=true")).to_equal(true)
        expect(choice.explain.contains("reason=explicit-pin")).to_equal(true)
    case Err(e):
        expect(e).to_equal("a pinned site resolves")
step("A site left on auto keeps the Dict and says no evidence was admitted")
match collection_policy_site_choice_v1(decl_pinned("auto"), []):
    case Ok(choice):
        expect(choice.token).to_equal("")
        expect(choice.explain.contains("applied=false")).to_equal(true)
        expect(choice.explain.contains("reason=auto-no-admitted-evidence")).to_equal(true)
    case Err(e):
        expect(e).to_equal("an auto site resolves")
```

</details>

#### installs only the choices that left the Dict and reports how many

- Two choices, one hash and one on the Dict, with the explain line printed
   - Expected: choices.len() equals `2)  # oracle: one choice per decl`
   - Expected: outcome(collection_policy_install_v1(choices, true)) equals `"ok 1")  # oracle: only the hash choice leaves the Dict`
   - Expected: collection_site_token_v1(EXTERN_FNS) equals `hash`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLPOLICY-05
quiet()
val decls = [decl_pinned("hash"), decl_pinned("auto")]
var choices: [CollectionSiteChoiceV1] = []
for decl in decls:
    match collection_policy_site_choice_v1(decl, []):
        case Ok(choice): choices.push(choice)
        case Err(e): expect(e).to_equal("both decls resolve")
step("Two choices, one hash and one on the Dict, with the explain line printed")
expect(choices.len()).to_equal(2)  # oracle: one choice per decl
expect(outcome(collection_policy_install_v1(choices, true))).to_equal("ok 1")  # oracle: only the hash choice leaves the Dict
expect(collection_site_token_v1(EXTERN_FNS)).to_equal("hash")
quiet()
```

</details>

### a bad file is rejected as a whole

#### rejects an unknown algorithm and leaves every site on the Dict, even one selected earlier

- Select all three from the shipped file first
   - Expected: outcome(collection_policy_apply_v1(file_read(SHIPPED), SHIPPED, false)) equals `"ok 3")  # oracle: one rule per known site`
- A file with one good row and one bogus algorithm is an error naming the algorithm
   - Expected: result contains `'bogus' is not an allowed representation`
- Nothing stays selected: not the good row, not the earlier selection
   - Expected: collection_site_selected_count_v1() equals `0)  # oracle: apply clears first and the error installs nothing`
   - Expected: tokens_of_known_sites() equals `//`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLPOLICY-06
quiet()
step("Select all three from the shipped file first")
expect(outcome(collection_policy_apply_v1(file_read(SHIPPED), SHIPPED, false))).to_equal("ok 3")  # oracle: one rule per known site
step("A file with one good row and one bogus algorithm is an error naming the algorithm")
val mixed = rules_text(rule_row("good", PROOFS, "hash") + rule_row("bad", EXTERN_FNS, "bogus"))
val result = outcome(collection_policy_apply_v1(mixed, "mixed.sdn", false))
expect(result.contains("'bogus' is not an allowed representation")).to_equal(true)
step("Nothing stays selected: not the good row, not the earlier selection")
expect(collection_site_selected_count_v1()).to_equal(0)  # oracle: apply clears first and the error installs nothing
expect(tokens_of_known_sites()).to_equal("//")
quiet()
```

</details>

#### rejects malformed SDN with the parser message

- An unterminated collection is a parse error, so no rule is read at all
   - Expected: result contains `SDN parse error`
   - Expected: collection_site_selected_count_v1() equals `0)  # oracle: nothing installed on error`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLPOLICY-06
quiet()
step("An unterminated collection is a parse error, so no rule is read at all")
val result = outcome(collection_policy_apply_v1("not: [sdn", "broken.sdn", false))
expect(result.contains("SDN parse error")).to_equal(true)
expect(collection_site_selected_count_v1()).to_equal(0)  # oracle: nothing installed on error
quiet()
```

</details>

### the environment-driven latch

#### does nothing with the env unset, and returns every site to the Dict

- A selection left over from earlier is cleared by an unset latch
   - Expected: outcome(collection_policy_apply_v1(file_read(SHIPPED), SHIPPED, false)) equals `"ok 3")  # oracle: one rule per known site`
   - Expected: outcome(driver_collection_policy_latch_v1("")) equals `"ok 0")  # oracle: an empty path selects no site`
   - Expected: collection_site_selected_count_v1() equals `0)  # oracle: the latch cleared the leftover selection`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLPOLICY-07
quiet()
step("A selection left over from earlier is cleared by an unset latch")
expect(outcome(collection_policy_apply_v1(file_read(SHIPPED), SHIPPED, false))).to_equal("ok 3")  # oracle: one rule per known site
expect(outcome(driver_collection_policy_latch_v1(""))).to_equal("ok 0")  # oracle: an empty path selects no site
expect(collection_site_selected_count_v1()).to_equal(0)  # oracle: the latch cleared the leftover selection
quiet()
```

</details>

#### reports an unreadable path once and keeps every site on the Dict

- The path does not exist
   - Expected: result contains `file not readable: {MISSING_PATH}`
   - Expected: collection_site_selected_count_v1() equals `0)  # oracle: nothing installed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLPOLICY-07
quiet()
step("The path does not exist")
val result = outcome(driver_collection_policy_latch_v1(MISSING_PATH))
expect(result.contains("file not readable: {MISSING_PATH}")).to_equal(true)
expect(collection_site_selected_count_v1()).to_equal(0)  # oracle: nothing installed
quiet()
```

</details>

#### installs a good file, with or without the explain switch

- Without the explain switch
   - Expected: outcome(driver_collection_policy_latch_v1(GOOD_PATH)) equals `"ok 2")  # oracle: two rows, two sites selected`
   - Expected: tokens_of_known_sites() equals `ordered/linear/`
- EXPLAIN=1 prints one decision line per site on stderr and selects the same
   - Expected: outcome(driver_collection_policy_latch_v1(GOOD_PATH)) equals `"ok 2")  # oracle: explain does not change the selection`
   - Expected: tokens_of_known_sites() equals `ordered/linear/`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLPOLICY-08
quiet()
val written = file_write(GOOD_PATH, rules_text(rule_row("a", CLASSIFICATIONS, "ordered") + rule_row("b", PROOFS, "linear")))
expect(written).to_equal(true)
step("Without the explain switch")
expect(outcome(driver_collection_policy_latch_v1(GOOD_PATH))).to_equal("ok 2")  # oracle: two rows, two sites selected
expect(tokens_of_known_sites()).to_equal("ordered/linear/")
step("EXPLAIN=1 prints one decision line per site on stderr and selects the same")
collection_site_select_clear_v1()
env_set(EXPLAIN_ENV, "1")
expect(outcome(driver_collection_policy_latch_v1(GOOD_PATH))).to_equal("ok 2")  # oracle: explain does not change the selection
expect(tokens_of_known_sites()).to_equal("ordered/linear/")
quiet()
```

</details>

#### rejects a bad file, reports it once on stderr and leaves every site on the Dict

- The latch returns the error and installs nothing
   - Expected: result contains `'bogus' is not an allowed representation`
   - Expected: collection_site_selected_count_v1() equals `0)  # oracle: a rejected config selects nothing`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLPOLICY-08
quiet()
val written = file_write(BAD_PATH, rules_text(rule_row("bad", EXTERN_FNS, "bogus")))
expect(written).to_equal(true)
step("The latch returns the error and installs nothing")
val result = outcome(driver_collection_policy_latch_v1(BAD_PATH))
expect(result.contains("'bogus' is not an allowed representation")).to_equal(true)
expect(collection_site_selected_count_v1()).to_equal(0)  # oracle: a rejected config selects nothing
quiet()
```

</details>

### a rule with pin false is a hint

#### still selects the site when no pin exists for it

- Rule precedence is pins, then hints, then the default; with no pin the hint decides
   - Expected: outcome(collection_policy_apply_v1(hint, "hint.sdn", false)) equals `"ok 1")  # oracle: the hint is the only rule for the site and selects it`
   - Expected: tokens_of_known_sites() equals `//ordered`
- The explain line names the site; the adapter words a hint like a pin (reason=explicit-pin)
   - Expected: choices.len() equals `3)  # oracle: one choice per known site, selected or not`
   - Expected: choices[2].token equals `ordered`
   - Expected: choices[2].explain contains `collection-policy: site={EXTERN_FNS}`
   - Expected: choices[0].token equals ``
   - Expected: e equals `a hint resolves`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLPOLICY-09
quiet()
step("Rule precedence is pins, then hints, then the default; with no pin the hint decides")
val hint = rules_text(rule_row_pin("hint_only", EXTERN_FNS, "ordered", false))
expect(outcome(collection_policy_apply_v1(hint, "hint.sdn", false))).to_equal("ok 1")  # oracle: the hint is the only rule for the site and selects it
expect(tokens_of_known_sites()).to_equal("//ordered")
step("The explain line names the site; the adapter words a hint like a pin (reason=explicit-pin)")
match collection_policy_choices_v1(collection_policy_known_sites_v1(), hint, "hint.sdn"):
    case Ok(choices):
        expect(choices.len()).to_equal(3)  # oracle: one choice per known site, selected or not
        expect(choices[2].token).to_equal("ordered")
        expect(choices[2].explain.contains("collection-policy: site={EXTERN_FNS}")).to_equal(true)
        expect(choices[0].token).to_equal("")
    case Err(e):
        expect(e).to_equal("a hint resolves")
quiet()
```

</details>

#### loses to a pin for the same site, whichever row comes first

- An SDN pin for hash outranks an SDN hint for linear on the same site
   - Expected: outcome(collection_policy_apply_v1(pin_first, "pin_first.sdn", false)) equals `"ok 2")  # oracle: the extern site (pin wins) and the proofs site (its own hi... (full value in folded executable source)`
   - Expected: tokens_of_known_sites() equals `/linear/hash`
- The same rows in the opposite order give the same answer
   - Expected: outcome(collection_policy_apply_v1(hint_first, "hint_first.sdn", false)) equals `"ok 1")  # oracle: only the extern site has rules`
   - Expected: tokens_of_known_sites() equals `//hash`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLPOLICY-09
quiet()
val pin_first = rules_text(rule_row_pin("pinned", EXTERN_FNS, "hash", true) + rule_row_pin("hinted", PROOFS, "linear", false) + rule_row_pin("hint", EXTERN_FNS, "linear", false))
step("An SDN pin for hash outranks an SDN hint for linear on the same site")
expect(outcome(collection_policy_apply_v1(pin_first, "pin_first.sdn", false))).to_equal("ok 2")  # oracle: the extern site (pin wins) and the proofs site (its own hint) are selected
expect(tokens_of_known_sites()).to_equal("/linear/hash")
step("The same rows in the opposite order give the same answer")
val hint_first = rules_text(rule_row_pin("hint", EXTERN_FNS, "linear", false) + rule_row_pin("pinned", EXTERN_FNS, "hash", true))
expect(outcome(collection_policy_apply_v1(hint_first, "hint_first.sdn", false))).to_equal("ok 1")  # oracle: only the extern site has rules
expect(tokens_of_known_sites()).to_equal("//hash")
quiet()
```

</details>

#### loses to a pin written at the site

- The site pins hash, the config hints linear: the pin wins
   - Expected: choices.len() equals `1)  # oracle: one decl, one choice`
   - Expected: choices[0].token equals `hash`
   - Expected: e equals `a pin and a hint resolve`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLPOLICY-09
quiet()
step("The site pins hash, the config hints linear: the pin wins")
val hint = rules_text(rule_row_pin("hint", EXTERN_FNS, "linear", false))
match collection_policy_choices_v1([decl_pinned("hash")], hint, "hint.sdn"):
    case Ok(choices):
        expect(choices.len()).to_equal(1)  # oracle: one decl, one choice
        expect(choices[0].token).to_equal("hash")
    case Err(e):
        expect(e).to_equal("a pin and a hint resolve")
quiet()
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 16 |
| Active scenarios | 16 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-COLLPOLICY-01`
- `REQ-COLLPOLICY-02`
- `REQ-COLLPOLICY-03`
- `REQ-COLLPOLICY-04`
- `REQ-COLLPOLICY-05`
- `REQ-COLLPOLICY-06`
- `REQ-COLLPOLICY-07`
- `REQ-COLLPOLICY-08`
- `REQ-COLLPOLICY-09`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `a392c6700b24125e2fa63b1c2e68681aa8e7faf767ae740d864703f05eb7d4d6`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `a392c6700b24125e2fa63b1c2e68681aa8e7faf767ae740d864703f05eb7d4d6`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `a392c6700b24125e2fa63b1c2e68681aa8e7faf767ae740d864703f05eb7d4d6`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **92/100**; effective score: **92/100**; blockers: **0**.

SSpec documentization score: 92/100
source: 01_unit/compiler/driver/driver_collection_policy_latch_spec.spl
mirror: doc/06_spec/01_unit/compiler/driver/driver_collection_policy_latch_spec.md (current)
findings: 5 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/driver/driver_collection_policy_latch_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/compiler/driver/driver_collection_policy_latch_spec.spl:83:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'lists the three converted compiler collections, none of them pinned at the site' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/driver/driver_collection_policy_latch_spec.spl:96:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'treats an empty or blank SDN source as the off identity' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/driver/driver_collection_policy_latch_spec.spl:108:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'keeps the Dict for an auto rule, for a rule naming an unknown site and for a file without rules' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/driver/driver_collection_policy_latch_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
