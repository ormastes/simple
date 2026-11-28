# collection_feedback_mcdc_spec

> collection_feedback turns an attributed collection declaration into stable site

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 14 | 14 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# collection_feedback_mcdc_spec

collection_feedback turns an attributed collection declaration into stable site

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/frontend/coverage/collection_feedback_mcdc_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
collection_feedback turns an attributed collection declaration into stable site
identities and rewrites its initializer so a run-scoped prior can reach the
container. Readers are parser and collection-profile authors who must keep site
identities stable across whitespace, comments and unrelated edits.
Plan: doc/03_plan/compiler/data/adaptive_collections_profiling_switching_2026-09-16.md
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/compiler/frontend/coverage/collection_feedback_mcdc_spec.spl
## Compatibility and limitations
Unknown sites answer nothing (see doc/08_tracking/bug/text_to_i64_empty_returns_zero_unknown_site_matches_first_profile_2026-11-29.md).
## Verification guidance and troubleshooting
A RED rewrite scenario names the constructor shape it feeds; a RED identity scenario
means normalisation changed what counts as the same declaration.

## Scenarios

### Collection declaration normalisation

#### drops comments and insignificant whitespace but keeps string contents

- Normalise declarations that differ only in spacing and comments
- Verify the canonical forms
   - Expected: spaced equals `tight)  # oracle: spacing and the comment do not change identity`
   - Expected: words equals `"val x")  # oracle: one space survives between two words`
   - Expected: quoted equals `"s="a  b"")  # oracle: string contents keep their spaces`
   - Expected: escaped equals `s="a\\"  b"`
   - Expected: raw equals `s=r"a\\  b"`
   - Expected: single equals `c='x y'`
   - Expected: tabbed equals `a=1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Normalise declarations that differ only in spacing and comments")
val tight = parser_collection_normalize_declaration("a=1 b")
val spaced = parser_collection_normalize_declaration("a  =  1 # note\nb")
val words = parser_collection_normalize_declaration("val   x")
val quoted = parser_collection_normalize_declaration("s = \"a  b\"  # tail")
val escaped = parser_collection_normalize_declaration("s = \"a\\\"  b\"")
val raw = parser_collection_normalize_declaration("s = r\"a\\  b\"")
val single = parser_collection_normalize_declaration("c = 'x y'")
val tabbed = parser_collection_normalize_declaration("a\t=\r\n1")
step("Verify the canonical forms")
expect(spaced).to_equal(tight)  # oracle: spacing and the comment do not change identity
expect(words).to_equal("val x")  # oracle: one space survives between two words
expect(quoted).to_equal("s=\"a  b\"")  # oracle: string contents keep their spaces
expect(escaped).to_equal("s=\"a\\\"  b\"")
expect(raw).to_equal("s=r\"a\\  b\"")
expect(single).to_equal("c='x y'")
expect(tabbed).to_equal("a=1")
```

</details>

#### hashes equivalent declarations identically and different ones differently

- Hash two spellings and a different declaration
- Verify the versioned prefix and the equality
   - Expected: first equals `second`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Hash two spellings and a different declaration")
val first = parser_collection_declaration_hash("var xs = AdaptiveSet.new()")
val second = parser_collection_declaration_hash("var  xs   =  AdaptiveSet.new()  # note")
val other = parser_collection_declaration_hash("var ys = AdaptiveSet.new()")
step("Verify the versioned prefix and the equality")
expect(first.starts_with("n1.")).to_be(true)
expect(first).to_equal(second)
expect(first).to_not_equal(other)
```

</details>

### Collection site identity

#### validates labels

- Offer empty, overlong, punctuated, non-ASCII and valid labels
- Verify only word characters, dot and dash up to 128 pass


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Offer empty, overlong, punctuated, non-ASCII and valid labels")
val overlong = "a".repeat(129)
val longest = "a".repeat(128)
step("Verify only word characters, dot and dash up to 128 pass")
expect(parser_collection_label_valid("")).to_be(false)
expect(parser_collection_label_valid(overlong)).to_be(false)
expect(parser_collection_label_valid(longest)).to_be(true)  # oracle: 128 is the inclusive limit
expect(parser_collection_label_valid("a b")).to_be(false)
expect(parser_collection_label_valid("caf\u00e9")).to_be(false)
expect(parser_collection_label_valid("set-1.v_2")).to_be(true)
```

</details>

#### issues each label once per module

- Reset, then claim a label twice and an invalid label
- Verify the first claim wins and the rest are refused or independent
   - Expected: first equals `ast://m.spl/label/sym.table`
   - Expected: again equals `"")  # oracle: a label has one namespace per module`
   - Expected: invalid equals ``
   - Expected: other equals `ast://m.spl/label/other`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Reset, then claim a label twice and an invalid label")
parser_collection_site_reset()
val first = parser_collection_label_site_id("m.spl", "sym.table")
val again = parser_collection_label_site_id("m.spl", "sym.table")
val invalid = parser_collection_label_site_id("m.spl", "bad label")
val other = parser_collection_label_site_id("m.spl", "other")
step("Verify the first claim wins and the rest are refused or independent")
expect(first).to_equal("ast://m.spl/label/sym.table")
expect(again).to_equal("")  # oracle: a label has one namespace per module
expect(invalid).to_equal("")
expect(other).to_equal("ast://m.spl/label/other")
```

</details>

#### numbers repeated local declarations and keeps field ids positional

- Reset, push an owner, and name the same local twice and a field once
- Verify ordinals, owner scoping and stems
   - Expected: first equals `ast://m.spl/Outer/run/local/xs#n1.aa`
   - Expected: second equals `"ast://m.spl/Outer/run/local/xs#n1.aa:1")  # oracle: the second identical dec... (full value in folded executable source)`
   - Expected: field equals `ast://m.spl/Outer/run/items#n1.bb`
   - Expected: before equals ``
   - Expected: inner equals `Outer`
   - Expected: top equals `ast://m.spl/local/xs`
   - Expected: top_field equals `ast://m.spl/xs`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Reset, push an owner, and name the same local twice and a field once")
parser_collection_site_reset()
val before = parser_collection_site_owner_push("Outer")
val inner = parser_collection_site_owner_push("run")
val first = parser_collection_local_site_id("m.spl", "xs", "n1.aa")
val second = parser_collection_local_site_id("m.spl", "xs", "n1.aa")
val field = parser_collection_field_site_id("m.spl", "items", "n1.bb")
parser_collection_site_owner_restore(inner)
parser_collection_site_owner_restore(before)
val top = parser_collection_site_stem("m.spl", "", "xs", false)
val top_field = parser_collection_site_stem("m.spl", "", "xs", true)
step("Verify ordinals, owner scoping and stems")
expect(first).to_equal("ast://m.spl/Outer/run/local/xs#n1.aa")
expect(second).to_equal("ast://m.spl/Outer/run/local/xs#n1.aa:1")  # oracle: the second identical declaration gets ordinal 1
expect(field).to_equal("ast://m.spl/Outer/run/items#n1.bb")
expect(before).to_equal("")
expect(inner).to_equal("Outer")
expect(top).to_equal("ast://m.spl/local/xs")
expect(top_field).to_equal("ast://m.spl/xs")
```

</details>

#### normalises paths into module keys

- Normalise separators, separators in keys, and a path under the working directory
- Verify the relative form, the slash form and the cleaned key
   - Expected: under equals `app/x.spl`
   - Expected: outside equals `C:/elsewhere/y.spl`
   - Expected: key equals `a_b_c_d.spl`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Normalise separators, separators in keys, and a path under the working directory")
val root = cwd_process().replace("\\", "/")
val under = collection_project_relative_path(root + "/app/x.spl")
val outside = collection_project_relative_path("C:\\elsewhere\\y.spl")
val key = parser_collection_module_key("a;b\nc\rd.spl")
step("Verify the relative form, the slash form and the cleaned key")
expect(under).to_equal("app/x.spl")
expect(outside).to_equal("C:/elsewhere/y.spl")
expect(key).to_equal("a_b_c_d.spl")
```

</details>

### Collection feedback catalogue

#### installs a valid slice and answers for its sites

- Clear, check inactivity, install one profile and ask for it
- Verify the lifecycle
   - Expected: hit.unwrap().lookup_count_p95 equals `40`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Clear, check inactivity, install one profile and ask for it")
parser_collection_feedback_clear()
val inactive = parser_collection_feedback_active()
val before = parser_collection_feedback_for_site("ast://m.spl/local/xs#n1.aa")
val installed = parser_collection_feedback_install("t", [prior("ast://m.spl/local/xs#n1.aa", "t")])
val hit = parser_collection_feedback_for_site("ast://m.spl/local/xs#n1.aa")
val unknown = parser_collection_feedback_for_site("ast://m.spl/local/other#n1.zz")
val active = parser_collection_feedback_active()
parser_collection_feedback_clear()
step("Verify the lifecycle")
expect(inactive).to_be(false)
expect(before.is_none()).to_be(true)
expect(installed).to_be(true)
expect(hit.unwrap().lookup_count_p95).to_equal(40)
expect(unknown.is_none()).to_be(true)  # oracle: an unknown site has no profile, not the first one
expect(active).to_be(true)
expect(parser_collection_feedback_active()).to_be(false)
```

</details>

#### refuses each malformed target or profile

- Install with bad targets and with one broken field per profile
- Verify every one is refused
- Verify the probe and collision rules and a duplicate site
   - Exec capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Install with bad targets and with one broken field per profile")
val ok_site = "ast://m.spl/local/xs#n1.aa"
val bad_targets = ["", "a;b", "a\nb", "a\rb"]
step("Verify every one is refused")
for target in bad_targets:
    expect(parser_collection_feedback_install(target, [prior(ok_site, "t")])).to_be(false)
expect(parser_collection_feedback_install("t", [broken("file://x", "t", 1, 1, 1, 1, 0)])).to_be(false)
expect(parser_collection_feedback_install("t", [broken("ast://a;b", "t", 1, 1, 1, 1, 0)])).to_be(false)
expect(parser_collection_feedback_install("t", [broken("ast://a\nb", "t", 1, 1, 1, 1, 0)])).to_be(false)
expect(parser_collection_feedback_install("t", [broken("ast://a\rb", "t", 1, 1, 1, 1, 0)])).to_be(false)
expect(parser_collection_feedback_install("t", [broken(ok_site, "x", 1, 1, 1, 1, 0)])).to_be(false)
expect(parser_collection_feedback_install("t", [broken(ok_site, "t", 0, 1, 1, 1, 0)])).to_be(false)
expect(parser_collection_feedback_install("t", [broken(ok_site, "t", 1, -1, 1, 1, 0)])).to_be(false)
expect(parser_collection_feedback_install("t", [broken(ok_site, "t", 1, 1, -1, 1, 0)])).to_be(false)
expect(parser_collection_feedback_install("t", [broken(ok_site, "t", 1, 1, 1, -1, 0)])).to_be(false)
expect(parser_collection_feedback_install("t", [broken(ok_site, "t", 1, 1, 1, 1, -1)])).to_be(false)
expect(parser_collection_feedback_install("t", [broken(ok_site, "t", 2, 1, 1, 2, 0)])).to_be(false)
expect(parser_collection_feedback_install("t", [broken(ok_site, "t", 2, 1, 1, 0, 2)])).to_be(false)
expect(parser_collection_feedback_install("t", [broken(ok_site, "t", 1, 1, 10, 8, 1)])).to_be(false)
step("Verify the probe and collision rules and a duplicate site")
expect(parser_collection_feedback_install("t", [measured(-2, -1)])).to_be(false)
expect(parser_collection_feedback_install("t", [measured(-1, -2)])).to_be(false)
expect(parser_collection_feedback_install("t", [measured(3, -1)])).to_be(false)
expect(parser_collection_feedback_install("t", [measured(3, 5)])).to_be(false)
expect(parser_collection_feedback_install("t", [prior(ok_site, "t"), prior(ok_site, "t")])).to_be(false)
var crowd: [AdaptiveSetWorkloadProfile] = []
for i in 0..100001:
    crowd.push(prior("ast://crowd/{i}", "t"))
expect(parser_collection_feedback_install("t", crowd)).to_be(false)  # oracle: more than 100000 profiles are refused
expect(parser_collection_feedback_install("t", [measured(5, 3)])).to_be(true)
parser_collection_feedback_clear()
```

</details>

#### saves and restores the whole parser state

- Install a profile and a label, take the state, then install it back
- Verify take empties and install restores both catalogue and labels
   - Expected: relabel equals `"")  # oracle: the claimed label came back with the state`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Install a profile and a label, take the state, then install it back")
parser_collection_site_reset()
parser_collection_feedback_install("t", [prior("ast://m.spl/local/xs#n1.aa", "t")])
parser_collection_label_site_id("m.spl", "kept")
val saved = collection_feedback_state_take()
val emptied = parser_collection_feedback_active()
collection_feedback_state_install(saved)
val restored = parser_collection_feedback_active()
val relabel = parser_collection_label_site_id("m.spl", "kept")
parser_collection_feedback_clear()
parser_collection_site_reset()
step("Verify take empties and install restores both catalogue and labels")
expect(emptied).to_be(false)
expect(restored).to_be(true)
expect(relabel).to_equal("")  # oracle: the claimed label came back with the state
```

</details>

### Attributed initializer rewrite

#### rewrites a plain constructor to attributed_at_site

- Rewrite each supported family's plain constructors
- Verify the rewritten call shape
   - Expected: expr_get_tag(text_set) equals `EXPR_METHOD_CALL`
   - Expected: expr_get_str(text_set) equals `attributed_at_site`
   - Expected: expr_get_args(text_set).len() equals `3)  # oracle: source, algorithm and site`
   - Expected: expr_get_str(expr_get_left(text_set)) equals `AdaptiveTextSet`
   - Expected: expr_get_str(text_map) equals `attributed_at_site`
   - Expected: expr_get_str(expr_get_left(generic_set)) equals `AdaptiveSet`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Rewrite each supported family's plain constructors")
parser_collection_feedback_clear()
val text_set = parser_collection_attributed_expr(call_on("AdaptiveTextSet", "new", []), "hash", "ast://m.spl/local/xs#n1.aa", "")
val text_map = parser_collection_attributed_expr(call_on("AdaptiveTextMap", "with_profile", []), "linear", "ast://m.spl/local/ys#n1.bb", "")
val generic_set = parser_collection_attributed_expr(call_on("AdaptiveSet", "with_site_and_target", [expr_int_lit(0, 0), site_arg("ast://m.spl/local/zs#n1.cc"), site_arg("")]), "ordered", "ast://m.spl/local/zs#n1.cc", "")
step("Verify the rewritten call shape")
expect(expr_get_tag(text_set)).to_equal(EXPR_METHOD_CALL)
expect(expr_get_str(text_set)).to_equal("attributed_at_site")
expect(expr_get_args(text_set).len()).to_equal(3)  # oracle: source, algorithm and site
expect(expr_get_str(expr_get_left(text_set))).to_equal("AdaptiveTextSet")
expect(expr_get_str(text_map)).to_equal("attributed_at_site")
expect(expr_get_str(expr_get_left(generic_set))).to_equal("AdaptiveSet")
```

</details>

#### embeds an admitted prior when one exists for the effective site

- Install a prior and rewrite the matching site, and one with an explicit site
- Verify the embedded form and its eleven arguments
   - Expected: expr_get_str(matched) equals `attributed_with_prior_at_site`
   - Expected: expr_get_args(matched).len() equals `11)  # oracle: source, algorithm, site, target and seven counts`
   - Expected: expr_get_str(explicit) equals `attributed_with_prior_at_site`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Install a prior and rewrite the matching site, and one with an explicit site")
parser_collection_feedback_install("t", [prior("ast://m.spl/local/xs#n1.aa", "t"), prior("ast://explicit#1", "t")])
val matched = parser_collection_attributed_expr(call_on("AdaptiveTextSet", "new", []), "auto", "ast://m.spl/local/xs#n1.aa", "")
val explicit = parser_collection_attributed_expr(
    call_on("AdaptiveTextSet", "with_site", [expr_int_lit(0, 0), site_arg("ast://explicit#1")]), "auto", "ast://other", "")
parser_collection_feedback_clear()
step("Verify the embedded form and its eleven arguments")
expect(expr_get_str(matched)).to_equal("attributed_with_prior_at_site")
expect(expr_get_args(matched).len()).to_equal(11)  # oracle: source, algorithm, site, target and seven counts
expect(expr_get_str(explicit)).to_equal("attributed_with_prior_at_site")
```

</details>

#### refuses an explicit site that is missing, computed or not a parser site

- Rewrite with_site over a text family with too few, a computed and a non-AST site argument
- Verify only the literal parser site is accepted
   - Expected: few equals `-1`
   - Expected: computed equals `-1`
   - Expected: plain equals `-1`
   - Expected: expr_get_str(good) equals `attributed_at_site`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Rewrite with_site over a text family with too few, a computed and a non-AST site argument")
parser_collection_feedback_clear()
val few = parser_collection_attributed_expr(call_on("AdaptiveTextSet", "with_site", [expr_int_lit(0, 0)]), "hash", "ast://s", "")
val computed = parser_collection_attributed_expr(call_on("AdaptiveTextSet", "with_site", [expr_int_lit(0, 0), expr_int_lit(1, 0)]), "hash", "ast://s", "")
val plain = parser_collection_attributed_expr(call_on("AdaptiveTextSet", "with_site", [expr_int_lit(0, 0), site_arg("plain")]), "hash", "ast://s", "")
val good = parser_collection_attributed_expr(call_on("AdaptiveTextSet", "with_site", [expr_int_lit(0, 0), site_arg("ast://given")]), "hash", "ast://s", "")
step("Verify only the literal parser site is accepted")
expect(few).to_equal(-1)
expect(computed).to_equal(-1)
expect(plain).to_equal(-1)
expect(expr_get_str(good)).to_equal("attributed_at_site")
```

</details>

#### checks the explicit target against the installed catalogue

- Install a catalogue for target t and rewrite with_site_and_target with missing, computed, foreign, empty and matching targets
- Verify the refusals, and that no catalogue skips the target check
   - Expected: missing equals `-1`
   - Expected: computed equals `-1`
   - Expected: foreign equals `-1`
   - Expected: expr_get_str(empty) equals `attributed_with_prior_at_site`
   - Expected: expr_get_str(same) equals `attributed_with_prior_at_site`
   - Expected: expr_get_str(no_catalogue) equals `attributed_at_site`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Install a catalogue for target t and rewrite with_site_and_target with missing, computed, foreign, empty and matching targets")
parser_collection_feedback_install("t", [prior("ast://m.spl/local/xs#n1.aa", "t")])
val site = site_arg("ast://m.spl/local/xs#n1.aa")
val missing = parser_collection_attributed_expr(call_on("AdaptiveTextSet", "with_site_and_target", [expr_int_lit(0, 0), site]), "hash", "ast://s", "")
val computed = parser_collection_attributed_expr(call_on("AdaptiveTextSet", "with_site_and_target", [expr_int_lit(0, 0), site, expr_int_lit(1, 0)]), "hash", "ast://s", "")
val foreign = parser_collection_attributed_expr(call_on("AdaptiveTextSet", "with_site_and_target", [expr_int_lit(0, 0), site, site_arg("other")]), "hash", "ast://s", "")
val empty = parser_collection_attributed_expr(call_on("AdaptiveTextSet", "with_site_and_target", [expr_int_lit(0, 0), site, site_arg("")]), "hash", "ast://s", "")
val same = parser_collection_attributed_expr(call_on("AdaptiveTextSet", "with_attribute", [expr_int_lit(0, 0), site, site_arg("t")]), "hash", "ast://s", "")
parser_collection_feedback_clear()
val no_catalogue = parser_collection_attributed_expr(call_on("AdaptiveTextSet", "with_site_and_target", [expr_int_lit(0, 0), site]), "hash", "ast://s", "")
step("Verify the refusals, and that no catalogue skips the target check")
expect(missing).to_equal(-1)
expect(computed).to_equal(-1)
expect(foreign).to_equal(-1)
expect(expr_get_str(empty)).to_equal("attributed_with_prior_at_site")
expect(expr_get_str(same)).to_equal("attributed_with_prior_at_site")
expect(expr_get_str(no_catalogue)).to_equal("attributed_at_site")
```

</details>

#### uses the declared family when the source is not a recognised constructor

- Rewrite with a declared family over an identifier, a mismatched receiver, an unknown receiver and a text-only constructor on a generic type
- Verify which of them are rewritten
   - Expected: expr_get_str(expr_get_left(declared)) equals `AdaptiveMap`
   - Expected: mismatch equals `-1`
   - Expected: expr_get_str(agree) equals `attributed_at_site`
   - Expected: expr_get_str(unknown_receiver) equals `attributed_at_site`
   - Expected: no_family equals `-1`
   - Expected: expr_get_str(text_only_on_generic) equals `attributed_at_site`
   - Expected: text_only_mismatch equals `-1`
   - Expected: expr_get_str(not_ident_receiver) equals `attributed_at_site`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Rewrite with a declared family over an identifier, a mismatched receiver, an unknown receiver and a text-only constructor on a generic type")
parser_collection_feedback_clear()
val declared = parser_collection_attributed_expr(expr_ident("make", 0), "hash", "ast://s", "AdaptiveMap")
val mismatch = parser_collection_attributed_expr(call_on("AdaptiveSet", "new", []), "hash", "ast://s", "AdaptiveMap")
val agree = parser_collection_attributed_expr(call_on("AdaptiveMap", "new", []), "hash", "ast://s", "AdaptiveMap")
val unknown_receiver = parser_collection_attributed_expr(call_on("Other", "new", []), "hash", "ast://s", "AdaptiveSet")
val no_family = parser_collection_attributed_expr(expr_ident("make", 0), "hash", "ast://s", "")
val text_only_on_generic = parser_collection_attributed_expr(call_on("AdaptiveSet", "with_site", [expr_int_lit(0, 0), site_arg("ast://given")]), "hash", "ast://s", "AdaptiveSet")
val text_only_mismatch = parser_collection_attributed_expr(call_on("AdaptiveSet", "with_site", [expr_int_lit(0, 0), site_arg("ast://given")]), "hash", "ast://s", "AdaptiveMap")
val not_ident_receiver = parser_collection_attributed_expr(expr_method_call(expr_string_lit("x", 0), "new", [], 0), "hash", "ast://s", "AdaptiveSet")
step("Verify which of them are rewritten")
expect(expr_get_str(expr_get_left(declared))).to_equal("AdaptiveMap")
expect(mismatch).to_equal(-1)
expect(expr_get_str(agree)).to_equal("attributed_at_site")
expect(expr_get_str(unknown_receiver)).to_equal("attributed_at_site")
expect(no_family).to_equal(-1)
expect(expr_get_str(text_only_on_generic)).to_equal("attributed_at_site")
expect(text_only_mismatch).to_equal(-1)
expect(expr_get_str(not_ident_receiver)).to_equal("attributed_at_site")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 14 |
| Active scenarios | 14 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PSC-001`
- `REQ-PSC-004`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `717c1de44cbc3cce5ad429066979facf01039d3f981938f19eafa1e2e0631ee0`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `717c1de44cbc3cce5ad429066979facf01039d3f981938f19eafa1e2e0631ee0`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `717c1de44cbc3cce5ad429066979facf01039d3f981938f19eafa1e2e0631ee0`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **88/100**; effective score: **88/100**; blockers: **0**.

SSpec documentization score: 88/100
source: 01_unit/compiler/frontend/coverage/collection_feedback_mcdc_spec.spl
mirror: doc/06_spec/01_unit/compiler/frontend/coverage/collection_feedback_mcdc_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=70
  traceability=100 evidence=85 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/frontend/coverage/collection_feedback_mcdc_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/compiler/frontend/coverage/collection_feedback_mcdc_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 10 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
doc/06_spec/01_unit/compiler/frontend/coverage/collection_feedback_mcdc_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/compiler/frontend/coverage/collection_feedback_mcdc_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
