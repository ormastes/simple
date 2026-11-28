# expr_attr_switch_spec

> The expression attribute switch decides where three attributes of an AST

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 23 | 23 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# expr_attr_switch_spec

The expression attribute switch decides where three attributes of an AST

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/frontend/expr_attr_switch_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
The expression attribute switch decides where three attributes of an AST
expression node live: `extra` (the else-branch id of an if-expression, and a
few similar ids), `s_val` (the text of a literal or name) and `op` (the
`i_val` slot of BINARY, UNARY and COMPOUND_ASSIGN nodes). By default all three
sit in the owner arrays of the expression pool and no side store exists. A
config can move any of them into a column, array_index or sparse_hash store,
and can switch on access counters so a placement can be chosen from measured
reads and writes. Readers are compiler authors who set the config and storage
owners who add a new placement; this spec states what each config token does,
what a bad one does, what the driver latch freezes, what the counters report,
and that the fail-closed self-check keeps a broken store off.
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/compiler/frontend/expr_attr_switch_spec.spl
Set SIMPLE_NODE_ATTR (for example `extra=column,s_val=sparse_hash,op=array_index`),
SIMPLE_NODE_ATTR_SDN (a rule file) or SIMPLE_NODE_ATTR_COUNT=1 before the
compiler starts; they are read at `expr_reset`, or once by the driver latch.
## Compatibility and limitations
Interpreter lane. Pools here are built with the node constructors, never by
parsing a source file, so every scenario costs milliseconds. `array_ptr` and
`hash_ptr` are rejected: no element reference survives side-array growth or a
hash rehash in safe Simple. A store that fails its round-trip self-check is not
reachable through a real config on a healthy build; that gate is shown by
asking for a mode that has no detached store.
## Verification guidance and troubleshooting
A value that differs between direct and a store means a store accessor changed
what a node answers: compare `expr_get_int`, `expr_get_extra` and
`expr_get_str` first. A `present` count that is not the number of populated
nodes means a retire or a rebuild lost an entry.

## Scenarios

### config tokens of the expression attribute switch

#### maps each placement token to a storage mode and rejects the rest

- Supported placements map to modes 0..3
   - Expected: describe_mode(expr_attr_mode_of("direct")) equals `mode 0`
   - Expected: describe_mode(expr_attr_mode_of("column")) equals `mode 1`
   - Expected: describe_mode(expr_attr_mode_of("sparse_hash")) equals `mode 2`
   - Expected: describe_mode(expr_attr_mode_of("array_index")) equals `mode 3`
- Pointer layouts are known tokens but unsupported for node attributes
   - Expected: describe_mode(expr_attr_mode_of("array_ptr")) contains `array_ptr is unsupported`
   - Expected: describe_mode(expr_attr_mode_of("hash_ptr")) contains `hash_ptr is unsupported`
- An unknown token names the accepted ones
   - Expected: describe_mode(expr_attr_mode_of("bogus")) contains `unknown attribute storage token 'bogus'`
- Data layout tokens: soa (also empty) is 0, aos is 1, anything else fails
   - Expected: describe_mode(expr_attr_layout_mode_of("soa")) equals `mode 0`
   - Expected: describe_mode(expr_attr_layout_mode_of("")) equals `mode 0`
   - Expected: describe_mode(expr_attr_layout_mode_of("aos")) equals `mode 1`
   - Expected: describe_mode(expr_attr_layout_mode_of("rows")) contains `expected aos or soa`
- A mode converts back to its placement; a mode with no store maps to direct
   - Expected: attr_placement_token_v1(expr_attr_placement_of(1)) equals `column`
   - Expected: attr_placement_token_v1(expr_attr_placement_of(2)) equals `sparse_hash`
   - Expected: attr_placement_token_v1(expr_attr_placement_of(3)) equals `array_index`
   - Expected: attr_placement_token_v1(expr_attr_placement_of(0)) equals `direct`
   - Expected: attr_placement_token_v1(expr_attr_placement_of(99)) equals `direct`


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SWITCH-01 REQ-NODEATTR-SWITCH-01
step("Supported placements map to modes 0..3")
expect(describe_mode(expr_attr_mode_of("direct"))).to_equal("mode 0")
expect(describe_mode(expr_attr_mode_of("column"))).to_equal("mode 1")
expect(describe_mode(expr_attr_mode_of("sparse_hash"))).to_equal("mode 2")
expect(describe_mode(expr_attr_mode_of("array_index"))).to_equal("mode 3")
step("Pointer layouts are known tokens but unsupported for node attributes")
expect(describe_mode(expr_attr_mode_of("array_ptr")).contains("array_ptr is unsupported")).to_equal(true)
expect(describe_mode(expr_attr_mode_of("hash_ptr")).contains("hash_ptr is unsupported")).to_equal(true)
step("An unknown token names the accepted ones")
expect(describe_mode(expr_attr_mode_of("bogus")).contains("unknown attribute storage token 'bogus'")).to_equal(true)
step("Data layout tokens: soa (also empty) is 0, aos is 1, anything else fails")
expect(describe_mode(expr_attr_layout_mode_of("soa"))).to_equal("mode 0")
expect(describe_mode(expr_attr_layout_mode_of(""))).to_equal("mode 0")
expect(describe_mode(expr_attr_layout_mode_of("aos"))).to_equal("mode 1")
expect(describe_mode(expr_attr_layout_mode_of("rows")).contains("expected aos or soa")).to_equal(true)
step("A mode converts back to its placement; a mode with no store maps to direct")
expect(attr_placement_token_v1(expr_attr_placement_of(1))).to_equal("column")
expect(attr_placement_token_v1(expr_attr_placement_of(2))).to_equal("sparse_hash")
expect(attr_placement_token_v1(expr_attr_placement_of(3))).to_equal("array_index")
expect(attr_placement_token_v1(expr_attr_placement_of(0))).to_equal("direct")
expect(attr_placement_token_v1(expr_attr_placement_of(99))).to_equal("direct")
quiet()
```

</details>

#### reads a comma list and ignores whitespace, unknown attributes and malformed entries

- Padding, an unknown attribute, an entry without = and an entry with two = are skipped
   - Expected: describe_result(expr_attr_apply_config(spec)) equals `ok`
   - Expected: expr_attr_extra_placement() equals `column`
   - Expected: expr_attr_s_val_placement() equals `sparse_hash`
   - Expected: expr_attr_op_placement() equals `array_index`
   - Expected: expr_attr_side_layout() equals `aos`
- The later of two entries for one attribute wins
   - Expected: describe_result(expr_attr_apply_config("extra=column,extra=sparse_hash")) equals `ok`
   - Expected: expr_attr_extra_placement() equals `sparse_hash`
- Each apply replaces the previous one: an empty config is the off identity
   - Expected: describe_result(expr_attr_apply_config("")) equals `ok`
   - Expected: is_off() is true
   - Expected: expr_attr_side_layout() equals `soa`
   - Expected: expr_attr_extra_present() equals `-1)  # oracle: -1 means no store exists`
   - Expected: expr_attr_s_val_present() equals `-1)  # oracle: -1 means no store exists`
   - Expected: expr_attr_op_present() equals `-1)  # oracle: -1 means no store exists`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SWITCH-02 REQ-NODEATTR-SWITCH-02
step("Padding, an unknown attribute, an entry without = and an entry with two = are skipped")
val spec = " extra = column , s_val=sparse_hash,op=array_index,layout=aos, colour=red, junk, a=b=c "
expect(describe_result(expr_attr_apply_config(spec))).to_equal("ok")
expect(expr_attr_extra_placement()).to_equal("column")
expect(expr_attr_s_val_placement()).to_equal("sparse_hash")
expect(expr_attr_op_placement()).to_equal("array_index")
expect(expr_attr_side_layout()).to_equal("aos")
step("The later of two entries for one attribute wins")
expect(describe_result(expr_attr_apply_config("extra=column,extra=sparse_hash"))).to_equal("ok")
expect(expr_attr_extra_placement()).to_equal("sparse_hash")
step("Each apply replaces the previous one: an empty config is the off identity")
expect(describe_result(expr_attr_apply_config(""))).to_equal("ok")
expect(is_off()).to_equal(true)
expect(expr_attr_side_layout()).to_equal("soa")
expect(expr_attr_extra_present()).to_equal(-1)  # oracle: -1 means no store exists
expect(expr_attr_s_val_present()).to_equal(-1)  # oracle: -1 means no store exists
expect(expr_attr_op_present()).to_equal(-1)  # oracle: -1 means no store exists
quiet()
```

</details>

#### turns every attribute off when any token is bad or unsupported

- Valid entries before the bad one, then {bad}
   - Expected: describe_result(expr_attr_apply_config("extra=column,s_val=sparse_hash,layout=aos," + bad)) != "ok" is true
   - Expected: is_off() is true
   - Expected: expr_attr_side_layout() equals `soa`
   - Expected: expr_attr_extra_present() equals `-1)  # oracle: -1 means no store exists`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SWITCH-03 REQ-NODEATTR-SWITCH-03
for bad in ["op=array_ptr", "s_val=hash_ptr", "extra=bogus", "layout=rows"]:
    step("Valid entries before the bad one, then {bad}")
    expect(describe_result(expr_attr_apply_config("extra=column,s_val=sparse_hash,layout=aos," + bad)) != "ok").to_equal(true)
    expect(is_off()).to_equal(true)
    expect(expr_attr_side_layout()).to_equal("soa")
    expect(expr_attr_extra_present()).to_equal(-1)  # oracle: -1 means no store exists
quiet()
```

</details>

### fail-closed store self-check

#### keeps a requested mode only when its store round-trips wide, small, negative and zero values

- Direct needs no store, so it is always kept
   - Expected: expr_attr_checked_mode(0, false) equals `0)  # oracle: 0 is direct, the fallback mode`
   - Expected: expr_attr_checked_mode(0, true) equals `0)  # oracle: 0 is direct, the fallback mode`
- Every real placement passes for both the i64 and the text store
   - Expected: expr_attr_checked_mode(mode, false) equals `mode`
   - Expected: expr_attr_checked_mode(mode, true) equals `mode`
   - Expected: expr_attr_i64_round_trips(expr_attr_placement_of(mode)) is true
   - Expected: expr_attr_text_round_trips(expr_attr_placement_of(mode)) is true
- Mode 99 has no detached store: the gate falls back to direct (0) with one diagnostic line
   - Expected: expr_attr_checked_mode(99, false) equals `0)  # oracle: 0 is direct, the fallback mode`
   - Expected: expr_attr_checked_mode(99, true) equals `0)  # oracle: 0 is direct, the fallback mode`
   - Expected: expr_attr_i64_round_trips(AttrPlacementV1.Embedded) is false
   - Expected: expr_attr_text_round_trips(AttrPlacementV1.Embedded) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SWITCH-04 REQ-NODEATTR-SWITCH-04
step("Direct needs no store, so it is always kept")
expect(expr_attr_checked_mode(0, false)).to_equal(0)  # oracle: 0 is direct, the fallback mode
expect(expr_attr_checked_mode(0, true)).to_equal(0)  # oracle: 0 is direct, the fallback mode
step("Every real placement passes for both the i64 and the text store")
for mode in [1, 2, 3]:
    expect(expr_attr_checked_mode(mode, false)).to_equal(mode)
    expect(expr_attr_checked_mode(mode, true)).to_equal(mode)
    expect(expr_attr_i64_round_trips(expr_attr_placement_of(mode))).to_equal(true)
    expect(expr_attr_text_round_trips(expr_attr_placement_of(mode))).to_equal(true)
step("Mode 99 has no detached store: the gate falls back to direct (0) with one diagnostic line")
expect(expr_attr_checked_mode(99, false)).to_equal(0)  # oracle: 0 is direct, the fallback mode
expect(expr_attr_checked_mode(99, true)).to_equal(0)  # oracle: 0 is direct, the fallback mode
expect(expr_attr_i64_round_trips(AttrPlacementV1.Embedded)).to_equal(false)
expect(expr_attr_text_round_trips(AttrPlacementV1.Embedded)).to_equal(false)
```

</details>

#### answers a slot check true only for the stored value

- Right value true, wrong value false, absent node false
   - Expected: expr_attr_i64_slot_is(store, 4, 12) is true
   - Expected: expr_attr_i64_slot_is(store, 4, 13) is false
   - Expected: expr_attr_i64_slot_is(store, 5, 0) is false
- The held count is how many probe nodes read back their own value
   - Expected: expr_attr_i64_slots_held(store, [4, 5], [12, 0]) equals `1)  # oracle: node 4 matches, node 5 was never stored`
   - Expected: expr_attr_i64_slots_held(store, [4], [13]) equals `0)  # oracle: the one probe holds 12, not 13`
   - Expected: e equals `a column store builds`
- A text slot must hold the value and the store must hold the expected number of entries
   - Expected: expr_attr_text_slot_is(store, 3, "kept", 1) is true
   - Expected: expr_attr_text_slot_is(store, 3, "lost", 1) is false
   - Expected: expr_attr_text_slot_is(store, 3, "kept", 2) is false
   - Expected: expr_attr_text_slot_is(store, 9, "kept", 1) is false
   - Expected: e equals `a sparse hash store builds`


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SWITCH-04 REQ-NODEATTR-SWITCH-04
match attr_store_detached_v1<i64>("spec_probe", AttrPlacementV1.Column):
    case Ok(s):
        var store = s
        val _set = store.set(4, 12)
        step("Right value true, wrong value false, absent node false")
        expect(expr_attr_i64_slot_is(store, 4, 12)).to_equal(true)
        expect(expr_attr_i64_slot_is(store, 4, 13)).to_equal(false)
        expect(expr_attr_i64_slot_is(store, 5, 0)).to_equal(false)
        step("The held count is how many probe nodes read back their own value")
        expect(expr_attr_i64_slots_held(store, [4, 5], [12, 0])).to_equal(1)  # oracle: node 4 matches, node 5 was never stored
        expect(expr_attr_i64_slots_held(store, [4], [13])).to_equal(0)  # oracle: the one probe holds 12, not 13
    case Err(e):
        expect(e).to_equal("a column store builds")
match attr_store_detached_v1<text>("spec_probe", AttrPlacementV1.SparseHash):
    case Ok(s):
        var store = s
        val _set = store.set(3, "kept")
        step("A text slot must hold the value and the store must hold the expected number of entries")
        expect(expr_attr_text_slot_is(store, 3, "kept", 1)).to_equal(true)
        expect(expr_attr_text_slot_is(store, 3, "lost", 1)).to_equal(false)
        expect(expr_attr_text_slot_is(store, 3, "kept", 2)).to_equal(false)
        expect(expr_attr_text_slot_is(store, 9, "kept", 1)).to_equal(false)
    case Err(e):
        expect(e).to_equal("a sparse hash store builds")
```

</details>

#### fails the self-check when any one observation is wrong

- All five probe values read back, five entries counted, the retire worked and the entry is gone
   - Expected: expr_attr_round_trip_ok(5, 5, 5, true, true) is true
- A lost value, a wrong count, a refused retire or a surviving entry each fail it
   - Expected: expr_attr_round_trip_ok(4, 5, 5, true, true) is false
   - Expected: expr_attr_round_trip_ok(5, 5, 6, true, true) is false
   - Expected: expr_attr_round_trip_ok(5, 5, 5, false, true) is false
   - Expected: expr_attr_round_trip_ok(5, 5, 5, true, false) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SWITCH-04 REQ-NODEATTR-SWITCH-04
step("All five probe values read back, five entries counted, the retire worked and the entry is gone")
expect(expr_attr_round_trip_ok(5, 5, 5, true, true)).to_equal(true)
step("A lost value, a wrong count, a refused retire or a surviving entry each fail it")
expect(expr_attr_round_trip_ok(4, 5, 5, true, true)).to_equal(false)
expect(expr_attr_round_trip_ok(5, 5, 6, true, true)).to_equal(false)
expect(expr_attr_round_trip_ok(5, 5, 5, false, true)).to_equal(false)
expect(expr_attr_round_trip_ok(5, 5, 5, true, false)).to_equal(false)
```

</details>

#### repairs a module array a native build left unset or sized wrongly

- A slot array of the wrong width is replaced by zero slots of the right width
   - Expected: expr_attr_slots_ready([7], 3) equals `[0, 0, 0]`
- A slot array of the right width is kept as is
   - Expected: expr_attr_slots_ready([7], 1) equals `[7]`
- An unset (nil) array reads as the zero slots; an unset latch reads as empty
   - Expected: expr_attr_slots_ready(unset_slots, 2) equals `[0, 0]`
   - Expected: expr_attr_texts_ready(unset_texts).len() equals `0)  # oracle: unset latch reads as empty`
   - Expected: expr_attr_texts_ready(["a", "b"]) equals `["a", "b"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SWITCH-05 REQ-NODEATTR-SWITCH-05
step("A slot array of the wrong width is replaced by zero slots of the right width")
expect(expr_attr_slots_ready([7], 3)).to_equal([0, 0, 0])
step("A slot array of the right width is kept as is")
expect(expr_attr_slots_ready([7], 1)).to_equal([7])
step("An unset (nil) array reads as the zero slots; an unset latch reads as empty")
unsafe:
    val unset_slots: [i64] = nil
    expect(expr_attr_slots_ready(unset_slots, 2)).to_equal([0, 0])
    val unset_texts: [text] = nil
    expect(expr_attr_texts_ready(unset_texts).len()).to_equal(0)  # oracle: unset latch reads as empty
expect(expr_attr_texts_ready(["a", "b"])).to_equal(["a", "b"])
```

</details>

### SDN rule rows select the placement

#### places attributes from site and type rules and lets the override win

- No rules and an empty override is the off identity
   - Expected: describe_result(expr_attr_apply_sdn("", "cfg.sdn", "")) equals `ok`
   - Expected: is_off() is true
- A site rule places one attribute
   - Expected: describe_result(expr_attr_apply_sdn(one, "cfg.sdn", "")) equals `ok`
   - Expected: expr_attr_extra_placement() equals `sparse_hash`
   - Expected: expr_attr_s_val_placement() equals `direct`
- A type rule on compiler.ast.Expr places all three
   - Expected: describe_result(expr_attr_apply_sdn(typed, "cfg.sdn", "")) equals `ok`
   - Expected: expr_attr_extra_placement() equals `column`
   - Expected: expr_attr_s_val_placement() equals `column`
   - Expected: expr_attr_op_placement() equals `column`
- The override text is applied after the rules, so it wins
   - Expected: describe_result(expr_attr_apply_sdn(typed, "cfg.sdn", "extra=direct,op=array_index")) equals `ok`
   - Expected: expr_attr_extra_placement() equals `direct`
   - Expected: expr_attr_s_val_placement() equals `column`
   - Expected: expr_attr_op_placement() equals `array_index`


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SDN-01 REQ-NODEATTR-SDN-01 NODEATTR-SWITCH-06 REQ-NODEATTR-SWITCH-06
step("No rules and an empty override is the off identity")
expect(describe_result(expr_attr_apply_sdn("", "cfg.sdn", ""))).to_equal("ok")
expect(is_off()).to_equal(true)
step("A site rule places one attribute")
val one = rules_text(site_rule("extra_hash", "extra", "sparse_hash"))
expect(describe_result(expr_attr_apply_sdn(one, "cfg.sdn", ""))).to_equal("ok")
expect(expr_attr_extra_placement()).to_equal("sparse_hash")
expect(expr_attr_s_val_placement()).to_equal("direct")
step("A type rule on compiler.ast.Expr places all three")
val typed = rules_text("        whole_expr:\n            type: \"compiler.ast.Expr\"\n            layout: \"column\"\n            pin: false\n")
expect(describe_result(expr_attr_apply_sdn(typed, "cfg.sdn", ""))).to_equal("ok")
expect(expr_attr_extra_placement()).to_equal("column")
expect(expr_attr_s_val_placement()).to_equal("column")
expect(expr_attr_op_placement()).to_equal("column")
step("The override text is applied after the rules, so it wins")
expect(describe_result(expr_attr_apply_sdn(typed, "cfg.sdn", "extra=direct,op=array_index"))).to_equal("ok")
expect(expr_attr_extra_placement()).to_equal("direct")
expect(expr_attr_s_val_placement()).to_equal("column")
expect(expr_attr_op_placement()).to_equal("array_index")
quiet()
```

</details>

#### reports a conflicting, malformed, incomplete or unknown rule and stays off

- Start from a working placement so that 'stays off' is observable
   - Expected: describe_result(expr_attr_apply_config("extra=column")) equals `ok`
- Two rules for one site that disagree
   - Expected: describe_result(expr_attr_apply_sdn(conflict, "cfg.sdn", "")) contains `conflicts with`
   - Expected: is_off() is true
- Text that is not SDN
   - Expected: describe_result(expr_attr_apply_sdn("%%% not sdn: [[[\n  : :\n", "cfg.sdn", "")) contains `SDN parse error`
   - Expected: is_off() is true
- A rule that names no site, type, module or project
   - Expected: describe_result(expr_attr_apply_sdn(no_target, "cfg.sdn", "")) contains `needs exactly one of site`
   - Expected: is_off() is true
- A rule whose layout is not a placement token
   - Expected: describe_result(expr_attr_apply_sdn(bad_layout, "cfg.sdn", "")) contains `unknown attribute storage token 'bogus'`
   - Expected: is_off() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SDN-03 REQ-NODEATTR-SDN-03 NODEATTR-SWITCH-06 REQ-NODEATTR-SWITCH-06
val conflict = rules_text(site_rule("a", "extra", "column") + site_rule("b", "extra", "sparse_hash"))
val no_target = rules_text("        lonely:\n            layout: \"column\"\n            pin: false\n")
val bad_layout = rules_text(site_rule("bogus_rule", "extra", "bogus"))
step("Start from a working placement so that 'stays off' is observable")
expect(describe_result(expr_attr_apply_config("extra=column"))).to_equal("ok")
step("Two rules for one site that disagree")
expect(describe_result(expr_attr_apply_sdn(conflict, "cfg.sdn", "")).contains("conflicts with")).to_equal(true)
expect(is_off()).to_equal(true)
step("Text that is not SDN")
expect(describe_result(expr_attr_apply_sdn("%%% not sdn: [[[\n  : :\n", "cfg.sdn", "")).contains("SDN parse error")).to_equal(true)
expect(is_off()).to_equal(true)
step("A rule that names no site, type, module or project")
expect(describe_result(expr_attr_apply_sdn(no_target, "cfg.sdn", "")).contains("needs exactly one of site")).to_equal(true)
expect(is_off()).to_equal(true)
step("A rule whose layout is not a placement token")
expect(describe_result(expr_attr_apply_sdn(bad_layout, "cfg.sdn", "")).contains("unknown attribute storage token 'bogus'")).to_equal(true)
expect(is_off()).to_equal(true)
quiet()
```

</details>

### environment and driver latch

#### re-reads SIMPLE_NODE_ATTR at every expr_reset until the driver latches it

- Each reset applies the current env
   - Expected: expr_attr_extra_placement() equals `column`
   - Expected: expr_attr_extra_placement() equals `sparse_hash`
   - Expected: expr_attr_s_val_placement() equals `column`
   - Expected: is_off() is true
- An unlatched setting reads the env directly; unset reads as empty
   - Expected: expr_attr_setting(0, ATTR_ENV) equals `op=column`
   - Expected: expr_attr_setting(0, ATTR_ENV) equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-APPLY-03 REQ-NODEATTR-APPLY-03 NODEATTR-SWITCH-07 REQ-NODEATTR-SWITCH-07
step("Each reset applies the current env")
env_set(ATTR_ENV, "extra=column")
expr_reset()
expect(expr_attr_extra_placement()).to_equal("column")
env_set(ATTR_ENV, "extra=sparse_hash,s_val=column")
expr_reset()
expect(expr_attr_extra_placement()).to_equal("sparse_hash")
expect(expr_attr_s_val_placement()).to_equal("column")
env_set(ATTR_ENV, "")
expr_reset()
expect(is_off()).to_equal(true)
step("An unlatched setting reads the env directly; unset reads as empty")
env_set(ATTR_ENV, "op=column")
expect(expr_attr_setting(0, ATTR_ENV)).to_equal("op=column")
env_set(ATTR_ENV, "")
expect(expr_attr_setting(0, ATTR_ENV)).to_equal("")
quiet()
```

</details>

#### reads the rule file named by SIMPLE_NODE_ATTR_SDN and reports one it cannot read

- A readable rule file selects the placement; the env override still wins
   - Expected: file_write(RULE_PATH, rules_text(site_rule("sval_col", "s_val", "column"))) is true
   - Expected: expr_attr_s_val_placement() equals `column`
   - Expected: expr_attr_s_val_placement() equals `sparse_hash`
- A missing file is an error naming the path and leaves everything direct
   - Expected: describe_result(r) contains `SIMPLE_NODE_ATTR_SDN file not readable: build/expr_attr_switch_spec_missing.sdn`
   - Expected: is_off() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SDN-01 REQ-NODEATTR-SDN-01 NODEATTR-SWITCH-07 REQ-NODEATTR-SWITCH-07
step("A readable rule file selects the placement; the env override still wins")
expect(file_write(RULE_PATH, rules_text(site_rule("sval_col", "s_val", "column")))).to_equal(true)
env_set(SDN_ENV, RULE_PATH)
expr_reset()
expect(expr_attr_s_val_placement()).to_equal("column")
env_set(ATTR_ENV, "s_val=sparse_hash")
expr_reset()
expect(expr_attr_s_val_placement()).to_equal("sparse_hash")
env_set(ATTR_ENV, "")
step("A missing file is an error naming the path and leaves everything direct")
env_set(SDN_ENV, "build/expr_attr_switch_spec_missing.sdn")
val r = expr_attr_apply_env()
expect(describe_result(r).contains("SIMPLE_NODE_ATTR_SDN file not readable: build/expr_attr_switch_spec_missing.sdn")).to_equal(true)
expect(is_off()).to_equal(true)
quiet()
```

</details>

#### latches the first config for the process and drops a rejected one

- The first latch captures and applies the env
   - Expected: describe_result(expr_attr_driver_latch()) equals `ok`
   - Expected: expr_attr_op_placement() equals `sparse_hash`
- A later latch call is a no-op and expr_reset reuses the captured value
   - Expected: describe_result(expr_attr_driver_latch()) equals `ok`
   - Expected: expr_attr_op_placement() equals `sparse_hash`
   - Expected: expr_attr_setting(0, ATTR_ENV) equals `op=sparse_hash`
- Clearing the latch makes expr_reset read the env again
   - Expected: expr_attr_op_placement() equals `column`
- A rejected config is reported once and the latched value becomes empty (direct)
   - Expected: describe_result(expr_attr_driver_latch()) contains `unknown attribute storage token`
   - Expected: is_off() is true
   - Expected: expr_attr_extra_placement() equals `direct`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SWITCH-08 REQ-NODEATTR-SWITCH-08
step("The first latch captures and applies the env")
env_set(ATTR_ENV, "op=sparse_hash")
expect(describe_result(expr_attr_driver_latch())).to_equal("ok")
expect(expr_attr_op_placement()).to_equal("sparse_hash")
step("A later latch call is a no-op and expr_reset reuses the captured value")
env_set(ATTR_ENV, "op=column")
expect(describe_result(expr_attr_driver_latch())).to_equal("ok")
expr_reset()
expect(expr_attr_op_placement()).to_equal("sparse_hash")
expect(expr_attr_setting(0, ATTR_ENV)).to_equal("op=sparse_hash")
step("Clearing the latch makes expr_reset read the env again")
expr_attr_latch_clear()
expr_reset()
expect(expr_attr_op_placement()).to_equal("column")
step("A rejected config is reported once and the latched value becomes empty (direct)")
expr_attr_latch_clear()
env_set(ATTR_ENV, "extra=bogus")
expect(describe_result(expr_attr_driver_latch()).contains("unknown attribute storage token")).to_equal(true)
expect(is_off()).to_equal(true)
env_set(ATTR_ENV, "extra=column")
expr_reset()
expect(expr_attr_extra_placement()).to_equal("direct")
quiet()
```

</details>

### access counters

#### reports nothing while counting is off

- Counting is off after the reset to the identity
   - Expected: expr_attr_access_counts("extra") equals `[-1, -1]`
   - Expected: expr_attr_access_counts("s_val") equals `[-1, -1]`
   - Expected: expr_attr_access_counts("op") equals `[-1, -1]`
   - Expected: expr_attr_access_summary() equals ``
   - Expected: expr_get_int(ids[2]) equals `3)  # oracle: i_val as built or last written`
   - Expected: expr_attr_access_counts("op") equals `[-1, -1]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SWITCH-09 REQ-NODEATTR-SWITCH-09
step("Counting is off after the reset to the identity")
quiet()
val ids = build_pool()
expect(expr_attr_access_counts("extra")).to_equal([-1, -1])
expect(expr_attr_access_counts("s_val")).to_equal([-1, -1])
expect(expr_attr_access_counts("op")).to_equal([-1, -1])
expect(expr_attr_access_summary()).to_equal("")
expect(expr_get_int(ids[2])).to_equal(3)  # oracle: i_val as built or last written
expect(expr_attr_access_counts("op")).to_equal([-1, -1])
```

</details>

#### counts reads and writes per attribute and restarts the counts when switched on

- Switching counting on zeroes every slot
   - Expected: expr_attr_access_counts("extra") equals `[0, 0]`
   - Expected: expr_attr_access_counts("s_val") equals `[0, 0]`
   - Expected: expr_attr_access_counts("op") equals `[0, 0]`
- One read and one write of each stored attribute move its counter by exactly one
   - Expected: expr_get_extra(ids[5]) equals `37)  # oracle: 37 is the else-branch id given to expr_if_expr`
   - Expected: expr_get_str(ids[1]) equals `hi`
   - Expected: expr_get_int(ids[2]) equals `3)  # oracle: i_val as built or last written`
   - Expected: extra1[0] - extra0[0] equals `1)  # oracle: one access since the snapshot`
   - Expected: extra1[1] - extra0[1] equals `1)  # oracle: one access since the snapshot`
   - Expected: sval1[0] - sval0[0] equals `1)  # oracle: one access since the snapshot`
   - Expected: sval1[1] - sval0[1] equals `1)  # oracle: one access since the snapshot`
   - Expected: op1[0] - op0[0] equals `1)  # oracle: one access since the snapshot`
   - Expected: op1[1] - op0[1] equals `1)  # oracle: one access since the snapshot`
- op counts only op-family nodes: an int literal's i_val is not an operator
   - Expected: expr_get_int(ids[0]) equals `5)  # oracle: i_val as built or last written`
   - Expected: expr_attr_access_counts("op")[0] equals `op1[0]`
   - Expected: expr_attr_access_counts("op")[1] equals `op1[1]`
- The summary is one line naming all three attributes
   - Expected: line.starts_with("node-attr access: extra reads=") is true
   - Expected: line contains `; s_val reads=`
   - Expected: line contains `; op reads=`
- A reset while counting stays on keeps the cumulative counts
   - Expected: expr_attr_access_counts("extra") equals `extra1`
- Switching off reports -1 again; switching on again restarts from zero
   - Expected: expr_attr_access_counts("extra") equals `[-1, -1]`
   - Expected: expr_attr_access_counts("extra") equals `[0, 0]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 48 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SWITCH-09 REQ-NODEATTR-SWITCH-09
env_set(COUNT_ENV, "1")
begin("extra=column,s_val=column,op=column")
step("Switching counting on zeroes every slot")
expect(expr_attr_access_counts("extra")).to_equal([0, 0])
expect(expr_attr_access_counts("s_val")).to_equal([0, 0])
expect(expr_attr_access_counts("op")).to_equal([0, 0])
val ids = build_pool()
val extra0 = expr_attr_access_counts("extra")
val sval0 = expr_attr_access_counts("s_val")
val op0 = expr_attr_access_counts("op")
step("One read and one write of each stored attribute move its counter by exactly one")
expect(expr_get_extra(ids[5])).to_equal(37)  # oracle: 37 is the else-branch id given to expr_if_expr
expr_owner_extra_set(ids[5], 41)
expect(expr_get_str(ids[1])).to_equal("hi")
expr_owner_str_set(ids[1], "ho")
expect(expr_get_int(ids[2])).to_equal(3)  # oracle: i_val as built or last written
expr_owner_int_set(ids[2], 6)
val extra1 = expr_attr_access_counts("extra")
val sval1 = expr_attr_access_counts("s_val")
val op1 = expr_attr_access_counts("op")
expect(extra1[0] - extra0[0]).to_equal(1)  # oracle: one access since the snapshot
expect(extra1[1] - extra0[1]).to_equal(1)  # oracle: one access since the snapshot
expect(sval1[0] - sval0[0]).to_equal(1)  # oracle: one access since the snapshot
expect(sval1[1] - sval0[1]).to_equal(1)  # oracle: one access since the snapshot
expect(op1[0] - op0[0]).to_equal(1)  # oracle: one access since the snapshot
expect(op1[1] - op0[1]).to_equal(1)  # oracle: one access since the snapshot
step("op counts only op-family nodes: an int literal's i_val is not an operator")
expect(expr_get_int(ids[0])).to_equal(5)  # oracle: i_val as built or last written
expr_owner_int_set(ids[0], 8)
expect(expr_attr_access_counts("op")[0]).to_equal(op1[0])
expect(expr_attr_access_counts("op")[1]).to_equal(op1[1])
step("The summary is one line naming all three attributes")
val line = expr_attr_access_summary()
expect(line.starts_with("node-attr access: extra reads=")).to_equal(true)
expect(line.contains("; s_val reads=")).to_equal(true)
expect(line.contains("; op reads=")).to_equal(true)
step("A reset while counting stays on keeps the cumulative counts")
expr_reset()
expect(expr_attr_access_counts("extra")).to_equal(extra1)
step("Switching off reports -1 again; switching on again restarts from zero")
env_set(COUNT_ENV, "")
expr_reset()
expect(expr_attr_access_counts("extra")).to_equal([-1, -1])
env_set(COUNT_ENV, "1")
expr_reset()
expect(expr_attr_access_counts("extra")).to_equal([0, 0])
quiet()
```

</details>

#### counts op accesses even when op stays in the array

- Counting alone turns on the routed i_val path
   - Expected: expr_attr_int_routed() is true
   - Expected: expr_get_int(ids[3]) equals `4)  # oracle: i_val as built or last written`
   - Expected: expr_get_int(ids[0]) equals `5)  # oracle: i_val as built or last written`
- Only the unary read and the compound-assign write are op accesses
   - Expected: after[0] - before[0] equals `1)  # oracle: one access since the snapshot`
   - Expected: after[1] - before[1] equals `1)  # oracle: one access since the snapshot`
   - Expected: expr_owner_int(ids[4]) equals `9)  # oracle: i_val as built or last written`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SWITCH-09 REQ-NODEATTR-SWITCH-09
env_set(COUNT_ENV, "1")
begin("")
expect(expr_attr_op_on()).to_equal(false)
step("Counting alone turns on the routed i_val path")
expect(expr_attr_int_routed()).to_equal(true)
val ids = build_pool()
val before = expr_attr_access_counts("op")
expect(expr_get_int(ids[3])).to_equal(4)  # oracle: i_val as built or last written
expect(expr_get_int(ids[0])).to_equal(5)  # oracle: i_val as built or last written
expr_owner_int_set(ids[4], 9)
expr_owner_int_set(ids[0], 6)
val after = expr_attr_access_counts("op")
step("Only the unary read and the compound-assign write are op accesses")
expect(after[0] - before[0]).to_equal(1)  # oracle: one access since the snapshot
expect(after[1] - before[1]).to_equal(1)  # oracle: one access since the snapshot
expect(expr_owner_int(ids[4])).to_equal(9)  # oracle: i_val as built or last written
quiet()
```

</details>

### expression pool seam

#### builds no store and answers from the owner arrays when the switch is off

- -1 means no store exists, as opposed to an empty store
   - Expected: expr_attr_extra_present() equals `-1)  # oracle: -1 means no store exists`
   - Expected: expr_attr_s_val_present() equals `-1)  # oracle: -1 means no store exists`
   - Expected: expr_attr_op_present() equals `-1)  # oracle: -1 means no store exists`
- A rebuild with the switch off tells the caller to install the dense array itself
   - Expected: expr_attr_extra_rebuild([-1, 4]) is false
   - Expected: expr_attr_s_val_rebuild(["", "a"]) is false
   - Expected: expr_attr_op_rebuild_begin() is false
   - Expected: expr_owner_int(ids[2]) equals `3)  # oracle: i_val as built or last written`
   - Expected: expr_get_int(ids[0]) equals `6)  # oracle: i_val as built or last written`
   - Expected: expr_get_tag(ids[2]) equals `TAG_CALL`
   - Expected: expr_get_int(ids[2]) equals `3)  # oracle: i_val as built or last written`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-APPLY-01 REQ-NODEATTR-APPLY-01 NODEATTR-SWITCH-10 REQ-NODEATTR-SWITCH-10
quiet()
val ids = build_pool()
expect_pool_values(ids)
expect(is_off()).to_equal(true)
expect(expr_attr_extra_on()).to_equal(false)
expect(expr_attr_s_val_on()).to_equal(false)
expect(expr_attr_op_on()).to_equal(false)
expect(expr_attr_int_routed()).to_equal(false)
step("-1 means no store exists, as opposed to an empty store")
expect(expr_attr_extra_present()).to_equal(-1)  # oracle: -1 means no store exists
expect(expr_attr_s_val_present()).to_equal(-1)  # oracle: -1 means no store exists
expect(expr_attr_op_present()).to_equal(-1)  # oracle: -1 means no store exists
step("A rebuild with the switch off tells the caller to install the dense array itself")
expect(expr_attr_extra_rebuild([-1, 4])).to_equal(false)
expect(expr_attr_s_val_rebuild(["", "a"])).to_equal(false)
expect(expr_attr_op_rebuild_begin()).to_equal(false)
expect(expr_owner_int(ids[2])).to_equal(3)  # oracle: i_val as built or last written
expr_owner_int_set(ids[0], 6)
expect(expr_get_int(ids[0])).to_equal(6)  # oracle: i_val as built or last written
expr_owner_tag_set(ids[2], TAG_CALL)
expect(expr_get_tag(ids[2])).to_equal(TAG_CALL)
expect(expr_get_int(ids[2])).to_equal(3)  # oracle: i_val as built or last written
quiet()
```

</details>

#### answers the same values from every placement and counts only populated nodes

- All three attributes on {placement}
   - Expected: expr_attr_extra_placement() equals `placement`
   - Expected: expr_attr_extra_on() is true
   - Expected: expr_attr_s_val_on() is true
   - Expected: expr_attr_op_on() is true
   - Expected: expr_attr_int_routed() is true
   - Expected: expr_attr_extra_present() equals `1)  # oracle: nodes populated so far, see build_pool`
   - Expected: expr_attr_s_val_present() equals `1)  # oracle: nodes populated so far, see build_pool`
   - Expected: expr_attr_op_present() equals `3)  # oracle: nodes populated so far, see build_pool`
- Writing the absent value (-1 or empty text) retires the entry; any other value stores it
   - Expected: expr_attr_s_val_present() equals `0)  # oracle: nodes populated so far, see build_pool`
   - Expected: expr_get_str(ids[1]) equals ``
   - Expected: expr_attr_s_val_present() equals `1)  # oracle: nodes populated so far, see build_pool`
   - Expected: expr_get_str(ids[1]) equals `again`
   - Expected: expr_attr_extra_present() equals `0)  # oracle: nodes populated so far, see build_pool`
   - Expected: expr_get_extra(ids[5]) equals `-1)  # oracle: -1 is the absent extra`
   - Expected: expr_attr_extra_present() equals `1)  # oracle: nodes populated so far, see build_pool`
   - Expected: expr_get_extra(ids[5]) equals `99)  # oracle: 99 is the value just written`
- op writes follow the node: an op node goes to the store, an int literal stays in the array
   - Expected: expr_get_int(ids[2]) equals `11)  # oracle: i_val as built or last written`
   - Expected: expr_get_int(ids[0]) equals `6)  # oracle: i_val as built or last written`
   - Expected: expr_attr_op_present() equals `3)  # oracle: nodes populated so far, see build_pool`


<details>
<summary>Executable SSpec</summary>

Runnable source: 36 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-APPLY-02 REQ-NODEATTR-APPLY-02 NODEATTR-SWITCH-10 REQ-NODEATTR-SWITCH-10
for placement in ["column", "sparse_hash", "array_index"]:
    step("All three attributes on {placement}")
    begin("extra=" + placement + ",s_val=" + placement + ",op=" + placement)
    val ids = build_pool()
    expect(expr_attr_extra_placement()).to_equal(placement)
    expect(expr_attr_extra_on()).to_equal(true)
    expect(expr_attr_s_val_on()).to_equal(true)
    expect(expr_attr_op_on()).to_equal(true)
    expect(expr_attr_int_routed()).to_equal(true)
    expect_pool_values(ids)
    # One populated entry each for extra (the if-expr) and s_val ("hi");
    # three for op: the binary, unary and compound-assign nodes.
    expect(expr_attr_extra_present()).to_equal(1)  # oracle: nodes populated so far, see build_pool
    expect(expr_attr_s_val_present()).to_equal(1)  # oracle: nodes populated so far, see build_pool
    expect(expr_attr_op_present()).to_equal(3)  # oracle: nodes populated so far, see build_pool
    step("Writing the absent value (-1 or empty text) retires the entry; any other value stores it")
    expr_owner_str_set(ids[1], "")
    expect(expr_attr_s_val_present()).to_equal(0)  # oracle: nodes populated so far, see build_pool
    expect(expr_get_str(ids[1])).to_equal("")
    expr_owner_str_set(ids[1], "again")
    expect(expr_attr_s_val_present()).to_equal(1)  # oracle: nodes populated so far, see build_pool
    expect(expr_get_str(ids[1])).to_equal("again")
    expr_owner_extra_set(ids[5], -1)
    expect(expr_attr_extra_present()).to_equal(0)  # oracle: nodes populated so far, see build_pool
    expect(expr_get_extra(ids[5])).to_equal(-1)  # oracle: -1 is the absent extra
    expr_owner_extra_set(ids[5], 99)
    expect(expr_attr_extra_present()).to_equal(1)  # oracle: nodes populated so far, see build_pool
    expect(expr_get_extra(ids[5])).to_equal(99)  # oracle: 99 is the value just written
    step("op writes follow the node: an op node goes to the store, an int literal stays in the array")
    expr_owner_int_set(ids[2], 11)
    expr_owner_int_set(ids[0], 6)
    expect(expr_get_int(ids[2])).to_equal(11)  # oracle: i_val as built or last written
    expect(expr_get_int(ids[0])).to_equal(6)  # oracle: i_val as built or last written
    expect(expr_attr_op_present()).to_equal(3)  # oracle: nodes populated so far, see build_pool
quiet()
```

</details>

#### keeps an attribute in its owner array while another one is stored

- Only {config} leaves the arrays; the other attributes answer as when everything is off
- Writes to a direct attribute and a tag change still land in the arrays
   - Expected: expr_get_int(ids[0]) equals `6)  # oracle: the value just written to a literal node`
   - Expected: expr_get_int(ids[3]) equals `4)  # oracle: the unary node keeps its i_val across the tag change`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SWITCH-10 REQ-NODEATTR-SWITCH-10
for config in ["s_val=column", "extra=sparse_hash", "op=array_index"]:
    step("Only {config} leaves the arrays; the other attributes answer as when everything is off")
    begin(config)
    val ids = build_pool()
    expect_pool_values(ids)
    step("Writes to a direct attribute and a tag change still land in the arrays")
    expr_owner_int_set(ids[0], 6)
    expect(expr_get_int(ids[0])).to_equal(6)  # oracle: the value just written to a literal node
    expr_owner_int_set(ids[0], 5)
    expr_owner_tag_set(ids[3], TAG_BOOL_LIT)
    expect(expr_get_int(ids[3])).to_equal(4)  # oracle: the unary node keeps its i_val across the tag change
    expect_pool_values(ids)
quiet()
```

</details>

#### reads an entry that was never stored as the attribute's absent value

- Absent: -1 for extra, empty text for s_val, 0 for op
   - Expected: expr_attr_extra_read(9999) equals `-1)  # oracle: -1 is the absent extra`
   - Expected: expr_attr_s_val_read(9999) equals ``
   - Expected: expr_attr_op_read(9999) equals `0)  # oracle: value stored for that id, or the attribute absent value`
- The raw store writers and the op retire are visible in the present counts
   - Expected: expr_attr_extra_read(7) equals `8)  # oracle: value stored for that id, or the attribute absent value`
   - Expected: expr_attr_s_val_read(7) equals `x`
   - Expected: expr_attr_op_read(7) equals `3)  # oracle: value stored for that id, or the attribute absent value`
   - Expected: expr_attr_extra_present() equals `1)  # oracle: nodes populated so far, see build_pool`
   - Expected: expr_attr_s_val_present() equals `1)  # oracle: nodes populated so far, see build_pool`
   - Expected: expr_attr_op_present() equals `1)  # oracle: nodes populated so far, see build_pool`
   - Expected: expr_attr_extra_present() equals `0)  # oracle: nodes populated so far, see build_pool`
   - Expected: expr_attr_s_val_present() equals `0)  # oracle: nodes populated so far, see build_pool`
   - Expected: expr_attr_op_present() equals `0)  # oracle: nodes populated so far, see build_pool`


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SWITCH-10 REQ-NODEATTR-SWITCH-10
begin("extra=column,s_val=column,op=column")
step("Absent: -1 for extra, empty text for s_val, 0 for op")
expect(expr_attr_extra_read(9999)).to_equal(-1)  # oracle: -1 is the absent extra
expect(expr_attr_s_val_read(9999)).to_equal("")
expect(expr_attr_op_read(9999)).to_equal(0)  # oracle: value stored for that id, or the attribute absent value
step("The raw store writers and the op retire are visible in the present counts")
expr_attr_extra_write(7, 8)
expr_attr_s_val_write(7, "x")
expr_attr_op_write(7, 3)
expect(expr_attr_extra_read(7)).to_equal(8)  # oracle: value stored for that id, or the attribute absent value
expect(expr_attr_s_val_read(7)).to_equal("x")
expect(expr_attr_op_read(7)).to_equal(3)  # oracle: value stored for that id, or the attribute absent value
expect(expr_attr_extra_present()).to_equal(1)  # oracle: nodes populated so far, see build_pool
expect(expr_attr_s_val_present()).to_equal(1)  # oracle: nodes populated so far, see build_pool
expect(expr_attr_op_present()).to_equal(1)  # oracle: nodes populated so far, see build_pool
expr_attr_extra_write(7, -1)
expr_attr_s_val_write(7, "")
expr_attr_op_retire(7)
expect(expr_attr_extra_present()).to_equal(0)  # oracle: nodes populated so far, see build_pool
expect(expr_attr_s_val_present()).to_equal(0)  # oracle: nodes populated so far, see build_pool
expect(expr_attr_op_present()).to_equal(0)  # oracle: nodes populated so far, see build_pool
quiet()
```

</details>

#### rebuilds each store from a dense array, skipping absent values

- Two of four dense extra slots and two of three dense s_val slots are populated
   - Expected: expr_attr_extra_rebuild([-1, 4, -1, 9]) is true
   - Expected: expr_attr_extra_present() equals `2)  # oracle: nodes populated so far, see build_pool`
   - Expected: expr_attr_extra_read(1) equals `4)  # oracle: value stored for that id, or the attribute absent value`
   - Expected: expr_attr_extra_read(3) equals `9)  # oracle: value stored for that id, or the attribute absent value`
   - Expected: expr_attr_extra_read(0) equals `-1)  # oracle: -1 is the absent extra`
   - Expected: expr_attr_s_val_rebuild(["", "a", "b"]) is true
   - Expected: expr_attr_s_val_present() equals `2)  # oracle: nodes populated so far, see build_pool`
   - Expected: expr_attr_s_val_read(2) equals `b`
- The op rebuild starts an empty store that the caller then fills
   - Expected: expr_attr_op_present() equals `1)  # oracle: nodes populated so far, see build_pool`
   - Expected: expr_attr_op_rebuild_begin() is true
   - Expected: expr_attr_op_present() equals `0)  # oracle: nodes populated so far, see build_pool`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SWITCH-10 REQ-NODEATTR-SWITCH-10
begin("extra=sparse_hash,s_val=sparse_hash,op=sparse_hash")
step("Two of four dense extra slots and two of three dense s_val slots are populated")
expect(expr_attr_extra_rebuild([-1, 4, -1, 9])).to_equal(true)
expect(expr_attr_extra_present()).to_equal(2)  # oracle: nodes populated so far, see build_pool
expect(expr_attr_extra_read(1)).to_equal(4)  # oracle: value stored for that id, or the attribute absent value
expect(expr_attr_extra_read(3)).to_equal(9)  # oracle: value stored for that id, or the attribute absent value
expect(expr_attr_extra_read(0)).to_equal(-1)  # oracle: -1 is the absent extra
expect(expr_attr_s_val_rebuild(["", "a", "b"])).to_equal(true)
expect(expr_attr_s_val_present()).to_equal(2)  # oracle: nodes populated so far, see build_pool
expect(expr_attr_s_val_read(2)).to_equal("b")
step("The op rebuild starts an empty store that the caller then fills")
expr_attr_op_write(1, 3)
expect(expr_attr_op_present()).to_equal(1)  # oracle: nodes populated so far, see build_pool
expect(expr_attr_op_rebuild_begin()).to_equal(true)
expect(expr_attr_op_present()).to_equal(0)  # oracle: nodes populated so far, see build_pool
quiet()
```

</details>

#### moves an op value between the array and the store when the node tag changes

- Binary to call: the node is no longer op-family, the value moves to the array
   - Expected: expr_attr_op_present() equals `0)  # oracle: nodes populated so far, see build_pool`
   - Expected: expr_get_int(bin) equals `3)  # oracle: i_val as built or last written`
- Call back to binary: the value moves into the store
   - Expected: expr_attr_op_present() equals `1)  # oracle: nodes populated so far, see build_pool`
   - Expected: expr_get_int(bin) equals `3)  # oracle: i_val as built or last written`
- Binary to unary: both are op-family, the store keeps one entry
   - Expected: expr_attr_op_present() equals `1)  # oracle: nodes populated so far, see build_pool`
   - Expected: expr_get_int(bin) equals `3)  # oracle: i_val as built or last written`
- Int literal to bool literal: neither is op-family, the store is untouched
   - Expected: expr_attr_op_present() equals `1)  # oracle: nodes populated so far, see build_pool`
   - Expected: expr_get_int(lit) equals `5)  # oracle: i_val as built or last written`
   - Expected: expr_get_tag(bin) equals `TAG_UNARY`


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SWITCH-10 REQ-NODEATTR-SWITCH-10
begin("op=column")
val bin = expr_binary(3, 0, 0, 0)
val lit = expr_int_lit(5, 0)
expect(expr_attr_op_present()).to_equal(1)  # oracle: nodes populated so far, see build_pool
step("Binary to call: the node is no longer op-family, the value moves to the array")
expr_owner_tag_set(bin, TAG_CALL)
expect(expr_attr_op_present()).to_equal(0)  # oracle: nodes populated so far, see build_pool
expect(expr_get_int(bin)).to_equal(3)  # oracle: i_val as built or last written
step("Call back to binary: the value moves into the store")
expr_owner_tag_set(bin, TAG_BINARY)
expect(expr_attr_op_present()).to_equal(1)  # oracle: nodes populated so far, see build_pool
expect(expr_get_int(bin)).to_equal(3)  # oracle: i_val as built or last written
step("Binary to unary: both are op-family, the store keeps one entry")
expr_owner_tag_set(bin, TAG_UNARY)
expect(expr_attr_op_present()).to_equal(1)  # oracle: nodes populated so far, see build_pool
expect(expr_get_int(bin)).to_equal(3)  # oracle: i_val as built or last written
step("Int literal to bool literal: neither is op-family, the store is untouched")
expr_owner_tag_set(lit, TAG_BOOL_LIT)
expect(expr_attr_op_present()).to_equal(1)  # oracle: nodes populated so far, see build_pool
expect(expr_get_int(lit)).to_equal(5)  # oracle: i_val as built or last written
expect(expr_get_tag(bin)).to_equal(TAG_UNARY)
quiet()
```

</details>

#### keeps stored values across a state take and install and a flat pool dump and restore

- Snapshot round trip with {placement}
- take hands over the dense values and leaves fresh empty extra, s_val and op stores behind
   - Expected: expr_attr_extra_present() equals `0)  # oracle: nodes populated so far, see build_pool`
   - Expected: expr_attr_s_val_present() equals `0)  # oracle: nodes populated so far, see build_pool`
   - Expected: expr_attr_op_present() equals `0)  # oracle: the fresh owner holds no op node yet`
   - Expected: expr_attr_extra_present() equals `1)  # oracle: nodes populated so far, see build_pool`
   - Expected: expr_attr_s_val_present() equals `1)  # oracle: nodes populated so far, see build_pool`
   - Expected: expr_attr_op_present() equals `3)  # oracle: nodes populated so far, see build_pool`
- A flat dump restored after a reset rebuilds the same pool
   - Expected: flat_expr_pools_restore(FlatPoolReader.new(blob)) is true
   - Expected: expr_attr_extra_present() equals `1)  # oracle: nodes populated so far, see build_pool`
   - Expected: expr_attr_s_val_present() equals `1)  # oracle: nodes populated so far, see build_pool`
   - Expected: expr_attr_op_present() equals `3)  # oracle: nodes populated so far, see build_pool`
- A blob that ran short is a cache miss, never an empty parse
   - Expected: flat_expr_pools_restore(FlatPoolReader.new("")) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-APPLY-03 REQ-NODEATTR-APPLY-03 NODEATTR-SWITCH-10 REQ-NODEATTR-SWITCH-10
for placement in ["direct", "column", "sparse_hash"]:
    step("Snapshot round trip with {placement}")
    begin("extra=" + placement + ",s_val=" + placement + ",op=" + placement)
    val ids = build_pool()
    val state = expr_store_state_take()
    step("take hands over the dense values and leaves fresh empty extra, s_val and op stores behind")
    if placement != "direct":
        expect(expr_attr_extra_present()).to_equal(0)  # oracle: nodes populated so far, see build_pool
        expect(expr_attr_s_val_present()).to_equal(0)  # oracle: nodes populated so far, see build_pool
        expect(expr_attr_op_present()).to_equal(0)  # oracle: the fresh owner holds no op node yet
    expr_store_state_install(state)
    expect_pool_values(ids)
    if placement != "direct":
        expect(expr_attr_extra_present()).to_equal(1)  # oracle: nodes populated so far, see build_pool
        expect(expr_attr_s_val_present()).to_equal(1)  # oracle: nodes populated so far, see build_pool
        expect(expr_attr_op_present()).to_equal(3)  # oracle: nodes populated so far, see build_pool
    step("A flat dump restored after a reset rebuilds the same pool")
    val blob = flat_expr_pools_dump()
    expr_reset()
    expect(flat_expr_pools_restore(FlatPoolReader.new(blob))).to_equal(true)
    expect_pool_values(ids)
    if placement != "direct":
        expect(expr_attr_extra_present()).to_equal(1)  # oracle: nodes populated so far, see build_pool
        expect(expr_attr_s_val_present()).to_equal(1)  # oracle: nodes populated so far, see build_pool
        expect(expr_attr_op_present()).to_equal(3)  # oracle: nodes populated so far, see build_pool
step("A blob that ran short is a cache miss, never an empty parse")
expect(flat_expr_pools_restore(FlatPoolReader.new(""))).to_equal(false)
quiet()
```

</details>

### allocation diagnostics next to the attribute switch

#### allocates the same nodes with the env mirror and the tag trace on, and allocates with them off

- The bootstrap env mirror writes every field to the process env as well; values are unchanged
- The tag trace prints for the first 8 ids and for any id with tag 0 or less; ids 8.. with a real tag are quiet
   - Expected: expr_get_int(lit) equals `n`
   - Expected: odd equals `9)  # oracle: nine literals took ids 0..8`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SWITCH-10 REQ-NODEATTR-SWITCH-10
step("The bootstrap env mirror writes every field to the process env as well; values are unchanged")
env_set("SIMPLE_BOOTSTRAP", "1")
begin("extra=column,s_val=column")
val mirrored = build_pool()
expect_pool_values(mirrored)
env_set("SIMPLE_BOOTSTRAP", "")
step("The tag trace prints for the first 8 ids and for any id with tag 0 or less; ids 8.. with a real tag are quiet")
env_set("SIMPLE_TRACE_EXPR_TAGS", "1")
begin("")
var n = 0
while n < 9:
    val lit = expr_int_lit(n, 0)
    expect(expr_get_int(lit)).to_equal(n)
    n = n + 1
# Ids 0..8 are nine literals, so the next id is 9: a tag of 0 is traced although the id is past 8.
val odd = expr_alloc(0, 0)
expect(odd).to_equal(9)  # oracle: nine literals took ids 0..8
env_set("SIMPLE_TRACE_EXPR_TAGS", "")
quiet()
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 23 |
| Active scenarios | 23 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-NODEATTR-SWITCH-01`
- `REQ-NODEATTR-SWITCH-02`
- `REQ-NODEATTR-SWITCH-03`
- `REQ-NODEATTR-SWITCH-04`
- `REQ-NODEATTR-SWITCH-05`
- `REQ-NODEATTR-SDN-01`
- `REQ-NODEATTR-SWITCH-06`
- `REQ-NODEATTR-SDN-03`
- `REQ-NODEATTR-APPLY-03`
- `REQ-NODEATTR-SWITCH-07`
- `REQ-NODEATTR-SWITCH-08`
- `REQ-NODEATTR-SWITCH-09`
- `REQ-NODEATTR-APPLY-01`
- `REQ-NODEATTR-SWITCH-10`
- `REQ-NODEATTR-APPLY-02`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `4873c74aa144847562eb149b035e888951394a63d905496b70097026a0cb58f5`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `4873c74aa144847562eb149b035e888951394a63d905496b70097026a0cb58f5`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `4873c74aa144847562eb149b035e888951394a63d905496b70097026a0cb58f5`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 01_unit/compiler/frontend/expr_attr_switch_spec.spl
mirror: doc/06_spec/01_unit/compiler/frontend/expr_attr_switch_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/frontend/expr_attr_switch_spec.spl:123:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'maps each placement token to a storage mode and rejects the rest' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/frontend/expr_attr_switch_spec.spl:148:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'reads a comma list and ignores whitespace, unknown attributes and malformed entries' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/frontend/expr_attr_switch_spec.spl:169:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'turns every attribute off when any token is bad or unsupported' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/frontend/expr_attr_switch_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
