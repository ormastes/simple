# called_but_undefined_functions_gate_spec

> Purpose: prevention spec for doc/08_tracking/bug/arity_census_reaudit_declaration_side_defects_2026-08-04.md.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# called_but_undefined_functions_gate_spec

Purpose: prevention spec for doc/08_tracking/bug/arity_census_reaudit_declaration_side_defects_2026-08-04.md.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test/01_unit/scripts/called_but_undefined_functions_gate_spec.spl` |
| Updated | 2026-12-17 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Purpose: prevention spec for doc/08_tracking/bug/arity_census_reaudit_declaration_side_defects_2026-08-04.md.
The tree-wipe casualty class (a function called but defined nowhere) is guarded by
scripts/check/check-called-but-undefined-functions.shs; this spec pins the gate's
discriminator (selftest), fail-closed exits, and the filed baseline shape.
Audience: maintainers of scripts/check/*.

## Scenarios

### called-but-undefined-functions census gate

#### selftest finds the one dangling call and no false positives

- run --selftest
   - Expected: code equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
if not has_posix_shell():
    pending("BLOCKED: POSIX sh not available")
else:
    step("run --selftest")
    val (out, _err, code) = run_sh("sh scripts/check/check-called-but-undefined-functions.shs --selftest")
    expect(code).to_equal(0)
    expect(out).to_contain("PASS — selftest: 2 dangling calls found, 0 false positives")
```

</details>

#### fails closed on unknown flags and on an empty scan root

- unknown flag exits 2
   - Expected: code1 equals `2`
- a root with no src/*.spl is ERROR, never a pass
   - Expected: code2 equals `2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
if not has_posix_shell():
    pending("BLOCKED: POSIX sh not available")
else:
    step("unknown flag exits 2")
    val (out1, _e1, code1) = run_sh("sh scripts/check/check-called-but-undefined-functions.shs --no-such-flag")
    expect(code1).to_equal(2)
    expect(out1).to_contain("ERROR — nothing was checked (unknown arg")
    step("a root with no src/*.spl is ERROR, never a pass")
    val (out2, _e2, code2) = run_sh("d=$(mktemp -d) && CCU_NO_GIT=1 sh scripts/check/check-called-but-undefined-functions.shs --root $d")
    expect(code2).to_equal(2)
    expect(out2).to_contain("ERROR — nothing was checked")
```

</details>

#### baseline rows are symbol|file, one per calling file, with no extern-census symbols

- count malformed rows in the filed baseline
   - Expected: code equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
if not has_posix_shell():
    pending("BLOCKED: POSIX sh not available")
else:
    step("count malformed rows in the filed baseline")
    val cmd = "f=scripts/check/called_but_undefined_functions_baseline.txt; test -s $f && awk -F'|' 'NF != 2 || $2 !~ /[.]spl$/ || $1 ~ /^(rt|spl)_/ {b++} END {print \"bad=\" b+0 \" rows=\" NR}' $f"
    val (out, _err, code) = run_sh(cmd)
    expect(code).to_equal(0)
    expect(out).to_contain("bad=0 ")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
