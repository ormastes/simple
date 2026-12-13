# Jit Fresh Text Residual Forms Specification

> Tests covering seed JIT frees residual fresh-text forms (todo 1125).

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 13 | 13 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Jit Fresh Text Residual Forms Specification

## Scenarios

### seed JIT frees residual fresh-text forms (todo 1125)

#### count needle and replace pattern/replacement from fresh calls

- Verify: 1000 iterations leave the live-string count flat
   - Expected: p_method_text_args(w, 1000) equals `8000`
   - Expected: live_strings() - before <= 10 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify: 1000 iterations leave the live-string count flat")
val w = "b" + "c"
val before = live_strings()
# Count yields zero. Replacing the literal and fresh patterns yields five and three bytes.
expect(p_method_text_args(w, 1000)).to_equal(8000)
expect(live_strings() - before <= 10).to_equal(true)
```

</details>

#### negative: a user count/substring method keeps its argument and returns its field

- Verify: the shadowed method still runs and the kept needle reads back
   - Expected: acc equals `100 * (1 + 3)`
   - Expected: STASH.len() equals `100`
   - Expected: STASH[0] equals `bc!`
   - Expected: sc.s equals `abc`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify: the shadowed method still runs and the kept needle reads back")
STASH = []
val sc = ShadowCount(s: "ab" + "c")
val w = "b" + "c"
var acc = 0
var i = 0
while i < 100:
    acc = acc + sc.count(bang(w)) + sc.substring(0).len()
    i = i + 1
churn()
expect(acc).to_equal(100 * (1 + 3))
expect(STASH.len()).to_equal(100)
expect(STASH[0]).to_equal("bc!")
expect(sc.s).to_equal("abc")
```

</details>

#### fresh text passed to an untyped lambda parameter that is only read

- Verify: 1000 calls leave the live-string count flat
   - Expected: p_lambda_borrowed_arg(w, 1000) equals `4000`
   - Expected: live_strings() - before <= 10 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify: 1000 calls leave the live-string count flat")
val w = "ab" + "a"
val before = live_strings()
# "aba!" len 4 + index_of("a") 0 = 4
expect(p_lambda_borrowed_arg(w, 1000)).to_equal(4000)
expect(live_strings() - before <= 10).to_equal(true)
```

</details>

#### negative: an untyped lambda returning or storing its argument keeps it alive

- Verify: returned and stored arguments read back after churn
   - Expected: out.len() equals `100`
   - Expected: out[0] equals `abc!`
   - Expected: STASH.len() equals `100`
   - Expected: STASH[99] equals `abck!`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify: returned and stored arguments read back after churn")
STASH = []
val w = "ab" + "c"
val out = p_lambda_keeping_arg(w, 100)
churn()
expect(out.len()).to_equal(100)
expect(out[0]).to_equal("abc!")
expect(STASH.len()).to_equal(100)
expect(STASH[99]).to_equal("abck!")
```

</details>

#### untyped lambda result as a bare builtin receiver and bound by val

- Verify: 1000 iterations leave the live-string count flat
   - Expected: p_untyped_lambda_uses(w, 1000) equals `8000`
   - Expected: live_strings() - before <= 10 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify: 1000 iterations leave the live-string count flat")
val w = "ab" + "c"
val before = live_strings()
expect(p_untyped_lambda_uses(w, 1000)).to_equal(8000)
expect(live_strings() - before <= 10).to_equal(true)
```

</details>

#### negative: an alias of an untyped val-bound lambda result keeps the string

- Verify: the alias reads back after churn
   - Expected: out.len() equals `100`
   - Expected: out[0] equals `abc!`
   - Expected: out[99] equals `abc!`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify: the alias reads back after churn")
val out = p_untyped_lambda_alias("ab" + "c", 100)
churn()
expect(out.len()).to_equal(100)
expect(out[0]).to_equal("abc!")
expect(out[99]).to_equal("abc!")
```

</details>

#### whole-string substring as receiver, call result and val

- Verify: 1000 iterations leave the live-string count flat
   - Expected: p_substring(w, 1000) equals `7000`
   - Expected: live_strings() - before <= 10 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify: 1000 iterations leave the live-string count flat")
val w = "ab" + "c"
val before = live_strings()
# count(w) = 1 + cut len 3 + s len 3 = 7
expect(p_substring(w, 1000)).to_equal(7000)
expect(live_strings() - before <= 10).to_equal(true)
```

</details>

#### releases fresh text read by a callback parameter at its actual target

- Pass fresh slices and call results through the same parameter to two targets
   - Expected: callback_arg(length, w, 1000) equals `5000`
   - Expected: live_strings() - before <= 10 is true
   - Expected: callback_arg(keep, w, 2) equals `10`
   - Expected: STASH.len() equals `4`
   - Expected: live_strings() - before >= 4 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Pass fresh slices and call results through the same parameter to two targets")
val w = "a" + "b"
val length: fn(text) -> i64 = \s: s.len()
val before = live_strings()
expect(callback_arg(length, w, 1000)).to_equal(5000)
expect(live_strings() - before <= 10).to_equal(true)
STASH = []
val keep: fn(text) -> i64 = \s: retaining_length(s)
expect(callback_arg(keep, w, 2)).to_equal(10)
expect(STASH.len()).to_equal(4)
# The retained strings are heap allocations in their own right.
expect(live_strings() - before >= 4).to_equal(true)
```

</details>

#### releases fresh arguments only for named callbacks that borrow them

- Send fresh slices and factory results to an analysed local function
   - Expected: callback_arg(borrowed_length, w, 1000) equals `5000`
   - Expected: live_strings() - before <= 10 is true
- Pass the same arguments to a named function that stores them
   - Expected: callback_arg(retaining_length, w, 2) equals `10`
   - Expected: STASH.len() equals `4`
   - Expected: live_strings() - before_keep >= 4 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Send fresh slices and factory results to an analysed local function")
val w = "a" + "b"
val before = live_strings()
expect(callback_arg(borrowed_length, w, 1000)).to_equal(5000)
expect(live_strings() - before <= 10).to_equal(true)
step("Pass the same arguments to a named function that stores them")
STASH = []
val before_keep = live_strings()
expect(callback_arg(retaining_length, w, 2)).to_equal(10)
expect(STASH.len()).to_equal(4)
expect(live_strings() - before_keep >= 4).to_equal(true)
```

</details>

#### releases fresh text forwarded by a callback to a borrowing helper

- Forward whole slices and factory results to the named reader
   - Expected: callback_arg(reader, w, 1000) equals `5000`
   - Expected: live_strings() - before <= 10 is true
- Keep both fresh strings when the forwarded argument escapes
   - Expected: callback_arg(keeper, w, 2) equals `10`
   - Expected: STASH.len() equals `4`
   - Expected: live_strings() - before_keep >= 4 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Forward whole slices and factory results to the named reader")
val w = "a" + "b"
val reader: fn(text) -> i64 = \s: borrowed_length(s)
val before = live_strings()
expect(callback_arg(reader, w, 1000)).to_equal(5000)
expect(live_strings() - before <= 10).to_equal(true)
step("Keep both fresh strings when the forwarded argument escapes")
STASH = []
val keeper: fn(text) -> i64 = \s: retaining_length(s)
val before_keep = live_strings()
expect(callback_arg(keeper, w, 2)).to_equal(10)
expect(STASH.len()).to_equal(4)
expect(live_strings() - before_keep >= 4).to_equal(true)
```

</details>

#### releases only unaliased fresh text returned explicitly by a local lambda

- Read a thousand fresh results and check live string growth
   - Expected: explicit_result_reads(w, 1000) equals `3000`
   - Expected: live_strings() - before <= 10 is true
- Store four fresh results and check they stay live
   - Expected: explicit_result_retained(w, 4) equals `4`
   - Expected: live_strings() - before_keep >= 4 is true
- Read a borrowed result and return nil from another lambda
   - Expected: size equals `2`
   - Expected: after_alias >= before_alias is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Read a thousand fresh results and check live string growth")
val w = "a" + "b"
val before = live_strings()
expect(explicit_result_reads(w, 1000)).to_equal(3000)
expect(live_strings() - before <= 10).to_equal(true)
step("Store four fresh results and check they stay live")
STASH = []
val before_keep = live_strings()
expect(explicit_result_retained(w, 4)).to_equal(4)
expect(live_strings() - before_keep >= 4).to_equal(true)
step("Read a borrowed result and return nil from another lambda")
val alias = "c" + "d"
val before_alias = live_strings()
val size = read_borrowed_result(alias)
val after_alias = live_strings()
expect(size).to_equal(2)
expect(after_alias >= before_alias).to_equal(true)
val absent = \x:
    return nil
expect(absent(w)).to_be_nil()
```

</details>

#### releases private local-lambda slices and preserves shared or retained strings

- Read proper three-byte slices without growing the live string count
   - Expected: local_slice_reads(source, 1000) equals `3000`
   - Expected: live_strings() - before <= 10 is true
- Preserve cached short strings and the aliased full-range receiver
   - Expected: local_slice_reads("", 2) equals `0`
   - Expected: local_slice_reads("a", 2) equals `2`
   - Expected: local_slice_reads(whole, 2) equals `6`
   - Expected: alias equals `abc`
- Keep all stored slices and the field returned by a user method
   - Expected: local_slice_kept(source, 4) equals `4`
   - Expected: live_strings() - before_keep >= 4 is true
   - Expected: size equals `3`
   - Expected: after_user >= before_user is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Read proper three-byte slices without growing the live string count")
val source = "abc" + "de"
val before = live_strings()
expect(local_slice_reads(source, 1000)).to_equal(3000)
expect(live_strings() - before <= 10).to_equal(true)
step("Preserve cached short strings and the aliased full-range receiver")
expect(local_slice_reads("", 2)).to_equal(0)
expect(local_slice_reads("a", 2)).to_equal(2)
val whole = "a" + "bc"
val alias = whole
expect(local_slice_reads(whole, 2)).to_equal(6)
expect(alias).to_equal("abc")
step("Keep all stored slices and the field returned by a user method")
STASH = []
val before_keep = live_strings()
expect(local_slice_kept(source, 4)).to_equal(4)
expect(live_strings() - before_keep >= 4).to_equal(true)
val field = "x" + "yz"
val before_user = live_strings()
val size = local_user_slice(field)
val after_user = live_strings()
expect(size).to_equal(3)
expect(after_user >= before_user).to_equal(true)
```

</details>

#### releases text read through a factory-returned callback's private alias

- Apply the returned reader to fresh slices and concatenations
   - Expected: call_selected_reader(false, w, 1000) equals `5000`
   - Expected: live_strings() - before <= 10 is true
- Select the retaining target through the same alias and call sites
   - Expected: call_selected_reader(true, w, 2) equals `10`
   - Expected: STASH.len() equals `4`
   - Expected: live_strings() - before_keep >= 4 is true
- Select a fresh reader again after the retaining call
   - Expected: call_selected_reader(false, w, 100) equals `500`
   - Expected: live_strings() - again <= 10 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Apply the returned reader to fresh slices and concatenations")
val w = "a" + "b"
val before = live_strings()
expect(call_selected_reader(false, w, 1000)).to_equal(5000)
expect(live_strings() - before <= 10).to_equal(true)
step("Select the retaining target through the same alias and call sites")
STASH = []
val before_keep = live_strings()
expect(call_selected_reader(true, w, 2)).to_equal(10)
expect(STASH.len()).to_equal(4)
expect(live_strings() - before_keep >= 4).to_equal(true)
step("Select a fresh reader again after the retaining call")
val again = live_strings()
expect(call_selected_reader(false, w, 100)).to_equal(500)
expect(live_strings() - again <= 10).to_equal(true)
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler_core/interpreter/jit_fresh_text_residual_forms_spec.spl` |
| Updated | 2026-12-13 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering seed JIT frees residual fresh-text forms (todo 1125).
- seed JIT frees residual fresh-text forms (todo 1125)

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 13 |
| Active scenarios | 13 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
