# A struct read out of a list is sometimes the list's own struct

- **Id:** struct_read_from_list_shares_with_its_place_2026-12-31
- **Severity:** P1: values change silently
- **Status:** CLOSED (2027-01-01, verified natively on post-#22867 Stage-2 LLVM)
- **Found:** 2026-12-31, while repairing `struct_param_deep_copied_per_call_when_entry_stored_2026-12-31`

A struct is a value, so changing a copy must not change the original. In native code five forms break that. None is a
regression of rc.90 or rc.91: rc.87 has all five.

## Measured, linux-x86_64, 2026-12-31

`compile --format=native`, one run each. e44 is a compiler built from e44cbc7d45a (the head of #22541).

| | Form | Right | rc.87 | rc.90 | e44 |
|---|---|---|---|---|---|
| a | a function returns an entry of its parameter, the caller changes the result | caller's list `0,1,2,3,4` | `0,41,40,3,4` | `0,41,40,3,4` | `0,41,40,3,4` |
| b | `Hold(it: n.values[1])`, then `s.it.num = 70` | `0,1,2,3,4` | `0,70,2,3,4` | `0,70,2,3,4` | `0,70,2,3,4` |
| c | `[p.values[1], p.values[1], p.values[2]]`, then `s[0].num = 21` | `21,1,2` | `21,21,2`, and the caller's list is changed too | `21,21,2` | `21,21,2` |
| d | the callee changes the module variable that was passed to it, then reads its parameter | `1` | `900` | `900` | `900` |
| e | a struct with a list of its own type is pushed, then a member of the pushed one is changed | `1 2` | `50 51` | `1 51` | `1 51` |

No compiler built after e44cbc7d45a has been tested. Two later commits, read in the source only:

- 1cf083ea0ec copies a struct stored into an option field, by assignment and in a literal. None of the five forms has an
  option in it, so it repairs none of them. The nearest is (b), whose field is a plain struct.
- #22621 (09e5c3c9212) skips the entry copy only when nothing that the callee runs can write outside of it. In (d) the
  callee calls a function that does, so the copy should stay and (d) should be right again.

Neighbours: `native_returned_struct_is_not_copied_2026-12-26` (closed) covers a returned struct that a module variable, an
option or a field holds; e44 contains that repair, and (a), an entry of a parameter's list, is still wrong.
`native_struct_assignment_shares_value_2026-12-30` lists `[q, q]` as copied; (c) has entries of a list where that has a
variable. `seed_array_and_option_parameter_share_caller_storage_2026-12-31` is (d) for lists and options in the seed.

In (d) the parameter is only read, so its lists are not copied at entry; the change through the module variable is then
visible. A callee that also stores an entry of the parameter gets the copy: that form is right in rc.90 and e44 and wrong
in rc.87.

## Reproduce

```simple
struct Item:
    num: i64
struct Names:
    values: [Item]
struct Hold:
    it: Item

fn names() -> Names:
    var items: [Item] = []
    for i in 0..5: items.push(Item(num: i))
    Names(values: items)

fn nums(l: [Item]) -> text:
    var s = ""
    for x in l: s = s + "{x.num},"
    s

fn entry(p: Names) -> Item: p.values[2]
fn literal(p: Names) -> [Item]:
    var s = [p.values[1], p.values[1], p.values[2]]
    s[0].num = 21
    s
var G: Names = names()
fn change() -> i64:
    G.values[1].num = 900
    1
fn reads(p: Names) -> i64:
    val z = change()
    p.values[1].num

fn main():
    val a = names()
    var got = entry(a)
    got.num = 40
    print "a want 0,1,2,3,4, got {nums(a.values)}"
    val b = names()
    var s = Hold(it: b.values[1])
    s.it.num = 70
    print "b want 0,1,2,3,4, got {nums(b.values)}"
    print "c want 21,1,2, got {nums(literal(names()))}"
    print "d want 1 got {reads(G)}"
```

With e44 this prints `0,1,40,3,4,`, `0,70,2,3,4,`, `21,21,2,` and `900`. The table comes from four separate programs with
a second field in `Item` and a dictionary in `Names`; its (a) also changes a second entry that was returned with `return`.

## Form (e)

```simple
struct Node:
    num: i64
    kids: [Node]

fn f(roots: [Node]) -> [Node]:
    var s: [Node] = []
    s.push(roots[0])
    s[0].num = 50
    s[0].kids[0].num = 51
    s
```

The table shows `roots[0].num` and `roots[0].kids[0].num` of the caller; there `roots` is a field of a struct parameter.
Read in the source: a copy does not go into a type that it is already copying (`copy_chain` in `value_copy_resources_v1.spl`),
so the list `kids` is new but its members are the old ones.

## Measured on release/1.0.0 at 65f04abb21f7d, 2026-12-31

linux_aarch64, native, lowering run by the seed, default mode.

- **(a) is still wrong, and a whole list too.** With `struct P: qs: [Q], q: Q`, `fn element(p: P) -> Q: p.qs[0]` and
  `fn list_part(p: P) -> [Q]: p.qs`: after `a.num = 9` on the result, or `b[0].num = 9`, the caller's `p.qs[0].num` is 9,
  right is 1. A struct field, `fn field(p: P) -> Q: p.q`, is right.
- **(d) is right now.** Eight programs in which a called function changes the module variable (number, text, whole entry,
  push, pop, replaced list, replaced struct, replaced list of numbers) all give the value before the call. Five are in
  `test/01_unit/compiler/mir/struct_param_advice_copy_native_spec.spl`.
- No memory fault was found in these programs, with `SIMPLE_MEM_HARDEN` 0 and 1 and with AddressSanitizer.
- (b), (c) and (e) were not run here.

## Stage-2 LLVM Verification & Closure (2027-01-01, Wave 9 Lane 2)

Replayed natively on `linux_aarch64` with the rebuilt post-`#22867` pure-Simple Stage-2 LLVM binary (`source_sha=a65b0c0e065cd80bf5b56f8f3ea0b79565dbc710`, `sha256=65cf3dbf21090b830fe25a9fad2ce4e83f2792ea200e482070945cb0e3025a1e`) under `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`:
- **Forms (a)–(d) & `list_part` (`struct_read_from_list_shares_repro_spec.spl`):** `a=0,1,2,3,4,`, `a_ret=0,1,2,3,4,`, `a_p=1,2,3`, `b=0,1,2,3,4,`, `c=21,1,2,|src=0,1,2,3,4,`, `d=1` (`BUILD_RC=0`, `RUN_RC=0`, `1,260 kB`, `0:00.00`).
- **Form (e) & recursive trees (`struct_recursive_copy_shares_inner_nodes_spec.spl`):** `e=1,2|res=50,51`, `tree3=1,2,3,4|copy=90,91,92,93`, `mutual=10,11,12|res=80,81,82` (`BUILD_RC=0`, `RUN_RC=0`, `1,280 kB`, `0:00.00`).
- **Prevention suites (`struct_read_from_list_shares_prevention_spec.spl`):** all 5 executables (`t1_prev_main`, `t1_prev_pass2`, 2-module `t1_prev_xmod` `xmod=2|55|local=10,40` vs pre-`#22867` `xmod=55|55|local=10,40`, `t1_prev_pass3`, `t1_prev_pass4`) `BUILD_RC=0`, `RUN_RC=0` (`1,064–1,276 kB`, `0:00.00`).
- **`#22756` recursive build-cost bounds (`struct_recursive_build_cost_spec.spl`):** `CHAIN` `2,364 kB < 20,000 kB` (`0:00.00`), `LINKS` `5,496 kB < 40,000 kB` (`0:00.02`), `SEARCH_TREE` `12,468 kB < 60,000 kB` (`0:00.04`), `OPTION_PAIR` `3,772 kB < 200,000 kB` (`0:00.01`), `LIST_PAIR` `4,740 kB < 100,000 kB` (`0:00.01`).
- **Evidence:** `doc/08_tracking/evidence/rel100_w9_stage2_p1_closures_2027-01-01.md`.
