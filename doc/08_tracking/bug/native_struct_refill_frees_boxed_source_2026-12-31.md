# A struct refill slot takes the option box of its source for its own block

Status: closed (2027-01-02)

- Severity: P2. **No accepted program is known that shows it**: the type check of `native-build` refuses each of the
  programs below (E-OPTION-UNGUARDED-ASSIGN). The repair is a guard in the lowering, not the repair of a known failure.
  The refusals were seen with an existing Stage 2 (source bf4a6ea820), not with one from this release.
- Since af57e64e62 (`struct_refill_v2.spl`).

## What happens

```
val mixed = [maybe_s(7), S(a: 8, b: 2, c: 2, d: 2)]    # maybe_s returns S?
var f = S(a: 0, b: 0, c: 0, d: 0)
f = mixed[0]
```

The copy of a boxed option (and of an absent value) is the source word itself. The store asked only at compile time
whether a copy was made, so the slot named the box as its own block:

- the next store wrote into the box: a loop over both entries and then `f.a = 1` printed `108`, right is `708`;
- the end of the function freed the box that the list still held.

The runtime interns the first 4,096 option boxes (`RT_ENUM_INTERN_MAX`) and refuses to free those, so the free shows
only in a program that made more. AddressSanitizer, 5,000 boxes made first:

```
ERROR: AddressSanitizer: heap-use-after-free
READ of size 8 in show
freed by thread T0 here:      free <- store
previously allocated here:    rt_enum_new (runtime_native.c:17498)
```

## Repair

`rsf_adopt_own_copy_v2` compares the copied word with the source word at run time and names the block only when they
differ. Used at a store (locals, holder fields, structs with a struct or list inside) and at the binding `var f = place`.
The other adoptions name a literal or the result of a constructor call, never a copied word.

Specs: `native_struct_refill_boxed_source_repro_spec`, `native_struct_refill_boxed_source_prevention_spec`; both fail
without the change. Not checked: a compiler built from these sources.

## Second cause, 2027-01-02

Since #22534 larger records (four or more fields, or a list field) are copied by a helper function. Like the
inline copy, the helper returns its argument itself for an absent value or a boxed option. The drop insertion
(`mir_m6_ownership_v1.spl`) took every helper result for a new record. In

```
val mixed = [maybe_s(51), maybe_s(52)]
var f = mixed[0]
f = mixed[1]
mixed
```

it freed both boxes of the list. The prevention spec was red on e2a31818815a. Not checked: a compiler built from the
repaired sources.

Repair: the pass compares the result with the argument right after the call and keeps the word when they are equal (the
lent word). It travels with the value through variables, joins, `Some(..)` and trait objects to the drop, which frees
every other block as before. The comparison belongs to the call: at the drop the list may be gone already.

Spec: `native_clone_helper_lent_source_spec` (five record shapes; list, dict, field and call as the source; loop, branch,
absent value; memory stays flat for records that the variable owns).
