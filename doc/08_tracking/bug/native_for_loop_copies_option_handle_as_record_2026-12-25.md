# Native: a loop over a list of optional records copies the option handle as if it were the record

- **Status:** CLOSED (2026-12-28) — verified on Stage-2 (`OPT_DIFF=0 MAT_DIFF=0`) and `for_loop_optional_record_copy_spec` 12/12 + `optional_list_loop_native_spec` 2/2 PASS.
- **Severity:** P1 (a Phase 2 compiler built from release cannot build Phase 3)
- **Found:** 2026-12-25, run 51678186201 rung 1 (job 159780460098), linux-x86_64, source `41e57b90b8e1`
- **Area:** MIR lowering, `lower_for_array_indexed`

## Symptom

```simple
for known in [self.nil_compare_operand_hir_type(expression, local), self.enum_match_expr_type(expression)]:
    if val type_ = known:          # `known: HirType?`
        match type_.kind:          # SIGSEGV in native code
```

The Phase 2 compiler stops on the first module it lowers to MIR in Phase 3:

```
[simple-runtime] Fatal: SIGSEGV at address (nil)
build/bootstrap/stage2/simple(+0x3f3c949)   # MirLowering.optional_inner_eq_type_v1+0xbc9
[file-worker] failed module: FAILED lib.common.encoding.external_text
```

`optional_inner_eq_type_v1` runs for `==`, so a function with only `n == 1` in its body stops the
same compiler (artifact `ladder-linux-x86_64-r4` of run 51472852277) at the same address.

The fault is in the code the Phase 1 compiler generates, so it is in the source of the MIR lowering.
The Phase 1 compilers of `41e57b90b8e1` and of `4eae7c762188` (2026-12-24, run 51629189859) both build
a small program with this loop, and both programs stop with SIGSEGV. The interpreter runs it correctly.

## Cause

`array_element_struct_syms` keeps the record name of the elements, also when an element is `T?`.
`lower_for_array_indexed` took that name for the type of the slot and gave the element to
`maybe_copy_struct_value`. The slot holds an option handle. The copy allocates a record of the size of `T`
and fills it with the first words of the option, so the tag of the handle is lost and `if val` takes the
copied words for the payload.

An index read (`xs[i]`) does not copy, and is correct.

## Fix

- `lower_for_array_indexed`: no record copy when the element type is `T?`. The element is shared, as
  in an `xs[i]` read.
- `lower_array_lit`: two `T?` elements whose record is named by two symbols (declared here, imported from
  a provider) are one element type. Without that the literal kept no element type, and the loop could not know
  that the slot holds an option. Records with type arguments are left out, because their name does not show
  the arguments.

The loop variable now shares the record with the list. `for k in xs: if val t = k: var u = t; u.kind = 9`
changes the record in `xs`, as the same write after `if val t = xs[0]` already does. The loop does not
report W-RECORD-ALIAS for it.

## Tests

`test/01_unit/compiler/mir/for_loop_optional_record_copy_spec.spl`: 12 cases. Before the fix, six of the seven
list forms fail (a literal of calls, a declared list, an undeclared list, a list of locals, method calls, pushed
elements) and so does the case with two symbols. The list parameter and the cases that expect no element type
also pass without the fix. A plain `[T]` is still copied. These cases check the LLVM text; none runs native code.

## Not covered

The loop knows the option only from the element type. A list whose element type stays incomplete still copies
the handle:

- `for k in [find(a), Ty(..)]`, and the same literal with the bare record first
- `var xs = []; xs.push(find(a)); xs.push(Ty(..)); for k in xs`

A list declared `[Ty?]` is correct in both forms. `src/` was not searched for the undeclared ones. A full
fix records on the list that an element is an option, beside `array_element_struct_syms`.
