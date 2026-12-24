# Compiled code reads an omitted optional record field with another field's class

- Status: CLOSED (fixed) 2026-12-24

```simple
class Font:
    pad: i64
    ident: i64
class Metal:
    ident: i64
    size: i64
class Eng:
    w: i64
    metal: Metal? = None
    font: Font
```

After `Eng(w: 3, font: Font(pad: 1, ident: 9))` and `eng.metal = Some(Metal(ident: 7, size: 40))`,
`if val Some(m) = self.metal: m.ident` gave 40: `metal` was recorded as a `Font`, whose
`ident` is the second field. If the other class has no field of that name, the build fails
instead; `Engine2D` failed with 22 such errors.

## Cause

Two places record the class of each field from a constructor.

1. `switch_operators_calls.spl`: `fd65cd80c30` added a second list,
   `declared_field_type_names`, filled only for supplied fields. Each omitted field moved
   the later names up by one. This is the regression.
2. `module_lowering.spl`, the scan of function bodies: an omitted field took the argument
   standing at its index, even a named argument for another field.

## Affected programs

Anything compiled by a compiler with `fd65cd80c30` that is itself compiled by the pure-Simple
backend. A program is affected where a constructor omits a field that is followed by a record
field. Rebuild such binaries.

## Fix (2026-12-24)

The constructor lowering now builds the list from `field_type_names`, which has one entry
per declared field. The body scan matches arguments the way the lowering does: by name,
else the next positional argument.

Checked on macOS arm64. `ctor_omitted_field_read_native_spec.spl` passes 3/3 natively and
failed 2 of 3 before. `ctor_omitted_field_class_prescan_spec.spl` passes 4/4; without either
fix its case fails. A generic `Box<T>` with an omitted field and record, integer and text
values prints the right values before and after, so the fix of `fd65cd80c30` is kept.
`generic_struct_field_word_spec.spl` fails 7 of 8 on this Mac with and without this change
(clang: undefined symbols). Not run on another platform; the changed code is shared by all targets.
