# `xs.push(y)` as an expression changes `xs` in compiled code only

- **Status:** open (compiler); library callers fixed
- **Found:** 2026-12-23, media editor: a planned layer appeared twice

## Behaviour

`val ys = xs.push(y)` where `xs` is a field of an immutable `self` or a
parameter:

| Engine | `xs` afterwards |
|---|---|
| interpreter | unchanged |
| JIT | has gained `y` |

So code that derives a new value also edits the old one, and interpreter specs
stay green.

## Fixed callers

- `common/drawing/document.spl` `DrawingDocument.add_layer`
- `common/drawing/selection.spl` `MutableSelection` point add

Both now use `xs + [y]`. `test/01_unit/lib/common/drawing/document_value_spec.spl`
was red under `SIMPLE_JIT_SPEC_ENTRY=1 simple run` before the change. Other
libraries have not been searched.

## Expected

One meaning in both engines, or a diagnostic when the result of `push` is used.
