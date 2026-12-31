# Composition drops a default that reads other names

**Status:** open; repair written (seed interpreter), to be verified on a built seed. **Found:** review of #22688.

```simple
val f = \x, y = x + 1: x * 10 + y
val g = \y: "got {y}"
print (f >> g)(1)      # got 10, now got 12
```

`f >> g` took over only the defaults of `f` that read no name. For the others
`f` got nil for the omitted argument. Each such default is now kept as a
function of the arguments before it, in the environment of `f`, and runs only
when the argument is omitted. A default of a named `fn` sees no earlier
parameter, as in a direct call: it stops with an error.

Test: `test/01_unit/compiler/hir/lambda_default_compose_spec.spl`.
