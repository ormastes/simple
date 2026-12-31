# Nested `fn` with a default as a function value: wrong value in the JIT

**Status:** open until a spec covers it; repaired in the seed and verified on a built seed with the Rust test below. **Found:** review of #22688.

```simple
fn mk() -> fn() -> i64:
    fn f(x: i64 = 10) -> i64: x * 3
    f
fn main():
    val h = mk()
    print h()          # JIT: 24, now 30
```

Native code fills a default only in a direct call. A nested `fn` with a default
is now refused as a value, as a lambda with a default is: the default mode runs
the program on the interpreter, native-build stops. This also refuses a use that
gives every argument. No program in `src` or `examples` has a nested `fn` with a
default.

Test: `src/compiler_rust/driver/tests/closure_default_as_value.rs`.
