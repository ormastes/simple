# Native: calling a function with a trait-bounded parameter through a value crashes

Status: open (2026-12-31). P1: the program compiles without a message and dies when it runs.
Seen natively with LLVM on Windows x86_64 (access violation, exit -1073741819) and Linux x86_64,
release fdbc96e7088 run by the seed; the same after 1e43d3793a1. The interpreter is right. The
variants in the table ran on Windows, before that merge.

    trait Area:
        fn area() -> f64

    struct Sq:
        w: f64

    impl Area for Sq:
        fn area() -> f64:
            self.w * self.w

    fn k<T: Area>(x: T) -> f64:
        x.area()

    fn main():
        val f: fn(Sq) -> f64 = k
        print("{f(Sq(w: 3.5))}")

Wanted `12.25`.

| program, in one module and with an imported `k` | result |
|---|---|
| `k(Sq(w: 1.5))` | right |
| `f(Sq(w: 3.5))`, `f` named from `k`, no direct call | crash |
| the same bound with an i64 method, called directly | right |
| a parameter of type `Area` or `Sq`, called directly | right |

A bounded generic that returns its parameter, `fn k<T: Area>(x: T) -> T`, is right through a
value too (imported `k`).

So naming the function as a value is what matters, not the f64 result of the method. Likely
cause, by reading: a parameter whose type is bounded by a trait takes a trait object
(`native_bounded_param_types`, `native_trait_registration.spl`), and a direct call converts the
argument. The value has the type `fn(Sq) -> f64`, so the call through it passes the plain struct.
A function with a parameter of type `Area`, stored as `fn(Sq) -> f64`, was not run.

The Cranelift JIT refuses the program with `E-JIT-STATICS`; which of its parts causes that was
not examined.

Workaround: call the function directly, or name a function with a parameter of type `Sq` that
calls it; that wrapper was not run as a value.
