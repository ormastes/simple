# A list of structs from a call is not turned into a list of trait objects

```simple
trait Shape:
    fn area() -> i64
struct A:
    x: i64
impl Shape for A:
    fn area() -> i64: self.x
fn made(n: i64) -> [A]: [A(x: n)]
fn main() -> i64:
    val shapes: [Shape] = made(5)
    print "{shapes[0].area()}"
    0
```

Interpreter: `5`. Native (LLVM, linux-aarch64): SIGSEGV on the method call. `[A(x: 5)]` written as a literal is right.

`coerce_native_trait_object` (`src/compiler/50.mir/_MirLowering/native_trait_conversion.spl`) handles an expected trait and an
expected optional trait. For an expected list it finds no trait owner and returns the list unchanged, without an error. The
elements stay bare structs, and the method call reads a table pointer that is not there.
