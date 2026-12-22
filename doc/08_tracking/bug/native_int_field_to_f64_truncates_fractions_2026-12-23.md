# Native code truncates fractions computed from an integer struct field

- **Status:** open (compiler)
- **Severity:** high: silent wrong values
- **Found:** 2026-12-23, `ormastes/simple-media-editor` built with release rc-1.0.0-rc.82, linux-x86_64
- **Related:** `stage2_native_f64_arithmetic_lowered_as_integer_ops_aarch64_2026-09-05.md` (marked fixed)

## Reproduction

```simple
pub struct Box:
    width: i64
fn half(b: Box) -> f64:
    b.width.to_f64() / 2.0
fn local(b: Box) -> f64:
    val x = b.width / 9
    (x as f64) / 2.0
fn main() -> i64:
    print "{half(Box(width: 63))} {local(Box(width: 63))}"
    0
```

`SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1 simple native-build --source src --entry src/main.spl -o out`

| Engine | Output |
|---|---|
| interpreter, JIT | `31.5 3.5` |
| native | `31.0 3.0` |

The same with `--backend llvm`, `--opt-level=none` and `--release`. `(b.width as f64) / 2.0` written
directly is right; through a local or a function parameter it is wrong again.

## Second defect in the same build

A generic function that returns its `Result<T, E>` argument divides an `i64` payload by 8:

```simple
fn pass_on<T>(r: Result<T, text>) -> Result<T, text>:
    match r:
        case Ok(v): Ok(v)
        case Err(e): Err(e)
```

`Ok(576)` comes back as `Ok(72)`.

## Effect

The media editor stored right values but rendered opacity 0.0 instead of 0.50. It now checks its
own arithmetic at start (`src/media/self_check.spl`) and refuses to open a project in such a build.
