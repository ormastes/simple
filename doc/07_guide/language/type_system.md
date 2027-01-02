# Simple Language Type System

This guide covers type inference, advanced types, type checking, and newtype patterns.

Run the assertion examples with `simple test --sdoctest doc/07_guide/language/type_system.md --mode=interpreter --no-db`. Blocks marked `simple:skip` are illustrative excerpts. Claims about compile-time diagnostics require a separate checker or native test.

---

## Type Inference

Simple uses Hindley-Milner type inference with bidirectional checking. Most types are inferred automatically.

### Literal Inference

```simple:tag=example-primitive-inference
val x = 42          # i64
val y = 3.14        # f64
val z = "hello"     # text
val b = true        # bool
assert(x + 1 == 43)
assert(y > 3.0)
assert(z == "hello" and b)
```

### Function Return Inference

```simple:tag=example-inferred-return
fn double(x: i64):
    x * 2           # Return type inferred as i64

assert(double(21) == 42)
```

A call, a method call, or an `if` or `match` with a value in every branch at the
end gives its type too. When the call at the end returns nothing, the function
returns nothing. In a recursion, the branches that do not lead back give the type. When no type can be found, using the
value is an error that asks for a declared return type.

### Generic Instantiation

```simple:tag=example-generic-inference
fn identity<T>(x: T) -> T:
    x

val n = identity(42)        # T inferred as i64
val s = identity("hello")   # T inferred as text
assert(n == 42)
assert(s == "hello")
```

### Bidirectional Inference

Expected types propagate to expressions:

```simple:tag=example-contextual-types
val numbers: [i32] = [1, 2, 3]       # Array element type inferred as i32 here
val add: fn(i64, i64) -> i64 = \x, y: x + y   # Parameters inferred from type
assert(numbers[1] == 2)
assert(add(2, 3) == 5)
```

### When to Add Annotations

| Context | Annotations |
|---------|-------------|
| Public / exported / cross-module function signatures | Required |
| Struct/class fields, `extern fn` | Required |
| Generic constraints | Required |
| Private function, same-module call sites agree | Optional: inferred, one monomorphic copy |
| Private function, call sites disagree | Optional: implicit generic, instances capped and deduplicated |
| Private function over the instance cap, polymorphic recursion, higher-rank | Required (compile error says "annotate") |
| Local variables (library code) | Recommended |
| Local variables (application code) | Optional |
| Lambda parameters | Contextual |

The private-function rows and the "required" row for public functions are the
owner decision of 2026-11-27 and are **staged: warning first, then error**.
An unannotated parameter is a type variable, not `any`; a type the compiler
cannot determine is a compile error. Inference never crosses a module
boundary, which is why public signatures are annotated. Full rules, error
messages and what is implemented so far:
[no_any_inference_generics.md](../../05_design/language/type_system/no_any_inference_generics.md).

```simple:tag=example-explicit-types
# Explicit for documentation
fn distance(x: f64, y: f64) -> f64:
    (x * x + y * y).sqrt()

# Explicit when needed for a specific type
val bytes: [u8] = [0, 1, 2]      # Need u8, not default i64
assert(bytes[1] == 1)
```

---

## Type Checking

### Running the Type Checker

```bash
simple check src/main.spl             # Check a file
simple check --show-types src/lib.spl # Show inferred types
simple check --verbose src/*.spl      # Verbose with suggestions
```

The standalone type checker is optional -- it only runs when you use `simple check` or `--type-check` flags. The rules under "Current Type Rules" below are separate from that checker and belong to compilation itself; each bullet says whether it is enforced today or staged.

### Forward References

Functions can be called before they are defined:

```simple:tag=example-forward-function
val result = helper()             # helper() defined below -- OK
assert(result == 42)

fn helper() -> i64:
    42
```

### Mutual Recursion

```simple:tag=example-mutual-recursion
fn is_even(n: i64) -> bool:
    if n == 0: true
    else: is_odd(n - 1)

fn is_odd(n: i64) -> bool:
    if n == 0: false
    else: is_even(n - 1)

assert(is_even(4))
assert(is_odd(3))
```

### Optional Chaining Types

```simple:tag=example-optional-types
struct User:
    name: text

fn display_name(user: User?) -> text:
    val name: text? = user?.name
    name ?? "Unknown"

assert(display_name(Some(User(name: "Ada"))) == "Ada")
assert(display_name(None) == "Unknown")
```

---

## `char` and Text Indexing

`char` is a 4-byte Unicode code point value type, written `'x'`. `s[i]` on
`text` yields a `char` (per code point, negative indices from the end, out of
range is a runtime index error). There is no implicit conversion: `c == "7"`
and `c + 1` are compile errors. Convert explicitly with `c.ord()` / `c as i64`
(code point), `c.to_digit()` (`Option<i64>`), `c.to_text()`, and
`char.from_code(n)`. Using `s[i]` where an `i64` is expected is a WARNING now
and an ERROR after phase 3 (staged). See
[ADR-005](../../04_architecture/adr/ADR-005-text-index-yields-char.md).

## Current Type Rules

- `nil` only inside `unsafe:`; use `Option<T>` / `None` (match arm `None:`).
- `any` / `Any` (including `[any]`) and erased access are allowed only inside
  `unsafe` (any `unsafe:` block or `@unsafe` function; no separate capability)
  and in script mode. Script mode is set by file kind and config, not by the
  execution engine: `.shs` / `.sscript` are script by default, `.spl` is
  compiled; a header attribute, CLI flag or `simple.sdn` row overrides, most
  local wins; the interpreter also runs compiled-mode source (as the test
  runner does) under the compiled rules.
  Safe compiled code never uses or produces `any`: where a type cannot be
  determined the result is a compile error, not a fallback. Owner decision
  2026-11-27, staged warning then error. **Not yet enforced in default
  builds:** the self-hosted ban applies only at Robust/Critical strictness and
  the seed has no such diagnostic.
- `if`/`match` arms used as a value must have one type; different types are a
  compile error naming both arms. Int and float arms widen to float. **Not yet
  enforced on the release line:** it lands with stage S1 of the no-`any` plan;
  until then the first arm silently decides the type.
- For mixed data use an `enum` (closed set) instead of `any`. Trait objects
  (`dyn Trait`) are intended for open sets, but the self-hosted compiler
  cannot yet dispatch a trait call with several implementors; do not migrate
  onto `dyn Trait` yet.
- Generics are erased today; there is no monomorphization pass yet. **Decided
  2026-11-27: generics will be fully monomorphized** (one copy per distinct
  type-argument vector), reversing the 2026-10-31 erased-body decision. Until
  that lands, a generic `T` is still a tagged word at run time (design doc §6).
- Non-exhaustive value match: WARNING now, ERROR after phase 3 (staged).

## Union Types

A union type means a value can be one of several types. The `| nil` shapes
below are **compatibility-only** (legacy engine behaviour); a robust public API
uses `Result` or a domain enum — see
[robust_semantic_absence.md](robust_semantic_absence.md).

```simple:skip
type IntOrText = i64 | text
type OptionalInt = i64 | nil

fn divide(a: i64, b: i64) -> i64 | nil:
    if b == 0:
        return nil
    a / b
```

### Pattern Matching on Unions

This example requires an engine that executes union type tests. The phase 1 bootstrap interpreter has incomplete support for `is` on unions.

```simple:skip
fn process_value(value: i64 | text) -> text:
    if value is i64:
        return "Integer: {value}"
    else:
        return "Text: {value}"

fn main():
    assert(process_value(7) == "Integer: 7")
    assert(process_value("queue") == "Text: queue")
```

---

## Intersection Types (Trait Bounds)

Intersection types express "must satisfy all" constraints:

```simple:skip
trait Serializable:
    fn serialize() -> text

trait Comparable:
    fn compare(other: Self) -> i64

fn process<T: Serializable & Comparable>(item: T):
    val json = item.serialize()
    val order = item.compare(item)

type DataStore = Readable & Writable & Closeable
```

---

## Refinement Types

Refinement types add runtime predicates to values:

```text
type PositiveInt = x: i64 where x > 0
type NonEmptyText = s: text where len(s) > 0
type BoundedValue = v: i64 where v >= 0 and v < 100
```

### Usage in Function Signatures

```text
fn sqrt(x: i64 where x >= 0) -> f64:
    math.sqrt(float(x))

fn set_volume(level: i64 where level >= 0 and level <= 100):
    audio.volume = level

fn first<T>(arr: List<T> where len(arr) > 0) -> T:
    arr[0]
```

### Supported Predicates

- **Integer comparisons**: `x > 0`, `x >= 0 and x < 100`
- **Length constraints**: `len(s) > 0`, `len(arr) <= 10`
- **Float comparisons**: `f > 0.0`, `f >= 0.0 and f <= 1.0`

---

## Generics

### Basic Generics

```simple:skip
fn identity<T>(x: T) -> T:
    x

fn pair<A, B>(a: A, b: B) -> (A, B):
    (a, b)
```

### Constrained Generics

```simple:skip
fn compare<T: Comparable>(a: T, b: T) -> i64:
    a.compare(b)

fn sort_and_hash<T: Comparable & Hashable>(items: List<T>):
    items.sort()
    for item in items:
        print item.hash()
```

### Polymorphic Types

```simple:skip
val opt_num: Option<i64> = Some(42)
val opt_str: Option<text> = Some("hello")
```

---

## Newtype Patterns

Use newtypes (via the `unit` keyword) to add semantic meaning and prevent parameter swap bugs.

### When to Create a Newtype

Create a newtype when:
- **Semantic distinction prevents bugs** (Metallic vs Roughness)
- **Values have physical meaning or units** (Milliseconds, ByteCount)
- **Helper methods add domain operations**

```simple:tag=example-queue-configure
unit QueueId: i64 as qid
unit QueueDepth: i64 as qdepth

struct QueueConfig:
    id: QueueId
    depth: QueueDepth

fn configure_queue(id: QueueId, depth: QueueDepth) -> QueueConfig:
    QueueConfig(id: id, depth: depth)

val config = configure_queue(QueueId(value: 7), QueueDepth(value: 64))
assert(config.id.value == 7)
assert(config.depth.value == 64)
```

`QueueId` and `QueueDepth` share an `i64` backing type. The returned record keeps
their distinct nominal types in its `id` and `depth` fields. The interpreter
example checks both payloads using explicit constructors. See the [NVMe queue
configuration source](../../../examples/09_embedded/simpleos_nvme_fw/fw/nvme_queue_config.spl)
and the [unit syntax guide](units.md#2-postfix-literal-syntax) for postfix literals.

The [HIR type-checking SSpec](../../../test/01_unit/compiler/20.hir/hir_import_registration_cov_composite_spec.spl)
checks projected fields from the imported `QueueConfig`. Swapping them produces
`expected QueueId, found QueueDepth` at the first `configure_queue` argument.

### When to Keep Primitives

Keep bare primitives when:
- External specifications require them (JSON, HTTP)
- Generic math operations (`lerp`, `sin`)
- Boolean predicates (`is_empty() -> bool`)
- FFI boundaries
- Collection indexing (`get(index: i64)`)

### Newtype with Helpers

```text
unit Milliseconds: u64 as ms

impl Milliseconds:
    fn from_u64(n: u64) -> Milliseconds:
        return n_ms

    fn value() -> u64:
        return self as u64

    fn to_seconds() -> Seconds:
        return (self.value() / 1000)_s

    fn seconds(n: u64) -> Milliseconds:
        return (n * 1000)_ms
```

### Cross-Module Semantic Wrappers

Use `unit` wrappers directly in public APIs across module boundaries:

```text
# src/demo/user.spl
unit UserId: i64 as uid

pub fn current_user() -> UserId:
    return 7_uid

pub fn bump(user_id: UserId) -> UserId:
    return (user_id.value() + 1)_uid

# app.spl
use demo.user.{UserId, current_user, bump}

fn main():
    val user_id: UserId = current_user()
    print bump(user_id).to_string()
```

This is the supported pattern to give primitive-backed values domain meaning.
Prefer this over claiming built-in primitive redefinition.

### Enum for Finite Modes

Use enums instead of magic numbers:

```simple:tag=example-finite-mode-enum
pub enum ShutdownMode:
    Read
    Write
    Both

impl ShutdownMode:
    fn operation_code(self) -> i64:
        match self:
            case ShutdownMode.Read: 0
            case ShutdownMode.Write: 1
            case ShutdownMode.Both: 2

val read_mode = ShutdownMode.Read
val write_mode = ShutdownMode.Write
val both_modes = ShutdownMode.Both
assert(read_mode.operation_code() == 0)
assert(write_mode.operation_code() == 1)
assert(both_modes.operation_code() == 2)
```

### Naming Conventions for Newtypes

| Suffix | Meaning | Example |
|--------|---------|---------|
| `Count` | Number of items | `ByteCount`, `TokenCount` |
| `Index` | Position in collection | `VertexIndex`, `LightIndex` |
| `Size` | Dimension or capacity | `TextureSize`, `BufferSize` |
| `Id` | Unique identifier | `SessionId`, `StateId` |
| Time units | Duration measure | `Milliseconds`, `Seconds` |

---

## Traits and Implementations

```simple:skip
trait Show:
    fn show() -> text

impl Show for i64:
    fn show() -> text: "integer"

# The type checker prevents duplicate implementations
```

---

## Type Aliases

```simple:skip
type Point2D = Point                  # Type alias
alias Optional = Option               # Class alias
```

---

## Error Messages

### Type Mismatch

```
Type error: Expected i64, Found text
```

### Undefined Identifier

```
Type error: Undefined identifier 'foo'
Hint: Check if 'foo' is imported or defined
```

### Occurs Check Failed

Indicates an infinite type (e.g., `T = List<T>`). Simplify recursive type definitions or add explicit annotations.

---

## Best Practices

1. **Let inference work** -- add annotations only when needed for clarity or disambiguation
2. **Use refinement types for input validation** instead of manual checks scattered in function bodies
3. **Prefer union types** (`i64 | nil`) over custom wrapper classes for optional values
4. **Use intersection types** (`Serializable & Comparable`) for multiple trait bounds
5. **Create newtypes for domain concepts** that prevent parameter confusion, not for wrapping all primitives
6. **Use pattern matching** to handle all enum/option cases instead of `.unwrap()`
