# Simple Language Syntax Guide

This guide covers core syntax elements: constructors, methods, lambdas, collections, and special blocks.

Run the examples with `simple test --sdoctest doc/07_guide/language/syntax.md --mode=interpreter --no-db`. `sdoctest` blocks compare displayed output. `simple` blocks run as programs. `text` and `simple:skip` blocks are illustrative excerpts.

---

## Variables and Bindings

```text
val name = "Alice"                    # Immutable (preferred)
var count = 0                         # Mutable

val x: i32 = 42                       # Explicit type annotation
```

Use `val name = expression` for immutable bindings. The [quick reference](../quick_reference/syntax_quick_reference.md#short-grammar) tracks the unresolved `:=` shorthand.

---

## Constructors

Simple provides direct construction for plain data types. Use field or positional construction first, then add factory methods only when you need validation or defaults.

### Direct Construction (Primary Pattern)

```sdoctest:tag=example-point-constructors
>>> struct Point:
...     x: i64
...     y: i64
>>> val p1 = Point(3, 4)
>>> val p2 = Point(x: 10, y: 20)
>>> print p1.x
3
>>> print p2.y
20
```

This works immediately without any `impl` block. Use named parameters for clarity when you have 3+ fields.

### Static Constructor Methods

Add `fn new()` or other factory methods when you need validation, defaults, or custom logic:

```simple:skip
impl Point:
    fn new(x: i64, y: i64) -> Point:
        return Point(abs(x), abs(y))

    static fn origin() -> Point:
        return Point(0, 0)

    fn from_tuple(t: (i64, i64)) -> Point:
        return Point(t.0, t.1)

val p = Point.new(-3, 4)             # Normalized to (3, 4)
val o = Point.origin()               # (0, 0)
```

**Implicitly static names**: The following function names are automatically treated as static (no `static` keyword needed at module level):
- `new`, `create`, `default`, `init`
- Any name starting with `from_` or `with_`

You can also use explicit `static fn` for maximum clarity:

```simple:skip
impl Point:
    static fn new(x: i64, y: i64) -> Point:
        return Point(x, y)
```

### Validated Constructor

Return `Option` or `Result` when construction can fail. This example checks that the factory accepts ages 0 through 150 and returns `nil` outside that range.

```simple:tag=example-validated-constructor
struct Age:
    value: i64

impl Age:
    static fn new(value: i64) -> Option<Age>:
        if value >= 0 and value <= 150:
            return Some(Age(value: value))
        return nil

fn age_or_invalid(age: Option<Age>) -> i64:
    match age:
        case Some(valid): valid.value
        case nil: -1

assert(age_or_invalid(Age.new(25)) == 25)
assert(age_or_invalid(Age.new(0)) == 0)
assert(age_or_invalid(Age.new(150)) == 150)
assert(age_or_invalid(Age.new(-1)) == -1)
assert(age_or_invalid(Age.new(151)) == -1)
```

### Builder Pattern

Use fluent setters for types with many optional parameters. Start from defaults and pass the configuration returned by one setter to the next.

```simple:tag=example-config-builder
struct Config:
    host: text
    port: i64
    timeout: i64

impl Config:
    static fn default() -> Config:
        return Config(host: "localhost", port: 8080, timeout: 30)

    me with_host(host: text) -> Config:
        self.host = host
        return self

    me with_port(port: i64) -> Config:
        self.port = port
        return self

var defaults = Config.default()
var host_set = defaults.with_host("example.com")
val cfg = host_set.with_port(9000)
assert(cfg.host == "example.com")
assert(cfg.port == 9000)
assert(cfg.timeout == 30)
```

### Constructor Decision Guide

| Situation | Recommended Pattern |
|-----------|-------------------|
| Simple data object | Direct: `Point(3, 4)` |
| Need validation | `fn new() -> Option<T>` or `Result<T, E>` |
| Factory methods | `fn from_string()`, `fn square()` |
| Many optional params | Builder: `fn default()` + `fn with_*()` |
| Inside local scope | Direct construction or explicit `static fn` |

---

## Methods

Simple has three method kinds, distinguished by their relationship to `self`:

### Static Methods (No Self)

Call a static method on the type. Here `Point.origin()` creates a value,
then `sum()` reads the coordinates of the point it is called on.

```sdoctest:tag=example-point-methods
>>> struct Point:
...     x: i64
...     y: i64
>>> impl Point:
...     static fn origin() -> Point:
...         Point(x: 0, y: 0)
...     fn sum() -> i64: self.x + self.y
>>> val origin = Point.origin()
>>> print origin.sum()
0
>>> print Point(x: 1, y: 2).sum()
3
```

### Immutable Methods (fn)

Implicit `self` parameter with read-only access:

```simple:skip
impl Point:
    fn distance_from_origin() -> f64:
        return sqrt(self.x * self.x + self.y * self.y)
```

### Mutable Methods (me)

Use `me` to declare methods that modify `self`. This interpreter example
checks that two calls update a mutable class instance.
[Class instance resolution SSpec](../../../test/01_unit/compiler/interpreter/class_instance_resolution_class_spec.spl)

```simple:tag=example-mutating-class-method
class Counter:
    var count: i64

    static fn new() -> Counter:
        Counter(count: 0)

    me bump():
        self.count = self.count + 1

var c = Counter.new()
assert(c.count == 0)
c.bump()
c.bump()
assert(c.count == 2)
```

The following illustrative excerpt uses the [Point type](#static-methods-no-self).
In an isolated Windows rc.71 interpreter run, calling
`move_by(1, 2)` on a point at the origin failed to resolve `merge` on
`i64` before the updated coordinates could be read.

```simple:skip
impl Point:
    me move_by(dx: i64, dy: i64):
        self.x = self.x + dx
        self.y = self.y + dy
```

### Calling Syntax

Use `Point.origin()` for a static method, `p.sum()` to read the instance
and `c.bump()` to update a mutable instance.

---

## Functions

The last expression can supply the return value. A function that only
prints can omit a return type.

```sdoctest:tag=example-function-forms
>>> fn square(x: i64) -> i64:
...     x * x
>>> print square(6)
36
>>> fn greet(name: text):
...     print "Hello, {name}!"
>>> greet("Ada")
Hello, Ada!
```

In a function returning `Result`, postfix `?` unwraps an `Ok` value and
returns an `Err` to the caller before the remaining statements run. The
[interpreter spec](../../../test/01_unit/bugs/result_interpret_lane_spec.spl)
checks both paths.

```sdoctest:tag=example-result-propagation
>>> fn half(n: i64) -> Result<i64, text>:
...     if n % 2 == 0:
...         return Ok(n / 2)
...     Err("odd: {n}")
>>> fn via_try(n: i64) -> Result<i64, text>:
...     val h = half(n)?
...     Ok(h + 100)
>>> fn show_result(result: Result<i64, text>):
...     match result:
...         case Ok(value): print "Ok: {value}"
...         case Err(error): print "Err: {error}"
>>> show_result(via_try(10))
Ok: 105
>>> show_result(via_try(7))
Err: odd: 7
```

---

## Lambda Expressions

Simple supports three equivalent lambda syntaxes:

| Syntax | Example | Style |
|--------|---------|-------|
| `fn():` | `fn(x): x * 2` | Function-like |
| `\:` | `\x: x * 2` | Concise |
| `_` placeholder | `_ * 2` | Shortest |

Use `\_:` as the canonical compact callback form when the argument is ignored
but the higher-order call still needs a function:

```text
val separators = headers.map(\_: "---")
val no_op = future.then(\_: ())
```

### fn() Syntax

```simple:skip
val doubled = numbers.map(fn(x): x * 2)
val evens = numbers.filter(fn(x): x % 2 == 0)

# No parameters
val supplier = fn(): 42

# Multi-line body
val transform = fn(x):
    val step1 = x * 2
    val step2 = step1 + 10
    step2
```

### Backslash Syntax

```text
val doubled = numbers.map(\x: x * 2)
val add = \x, y: x + y
```

### Placeholder Syntax

`_1` denotes the first callback argument. Pass the same increment operation
as a placeholder, an explicit lambda and a named function. Here the
parameter type specifies a callback that takes and returns an `i64`.

```sdoctest:tag=example-typed-callback
>>> fn apply_typed(f: fn(i64) -> i64, x: i64) -> i64: f(x)
>>> fn increment(x: i64) -> i64: x + 1
>>> print apply_typed(_1 + 1, 4)
5
>>> print apply_typed(\x: x + 1, 4)
5
>>> print apply_typed(increment, 4)
5
```

With the parameter types omitted, the three calls still agree.

```sdoctest:tag=example-inferred-callback
>>> fn apply_untyped(f, x): f(x)
>>> fn increment(x: i64) -> i64: x + 1
>>> print apply_untyped(_1 + 1, 7)
8
>>> print apply_untyped(\x: x + 1, 7)
8
>>> print apply_untyped(increment, 7)
8
```

Use `_2` only when the caller supplies a second argument. Subtraction
makes the argument order visible.

```sdoctest:tag=example-two-placeholders
>>> fn combine(f: fn(i64, i64) -> i64, x: i64, y: i64) -> i64: f(x, y)
>>> print combine(_1 - _2, 9, 4)
5
>>> print combine(_2 - _1, 9, 4)
-5
```

These examples print the result of the call directly. In the Windows
rc.71 interpreter, a function returning `"next={f(n)}"` printed the
braced expression literally for `f = _1 + 1` and `n = 10`. The
[callback regression spec](../../../test/01_unit/language/placeholder_lambda_fn_param_value_spec.spl)
covers calls through user-defined functions.

### Closure and Nesting

The returned function captures `x`. It still has that value when called
after `make_adder` returns.

```sdoctest:tag=example-returned-closure
>>> fn make_adder(x: i64) -> fn(i64) -> i64:
...     return fn(y): x + y
>>> val add_5 = make_adder(5)
>>> print add_5(3)
8
```

---

## Char Literals and Text Indexing

```text
val c = '7'                        # char literal (exactly one scalar or escape)
val re = r"[a-z]+\d{2,3}"          # raw text: r"..." (single quotes are char-only)
# if c: ...                        # type error; write c != '\0'
"72"[0] == '7'                   # s[i] yields char
"72"[0].ord()                     # 55
```

Single quotes mean only `char`: one Unicode scalar (1-4 UTF-8 bytes) or one
escape. Text forms are `"..."` (interpolating), `r"..."` / `r"""..."""` (raw) and
`"""..."""` (multi-line, literal braces). A decomposed `e` + U+0301 or a ZWJ
emoji is several scalars, so it is text, not a char. `s[i]` indexes by code
point; `.byte_len()` / `byte_at` are byte-level.

See [ADR-005](../../04_architecture/adr/ADR-005-text-index-yields-char.md) and
the quick reference for conversions and the staged warning. The lexer switch
(old multi-scalar `'...'` raw strings become errors) lands after the stage3
self-build passes; write `r"..."` now.

## Checked text literals and attribute tags

**Language specification amendment · active pilot contracts on `release/1.0.0`.** Rollout policy, migration telemetry, and architecture details are documented in the [implementation plan](../../03_plan/language/checked_text_literals_and_tags.md) and [Carbon review](../../03_plan/language/checked_text_literals_and_tags_carbon_review_replan_2026-12-10.md).

### Text literal expressions

1. A checked text literal consists of one admitted text-literal token immediately followed by an underscore and a suffix identifier, as in `"127.0.0.1"_ip`, `"127.0.0.1"_ipv4`, `"::1"_ipv6`, or `"assets/icon.png"_file`. The suffix uses the same identifier and adjacency conventions as postfix units. Whitespace or a comment ends the token sequence for this purpose. Numeric units retain their existing input kind (`"numeric"`) and rules.
2. The frontend first applies the ordinary quoting, escape and interpolation rules. Each `SuffixRegistry` binding (`compiler.common.suffix_registry`) declares `input_kind`, `admits_raw`, and `admits_multiline`. Their decoded content must be static. A char, concatenation, variable, triple-quoted string (unless admitted), or text containing a Simple interpolation expression (`{expr}`) cannot supply a checked text literal. A validator can give braces in decoded raw text its own domain-specific meaning.
3. Resolve the pair `(input_kind, suffix)` through `resolve_checked_visible`. Each binding identifies its `value_type`, `grammar_version`, `validator_id`, and `const_repr_kind`. An unbound suffix is an error. Two visible competing bindings trigger an ambiguity error naming both owners instead of picking a first match or capitalizing the suffix into a constructor. The existing `_path` contracts for `Path` and `LazyPathTemplate` retain their admitted forms and resolution behavior.
4. For every admitted literal in active source subject to semantic checking, validate decoded bytes before dead-code elimination (`E_INVALID_LITERAL_FORMAT`). Success lowers to a typed constant (`IpAddr.V4(Ipv4Addr(octets: ...))`, `IpAddr.V6(Ipv6Addr(octets: ...))`, `Ipv4Addr`, `Ipv6Addr`, or `Path`). Failure is a compile error in Dev, Debug and Release — including inside untaken branches (`if false:`). Run `simple check --check-literals` to execute active-target literal and attribute-tag checks without code generation.
5. Ordinary constructor overload resolution takes place first. Dynamic input goes through explicit fallible parsers sharing the same validation core in `std.common.net.addr`: `IpAddr.parse(s) -> Result<IpAddr, IpParseErr>`, `Ipv4Addr.parse(s) -> Result<Ipv4Addr, IpParseErr>`, and `Ipv6Addr.parse(s) -> Result<Ipv6Addr, IpParseErr>`.
6. Compiling or executing an admitted checked literal never performs filesystem I/O, DNS lookups, or host environment reads. `"..."_file` validates lexical rules only (non-empty, no embedded NUL bytes; opening the resulting `Path` remains fallible).

### Attribute arguments

The declaration schema of an attribute parameter (`compiler.common.attributes`) determines whether its argument denotes a closed domain tag, an extensible pass-through tag, free text, or an ordinary expression.

- **Closed domains (`AttrTagDomainKind.Closed`):** `@repr(C|packed|transparent|align)`, `@export(C)`, `@target(avx512|avx2|sse4_2|...)`, `@must`/`@prefer`/`@error_not`/`@warn_not`, and `@task(latency_hint: interactive|throughput|background)`. Bare identifiers denote case-sensitive domain members (lexical variables never shadow them). Unknown tags emit `E_UNKNOWN_TAG` with typo suggestions; syntactically valid target features unavailable for the active target triple emit `E_UNSUPPORTED_TARGET_FEATURE`.
- **Extensible pass-through metadata (`AttrTagDomainKind.ExtensiblePassThrough`):** `@plugin_meta` and `@metadata` preserve unknown tags in `Dev`/`Debug` with compatibility warning `W_UNKNOWN_TAG`, and require either a known consumer or an explicit `AttrTagAllowance(domain, member)` under `Release` or the `reliable` strictness tier.
- **Migration & EasyFix (`SPL-TAG-001`):** Dual readers (`layout_attrs`, `decl_attrs`, `sffi_lint`, `mdsoc_plus_ecs_advisory`) accept both canonical `@repr(C)`/`@export(C)` and legacy `@repr("C")`/`@export("C")`. Quoted known tags emit `SPL-TAG-001` (`quoted_attribute_tag`) with a safe EasyFix rewrite to bare spelling; quoting never admits an invalid closed-domain tag, and free-text/expression arguments (e.g., `@export(C, name: "my_sym")`, `@deprecated("...")`) remain unchanged.

## String Interpolation

```text
print "Hello, {name}!"               # Default: interpolated
print r"raw: \d+"                     # Raw string (no interpolation)
```

An Optional interpolates **bare**: `{x}` prints the payload when present and
`nil` when absent. This covers `d.get(k)`, `.ok()` / `.err()` and typed `T?`.
The debug form `{x:?}` prints the Option itself: `Option::Some(v)` /
`Option::None`. For a non-Optional, `{x:?}` prints the same as `{x}`.
(Owner decision 2026-12-05.)

```text
val v: i64? = Some(3)
print "{v} {v:?}"                     # 3 Option::Some(3)
print "{d.get(\"missing\")}"          # nil
```

`:?` is recognized only when the region does not already parse as an
expression, so `{a ?? b}`, `{Color::Red}` and `{xs[1:]}` are unchanged. It is
the only format spec. Others (`{x:.2}`) stay literal text with warning
W-STR-BRACE-001. The parser records it as `Interpolation.has_format` /
`format: "?"`. Native lowering reads it in `lower_string_interpolation`
(`src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`), and the
interpreter reads it in `eval_interpolated_string`.

`{{` / `}}` in a plain `"..."` literal collapse to one brace. That escape is
kept, but each such literal warns W-STR-BRACE-002 (line/column named): write
literal brace text (JSON, CSS) as `r"..."` or `"""..."""` instead.

System path variables use deferred templates. This illustration uses the shared
API to resolve a host-dependent path.

```text
use std.nogc_sync_mut.env.system_location.{LazyPathTemplate}

var location = LazyPathTemplate.new(r"{sys:user_cache}/my-app")
val path = location.resolve()?
```

Raw input preserves `{sys:...}` until resolution. Construction is inert and
the first resolution applies application override, `SIMPLE_SYS_*`, OS-standard
variable, then platform fallback precedence. See the
[lazy system path architecture](../../04_architecture/lazy_system_path_variables.md#decision).
The future `_path` suffix and contextual `Path` conversion must lower to this
representation and preserve the template until resolution.

---

## Pattern Matching

```simple:skip
match value:
    Some(x): process(x)
    None: handle_missing()

match shape:
    Circle(r): pi * r * r
    Rectangle(w, h): w * h
```

**Exhaustiveness of value matches.** A `match` used as a value (assigned,
passed, returned, or the implicit return of a non-unit function) must be
exhaustive, or it is a compile-time error `E-MATCH-NONEXHAUSTIVE-VALUE`.
Exhaustive means: an unguarded `_`/binder arm, or all enum variants (payload
arms with irrefutable sub-patterns), or `true`+`false`, or `Some`+`None`, or
`Ok`+`Err`. Literal scrutinees (`int`, `float`, `text`, `char`) always need
`_`. Statement matches are unaffected. Staged: currently a warning by default
(`SIMPLE_VALUE_MATCH_EXHAUSTIVENESS=error` to enforce). Full rule:
`doc/05_design/exhaustive_value_match.md`.

```simple:skip
val n = match s:          # error without the `_` arm
    case "a": 1
    case _: panic("unexpected: " + s)
```

---

## Optional Chaining and Coalescing

See the [display name example](../quick_reference/syntax_quick_reference.md#optional--null-handling)
for both the present and absent cases.

```simple:skip
user?.name                            # Optional chaining
user?.profile?.email                  # Chained navigation
name ?? "Anonymous"                   # Nil coalescing
user?.name ?? "Unknown"               # Combined
```

A coalescing fallback can return early from the function. When the lookup
returns a value, the function uses that value and continues.

```sdoctest:tag=example-coalescing-early-return
>>> fn lookup(present: bool) -> i64?:
...     if present:
...         return 7
...     nil
>>> fn coalesce_return(present: bool) -> i64:
...     val v = lookup(present) ??
...         return -1
...     v * 10
>>> print coalesce_return(true)
70
>>> print coalesce_return(false)
-1
```

---

## Comprehensions

```text
[for x in 0..10 if x % 2 == 0: x]           # List comprehension
[for x in items: x * 2]                      # Map-style
[for x in items if x > 0: x]                 # Filter-style
```

---

## Operators

| Operator | Purpose | Example |
|----------|---------|---------|
| `\|>` | Pipe | `data \|> transform \|> display` |
| `>>` | Compose | `parse >> validate >> save` |
| `~>` | Layer connect | Neural network layers |
| `**` | Power | `2 ** 10` |
| `?` | Error propagation | `file_read(path)?` |
| `m{ }` | Math block | `m{ x^2 + y^2 }` |

---

## Collection Literals

### Arrays

This interpreter SDoctest shows zero-based indexing.

```sdoctest:tag=example-array-literals
>>> val nums = [1, 2, 3]                 # Array<i64>
>>> val empty: [i64] = []                # Empty array with type
>>> print nums[1]
2
```

### Dictionaries

This illustrative literal shows dictionary syntax with mixed value types.

```text
val data = {"key": "value", "count": 42}
```

### Sets

```text
val nums = s{1, 2, 3}               # Set<i64>
val words = s{"hello", "world"}      # Set<text>
val empty: Set<i64> = s{}            # Empty set (type annotation required)
```

Sets automatically deduplicate elements:

```text
val nums = s{1, 2, 2, 3}            # Only {1, 2, 3}
```

#### Set Operations

```text
val a = s{1, 2, 3}
val b = s{2, 3, 4}

val union = a.union(b)               # {1, 2, 3, 4}
val common = a.intersect(b)          # {2, 3}
val diff = a.diff(b)                 # {1}
val sym = a.sym_diff(b)              # {1, 4}

if a.has(2):
    print "Found"
```

---

## Generic Types

```simple:tag=example-generic-container
struct Container<T>:
    value: T

impl Container<T>:
    static fn of(value: T) -> Container<T>:
        return Container(value: value)

    fn get() -> T:
        return self.value

val int_box = Container.of(42)      # T inferred as i64
val str_box = Container.of("hello") # T inferred as text
assert(int_box.get() == 42)
assert(str_box.get() == "hello")
```

Use angle brackets `<>` for generic type parameters. Use `[]` for array types
and literals:

```text
List<i64>                            # Correct
Option<text>                         # Correct
[i64]                                # Correct array type
```

---

## Enums and Variants

```simple:tag=example-enum-and-option-variants
enum Color:
    Red
    Green
    Blue

fn color_name(color: Color) -> text:
    match color:
        case Color.Red: "red"
        case Color.Green: "green"
        case Color.Blue: "blue"

val present: Option<i64> = Some(42)
val absent: Option<i64> = nil
assert(color_name(Color.Green) == "green")
assert((present ?? 0) == 42)
assert((absent ?? 0) == 0)
```

---

## Traits

This excerpt illustrates multiple trait bounds.

```simple:skip
trait Serializable:
    fn serialize() -> text

trait Comparable:
    fn compare(other: Self) -> i64

# Multiple trait bounds
fn process<T: Serializable & Comparable>(item: T):
    val json = item.serialize()
```

### Default trait methods

The interpreter example calls two inherited defaults and an override on a
concrete receiver. Execution on the admitted release candidate is pending.
[Trait default dispatch SSpec](../../../test/01_unit/compiler/traits/default_trait_dispatch_spec.spl)

```simple:tag=example-trait-default-dispatch
trait ThreeMethods:
    fn m1() -> text:
        "default-m1"
    fn m2() -> text:
        "default-m2"
    fn m3() -> text:
        "default-m3"

struct DispatchTarget:
    n: i64

impl ThreeMethods for DispatchTarget:
    fn m3() -> text:
        "override-m3"

val t = DispatchTarget(n: 1)
assert(t.m1() == "default-m1")
assert(t.m2() == "default-m2")
assert(t.m3() == "override-m3")
```

---

## Lean Verification Blocks

Embed Lean 4 formal proofs directly in Simple source:

```text
lean{
theorem add_comm : forall a b : Nat, a + b = b + a := by
    omega
}

fn add(a: i64, b: i64) -> i64:
    a + b
```

Import external Lean files:

```text
lean import "proofs/math_lemmas.lean"
```

Contracts on `@verify` functions are automatically converted to Lean theorems:

```text
@verify
fn divide(a: i64, b: i64) -> i64:
    in: b != 0
    out(result): result * b == a
    a / b
```

---

## Special Markers

```text
pass_todo                             # Marks unimplemented code
pass_do_nothing                       # Intentional no-op
pass_dn                               # Alias for pass_do_nothing
```

---

## Conditional Compilation

`@cfg(<condition>)` belongs to the one declaration below it. The other
attributes of that declaration may stand in any order, comments may stand
between, and all its `@cfg` lines must be true. When one is false, the
declaration goes together with all its attributes. The declaration must not
stand on the line of its `@cfg`; behind another attribute it may
(`@inline fn first() -> i64: 1`). A `@cfg` must be the first on its line, so
two of them need two lines.

```simple
@cfg(arm64)
@export("read_counter")
fn read_counter() -> i64: 1
```

An empty line after a `@cfg` is an error: it reads like a condition for the
whole file, and it never was one. For several declarations use a block:

```simple
@when(baremetal or simpleos):
fn first() -> i64: 1
fn second() -> i64: 2
@else:
fn first() -> i64: 3
fn second() -> i64: 4
@end
```

Conditions know `or`, `and`, `not`, parentheses, operating systems (`linux`,
`windows`, `macos`, `freebsd`, `simpleos`, ...), architectures (`x86_64`,
`arm64`, `riscv64`, ...) and `feature=<name>`; the full table is at the top of
`src/compiler_rust/parser/src/cond_compile.rs`. `baremetal` means a target
without an operating system and is false for SimpleOS targets. A word that is
not in the table is an error.

Directives are found line by line, before the text is split into words. A line
inside a `"""` text that starts with `@cfg(` or `@when(` counts as one too.

## Struct, Class, and Type Aliases

In this interpreter example, assigning to a class field through a function
parameter changes the caller's instance. Assigning to a local struct copy
leaves the caller's value intact.
[Class reference and struct copy SSpec](../../../test/01_unit/compiler/interpreter/class_ref/class_ref_alias_shapes_spec.spl)

```simple:tag=example-class-reference-struct-copy
class Cell:
    v: i64

struct Pt:
    x: i64

fn set_v(c: Cell, n: i64):
    c.v = n

fn set_struct(p: Pt):
    var q = p
    q.x = 9

val c = Cell(v: 0)
set_v(c, 5)
assert(c.v == 5)

val p = Pt(x: 1)
set_struct(p)
assert(p.x == 1)
```

These illustrative declarations show a struct, a class, and two aliases.

```simple:skip
struct Point:                         # Value type
    x: i64
    y: i64

class Person:                         # Reference type
    name: text
    age: i64

type Point2D = Point                  # Type alias
alias Optional = Option               # Class alias
```

Note: Simple does **not** support inheritance. Use composition, traits, or mixins instead.

---

## Fluent Widget Methods (WidgetNode API)

Phase 3 of the typed-core RFC (`doc/05_design/ui_typed_core_rfc.md`) adds 26 fluent methods on `WidgetNode`. Because chained method calls are currently broken (see `.claude/rules/language.md`), use the intermediate-var pattern — each call on its own line.

### Panel construction example

```simple:skip
use std.ui.{WidgetNode, WidgetKind, LayoutKind, Spacing, SurfaceRole, ThemeRegistry, ThemeId}

fn build_settings_panel(theme: ThemeRegistry) -> WidgetNode:
    val th = theme.get(ThemeId.Obsidian)

    var header = WidgetNode(kind: WidgetKind.Label, layout: LayoutKind.None)
    header = header.label("Settings")

    var body = WidgetNode(kind: WidgetKind.Panel, layout: LayoutKind.Column)
    body = body.padding(th, Spacing.Md)
    body = body.surface_role(th, SurfaceRole.Card)
    body = body.child(header)

    var root = WidgetNode(kind: WidgetKind.Panel, layout: LayoutKind.Column)
    root = root.width(400)
    root = root.height(600)
    root = root.padding(th, Spacing.Lg)
    root = root.child(body)
    return root
```

Each `node = node.method(...)` line reassigns the local `var` — the pattern is identical to the `with_*` free-function helpers but expressed as methods.

### Responsive layout (Phase 6)

```simple:skip
use std.ui.{SizeClass, Orientation}

var node = WidgetNode(kind: WidgetKind.Panel, layout: LayoutKind.Row)
node = node.responsive_layout(SizeClass.Compact, LayoutKind.Column)
node = node.responsive_layout(SizeClass.Regular, LayoutKind.Row)
node = node.show_when_at_least(SizeClass.Compact)
```

### Future chain form (conditional on chain-fix RFC)

Once `doc/05_design/compiler_rfc_method_chain_fix.md` lands, the following will compile:

```simple:skip
# Future only — not available yet
val node = WidgetNode(kind: WidgetKind.Panel, layout: LayoutKind.Column)
    .width(400)
    .padding(th, Spacing.Lg)
    .child(body)
```

The intermediate-var form above will remain valid after the RFC lands.

---

## Enum Literals

Enum variants are qualified today: `WidgetKind.Panel`, `Spacing.Md`, `SurfaceRole.Card`. The compiler does not yet infer the enum type from context. Once `doc/05_design/compiler_rfc_bare_enum_literals.md` lands, bare names will work where the type is unambiguous. Until then, always use the fully-qualified form.
