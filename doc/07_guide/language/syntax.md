# Simple Language Syntax Guide

This guide covers core syntax elements: constructors, methods, lambdas, collections, and special blocks.

---

## Variables and Bindings

```text
val name = "Alice"                    # Immutable (preferred)
name := "Alice"                       # Walrus operator (:= is val synonym)
var count = 0                         # Mutable

val x: i32 = 42                       # Explicit type annotation
```

---

## Constructors

Simple provides direct construction for plain data types. Use field or positional construction first, then add factory methods only when you need validation or defaults.

### Direct Construction (Primary Pattern)

```simple
struct Point:
    x: i64
    y: i64

val p1 = Point(3, 4)                 # Positional arguments
val p2 = Point(x: 10, y: 20)         # Named parameters
```

This works immediately without any `impl` block. Use named parameters for clarity when you have 3+ fields.

### Static Constructor Methods

Add `fn new()` or other factory methods when you need validation, defaults, or custom logic:

```simple:skip
impl Point:
    fn new(x: i64, y: i64) -> Point:
        return Point(abs(x), abs(y))

    fn origin() -> Point:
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

Return `Option` or `Result` when construction can fail:

```simple
struct Age:
    value: i64

impl Age:
    fn new(value: i64) -> Option<Age>:
        if value >= 0 and value <= 150:
            return Some(Age(value))
        return nil

match Age.new(25):
    Some(age): print "Valid: {age.value}"
    None: print "Invalid age"
```

### Builder Pattern

Use fluent setters for types with many optional parameters:

```simple
struct Config:
    host: text
    port: i64
    timeout: i64

impl Config:
    fn default() -> Config:
        return Config(host: "localhost", port: 8080, timeout: 30)

    me with_host(host: text) -> Config:
        self.host = host
        return self

    me with_port(port: i64) -> Config:
        self.port = port
        return self

val cfg = Config.default()
    .with_host("example.com")
    .with_port(9000)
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

```simple
impl Point:
    static fn origin() -> Point:
        return Point(0, 0)

val o = Point.origin()
```

### Immutable Methods (fn)

Implicit `self` parameter with read-only access:

```simple:skip
impl Point:
    fn distance_from_origin() -> f64:
        return sqrt(self.x * self.x + self.y * self.y)
```

### Mutable Methods (me)

Use `me` keyword to declare methods that modify `self`:

```simple:skip
impl Point:
    me move_by(dx: i64, dy: i64):
        self.x = self.x + dx
        self.y = self.y + dy
```

### Calling Syntax

Use dot syntax for all method calls:

```simple
val p = Point.origin()                # Static method
val d = p.distance_from_origin()      # Instance method
p.move_by(1, 2)                       # Mutable method
```

---

## Functions

```simple:skip
fn square(x: i64) -> i64:
    x * x                             # Implicit return (last expression)

fn greet(name: text):
    print "Hello, {name}!"            # No return type = void

fn divide(a: i64, b: i64) -> Result<i64, text>:
    if b == 0:
        return Err("division by zero")
    Ok(a / b)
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

```text
items.map(_ * 2)                      # Single parameter
items.map(_1 + _2)                    # Numbered placeholders
words.map(&:len)                      # Method reference
```

### Closure and Nesting

```simple
fn make_adder(x: i64):
    return fn(y): x + y               # Captures x from outer scope

val add_5 = make_adder(5)
val result = add_5(3)                 # 8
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

**Language specification amendment · proposed for package opt-in.** These rules apply once a package selects the checked-literal contract and the toolchain admits the corresponding suffix or attribute parameter. Examples below describe the proposed contract. Rollout criteria and backend requirements are in the [implementation plan](../../03_plan/language/checked_text_literals_and_tags.md).

### Text literal expressions

1. A checked text literal consists of one admitted text-literal token immediately followed by an underscore and a suffix identifier, as in `"127.0.0.1"_ip`. The suffix uses the same identifier and adjacency conventions as postfix units. Whitespace or a comment ends the token sequence for this purpose. Numeric units retain their existing input kind and rules.
2. The frontend first applies the ordinary quoting, escape and interpolation rules. A binding declares which double-quoted, raw or multiline text forms it admits. Their decoded content must be static. A char, a concatenation, a variable, or text containing a Simple interpolation expression cannot supply this literal form. A validator can give braces in decoded raw text its own domain-specific meaning.
3. Resolve the pair (text input kind, suffix name) through the declarations visible in the source module. Each binding identifies its result type, grammar and validator. An unbound suffix in checked syntax is an error. Two visible competing bindings are an ambiguity error naming both owners. A compiler must not infer a constructor by capitalizing a suffix. The existing `_path` contracts for filesystem paths and lazy system-location templates retain their admitted forms and resolution behavior.
4. For every admitted literal in active source subject to semantic checking, validate the decoded text before dead-code elimination. Success produces the declared typed constant. Failure is a compile error in Dev, Debug and Release, including in an ordinary untaken branch. Target/configuration-excluded source follows the existing compilation rules. Diagnostics identify the failing portion of the source literal when available.
5. Ordinary constructor overload resolution takes place first. A direct call such as `IpAddr("127.0.0.1")` has these literal semantics only if the selected declaration explicitly exposes the same pure, constant-representable construction contract and returns the declared type. All other calls have their declared effects, result types and failure behavior. Dynamic input goes through an explicit fallible parsing API such as the proposed `IpAddr.parse(s) -> Result<IpAddr, ParseErr>`.
6. An admitted constant must preserve observable type, value, representation contract and ownership on each supported execution lane. Compiling or executing that literal must never open a file, resolve a host name or consult the build host's environment. An admitted file-path literal proves only its specified lexical rules. Opening the resulting path remains fallible.

### Attribute arguments

The declaration of an attribute parameter determines whether its argument denotes a tag, text, or an ordinary expression. In a tag position, a bare identifier such as `avx512` in `@target(avx512)` denotes a case-sensitive member of that parameter's declared domain. Lexical variables cannot shadow it. This syntax introduces no general unqualified enum lookup. Lookup of a known tag and validation of its support on the selected target are separate checks.

A closed domain rejects an unknown member in every build mode. A domain that affects execution, ABI, code generation or correctness must have a known consumer for each accepted value. Only explicitly extensible, pass-through metadata may carry an unknown tag. Dev/Debug issue a compatibility warning for that case. Release or the reliable strictness tier requires either a known consumer or an explicit allowance for that domain and that member. An allowance authorizes opaque preservation only. It cannot enable executable semantics or satisfy a verification obligation.

During migration a quoted spelling in a tag position passes through the same lookup. Quoting cannot admit an invalid closed-domain tag. Before opt-in, pre-existing calls follow their established contract. Attributes declared with a free-text or expression parameter continue accepting their declared argument forms.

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

System path variables are a separate deferred template domain, not ordinary
string interpolation. The current shared API is:

```simple
use std.nogc_sync_mut.env.system_location.{LazyPathTemplate}

var location = LazyPathTemplate.new(r"{sys:user_cache}/my-app")
val path = location.resolve()?
```

Raw input preserves `{sys:...}` until resolution. Construction is inert and
the first resolution applies application override, `SIMPLE_SYS_*`, OS-standard
variable, then platform fallback precedence. See
`doc/04_architecture/lazy_system_path_variables.md`. The future `_path` suffix
and contextual `Path` conversion must lower to this same representation; they
must not first create an eagerly interpolated `text`.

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

```simple:skip
user?.name                            # Optional chaining
user?.profile?.email                  # Chained navigation
name ?? "Anonymous"                   # Nil coalescing
user?.name ?? "Unknown"               # Combined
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

```simple
val nums = [1, 2, 3]                 # Array<i64>
val empty: [i64] = []                # Empty array with type
```

### Dictionaries

```simple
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

```simple
struct Container<T>:
    value: T

impl<T> Container<T>:
    static fn new(value: T) -> Container<T>:
        return Container(value: value)

    fn get() -> T:
        return self.value

val int_box = Container.new(42)      # T inferred as i64
val str_box = Container.new("hello") # T inferred as text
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

```simple
enum Color:
    Red
    Green
    Blue

val opt = Some(42)
val none = nil
```

---

## Traits

```simple:skip
trait Serializable:
    fn serialize() -> text

trait Comparable:
    fn compare(other: Self) -> i64

# Multiple trait bounds
fn process<T: Serializable & Comparable>(item: T):
    val json = item.serialize()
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

## Struct, Class, and Type Aliases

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
