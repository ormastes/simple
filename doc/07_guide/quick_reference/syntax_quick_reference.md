# Simple Language Syntax Quick Reference

**Last Updated:** 2026-05-29

A concise reference for the canonical public Simple syntax. Legacy or parser-compatibility forms are called out explicitly instead of being presented as current style.

See the [keyword tiers](../../06_spec/grammar/tier_keywords.sdn) for the grammar registry's keyword classification.

Run this page's executable examples with `simple test --sdoctest doc/07_guide/quick_reference/syntax_quick_reference.md --mode=interpreter --no-db`. `sdoctest` blocks compare the displayed results. `text` blocks illustrate syntax, including excerpts that need surrounding code or a particular compiler route.

---

## Table of Contents

- [Variables](#variables)
- [Ownership Capabilities (`iso`/`mut`)](#ownership-capabilities-isomut)
- [Short Grammar](#short-grammar)
- [Type & Function Aliases](#type--function-aliases)
- [Lazy Imports (`use lazy`)](#lazy-imports-use-lazy)
- [Strings](#strings)
- [Numbers](#numbers)
- [Collections](#collections)
- [Slicing & Indexing](#slicing--indexing)
- [Comprehensions](#comprehensions)
- [Optional & Null Handling](#optional--null-handling)
- [Functions](#functions)
- [Pattern Matching](#pattern-matching)
- [Control Flow](#control-flow)
- [Operators](#operators)
- [Pipeline Operators](#pipeline-operators)
- [Tensor & Matrix Operators](#tensor--matrix-operators)
- [Ranges](#ranges)
- [Resource Cleanup](#resource-cleanup)
- [Traits](#traits)
- [Visibility & Friend Access](#visibility--friend-access)

---

## Short Grammar

Simple supports compact expression forms that are intended to replace boilerplate,
not clarity. Prefer them for small, local, single-expression transformations:

```text
fn double(x: i64) -> i64: x * 2
items.map(_ * 2)
items.zip(other).map(_1 + _2)
items.map(\_: 0)  # canonical compact form for ignored callback arguments
words.map(&:len)
[for x in items if x > 0: x * x]
user?.name ?? "Anonymous"
```

Runtime notes:

- `|>` pipe-forward and `>>` composition work in interpreter mode, including placeholder-lambda forms (`5 |> (_1 * 3)`). Native (compiled) support must still be proven with `SIMPLE_NO_STUB_FALLBACK=1`.
- `:=` is documented as a walrus-style `val` shorthand in older guidance, but current executable coverage does not prove the actual token. Use `val name = expr` until parser/runtime tests pass.
- Keep `\_:` for constant callbacks that must still be functions, such as `headers.map(\_: "---")`; replacing them with the constant expression would change the value passed to the higher-order call.
- Compare [placeholder callbacks](../language/syntax.md#placeholder-syntax) with explicit lambdas and named functions through both annotated and unannotated parameters.
- Use explicit lambdas or helper functions once the expression has side effects, nested decisions, or non-obvious runtime behavior.

---

## Variables

```sdoctest:tag=example-bindings
>>> val name = "Alice"
>>> var total: i64 = 0
>>> total = total + 42
>>> print name
Alice
>>> print total
42
```

### Type Annotations, Inference and `any`

Annotate public signatures. A [type alias](#type-alias) can name the units
used by both the parameter and the return value.

```sdoctest:tag=example-type-alias
>>> type Distance = i64
>>> pub fn double_distance(d: Distance) -> Distance: d * 2
>>> val meters: Distance = 7
>>> print double_distance(meters)
14
```

The output checks the calculation. The following [annotation rules](../../05_design/language/type_system/no_any_inference_generics.md)
are staged for warnings first and errors later (owner decision 2026-11-27).

```text
val name: text = "Alice"            # locals: annotation optional, type inferred
var count = 0                        # i64

pub fn area(w: f64, h: f64) -> f64:  # pub / cross-module: annotate params + return
    w * h

fn half(x):                          # private: inferred from body + same-module calls
    x / 2.0                          # -> one copy, f64 -> f64

fn first(xs):                        # private, called with [i64] and [text]:
    xs[0]                            # implicit generic (capped number of instances)
```

| Where | Rule |
|-------|------|
| Body locals | inferred |
| `pub` / exported / cross-module functions, fields, `extern fn` | must be annotated |
| Private function, call sites agree | inferred, one monomorphic copy |
| Private function, call sites disagree | implicit generic, instances capped and deduplicated |
| Over the cap, polymorphic recursion, higher-rank | compile error: annotate |
| `if`/`match` arms of different types | compile error naming both arms (int/float arms widen to float); lands with plan stage S1 |
| Type cannot be determined | compile error, never a fallback to `any` |
| `any`, `[any]` | only inside `unsafe` and in script mode |

An unannotated parameter is a type variable, **not** `any`. For mixed data use
an `enum` (closed set of cases). Trait objects (`dyn Trait`) are the intended
answer for an open set, but the self-hosted compiler cannot yet dispatch a
trait call with several implementors, so do not migrate onto `dyn Trait` yet.
`unsafe` means any `unsafe:` block or `@unsafe` function; no extra capability
is needed. **Script mode is a property of the source file, set by file kind
and config, not by how the file is run:** `.shs` and `.sscript` are script by
default, `.spl` is compiled (even with top-level statements); a file-header
attribute, CLI flag or `simple.sdn` row can change it, most local wins. The
interpreter also runs compiled-mode source, as `bin/simple test` does, and
applies the compiled rules to it. A module a script imports is still checked
as safe code. Generics are being moved to per-type copies (monomorphization).
Precedence: `@source_mode(...)` in the file header, then `--source-mode`, then
`simple.sdn` `[source_mode]`, then file kind. Spec files (`*_spec.spl`) and
examples are compiled mode. None of this is enforced in default builds yet
(the arm rule lands with plan stage S1); see the design doc §3.2, §6 and §12.

**One function per name.** A module has one top-level function per name,
whatever the parameters: there are no overloads. Use a default parameter, a
second name or a generic instead. Both the self-hosted compiler and the seed
refuse a second top-level function of the same name by default and name both
places (`file:line` / line numbers); `SIMPLE_DUPLICATE_FUNCTION_CHECK=warning`
warns instead and `off` suppresses the check. `@when` / `@cfg` variants, a
forward declaration and an `extern fn` beside a definition are fine.

**One name from two star imports.** When `use a.*` and `use b.*` both define a
name, the file may import both, but has to say which one it means as soon as it
uses the name: `use b.{pick}`. The self-hosted compiler refuses unfrozen uses
with `E-HIR-IMPORT-NAME-002` (and warns with `W-HIR-IMPORT-NAME-002` on frozen
legacy paths). The core interpreter and `simple lint` (`star_import_ambiguity`)
warn with `W-HIR-IMPORT-NAME-002`, and `SIMPLE_DUPLICATE_FUNCTION_CHECK=error`
refuses the call in the core interpreter. The seed refuses such a call. An own
definition or a named import decides, `pub` wins over a name without it, and
one definition by two routes is fine.

---

## Ownership Capabilities (`iso`/`mut`)

The [memory design](../../05_design/language/misc/memory.md) uses `&T`
for a unique pointer, `*T` for a reference-counted shared pointer and
`-T` for a weak pointer. It does not define `&mut`. The proposed
conversion from unique to shared consumes the unique owner and disallows
the reverse conversion. Check the target profile before relying on these
rules.

```text
val x: iso i64 = 5   # isolated / move-only capability
val y: mut i64 = 5   # mutable-borrow capability
```

A `mut` parameter is the caller's place: `r.n = 9` and `r.push(9)` arrive there,
and so does `r = ...` for a list, a dictionary or a struct. For any other type
(text, numbers, a class) compiled code changes only the parameter: that is the
warning `W-MUT-PARAM-REPLACE` (the first 10 places are printed,
`SIMPLE_MIR_VERIFY_WARNING_CAP=<n>` more); return the value and assign it at the
call. Only `r: mut i64` (also `f64`, `bool`, `char`) hands the new value back.
`val old = r` before `r = ...` keeps the old list or struct, but shares a
dictionary, which is the same warning if `old` is read later. A record that can
contain itself (`struct Node: kids: [Node]`) is replaced only by a value that
surely does not hold the parameter: literals, constructors, and the parameter's
own fields and elements. Anything else is the error `E-MUT-PARAM-SELF`.

Assigning to a `&mut` parameter replaces the caller's value, for every type. The
self-hosted compiler does not do that for every type yet; until then its warning
`W-MUT-PARAM-REPLACE` names the places where the value is lost.

After transferring an isolated value, read it through its new owner.

```sdoctest:tag=example-ownership-move
>>> val owner: iso i64 = 5
>>> val next_owner: iso i64 = owner
>>> print next_owner
5
```

This output checks the value at the destination. Rejecting a second read
through the original binding requires a separate ownership check. The
[strict no-GC ownership guide](../compiler/strict_nogc_ownership_gate.md)
describes the AOT checker and interpreter preflight. A permissive
bootstrap route may still accept the following invalid use.

```text
fn main():
    val owner: iso i64 = 5
    val next_owner: iso i64 = owner
    print owner   # use after move in a strict ownership context
```

The [ownership preflight spec](../../../test/02_integration/compiler/ownership/hir_ownership_preflight_spec.spl)
checks both a legal branch transfer and an imported use after move on the
selected full CLI.

**Foreign resources:** a raw handle from an `extern fn`/SFFI acquire call
(bare `i64` etc.) should be wrapped in an owning type (a hand-written class
today) rather than threaded through app code unwrapped — `REQ-MC-023` in
`doc/02_requirements/language/mission_critical_profile.md` specifies this as
`critical`-profile-only, warn now / deny at profile v2. Like `iso`/`mut`
above, no checker (`W-MC-RES-001`) exists yet — this is a spec, not an
enforced rule. `resource R` declaration syntax and its HIR metadata parse and
round-trip today (`doc/00_llm_process/feature_expert/resource_ownership/skill.md`),
but those checks alone do not establish production support.
See [Opaque Handle Pattern](../platform/ffi/sffi.md#opaque-handle-pattern) for the
wrapping shape to use today. Two real hand-written examples using that shape:
`Image` (`src/lib/nogc_sync_mut/io/image_sffi.spl`) and `FileLock`
(`src/lib/nogc_sync_mut/sffi/io.spl`) — both a plain `class` with an
invalid-sentinel check and a consuming `close()` guarding against double-close.

---

## Type & Function Aliases

Create alternative names for existing types, classes/structs/enums, and functions. Useful for:
- **API evolution** (keep old names while transitioning)
- **Convenience** (shorter names for frequently-used items)
- **Compatibility** (platform-specific naming)

### Function Alias

```text
# Top-level function alias
fn println = print
fn sum = add
fn total = sum                # Chained alias

# With visibility
pub fn public_add = add

# Method alias inside a class or impl block
impl List:
    fn each = iter
    fn for_each = each
```

Function aliases work with normal calls, chained aliases, generic functions, default/named arguments, callbacks/function values, builtins (`print`, `eprint`, `len`, etc.), and cross-module `pub fn` exports. The target must be a simple identifier (import functions from other modules with `use mod.{name}` before aliasing them). Self-referential or cyclic aliases (`fn a = b; fn b = a`) and unresolved targets produce compile-time errors.

### Type Alias

```text
# Simple type alias (using 'type' keyword)
type Point2D = Point
type StringList = [text]
type ErrorCode = i64

# Generic type aliases
type IntList = List<i64>
type StringMap<V> = Dict<text, V>

# Complex type aliases
type Result<T> = Option<T>
type Handler = fn(Event) -> ()
```

Type aliases can be used in type annotations, struct/class fields, function signatures, constructors (`Point2D(x: 1, y: 2)`), static method receivers (`Point2D.origin()`), and enum variant access (`MyColor.Red`).

**Generic type arg parsing** — calling static methods on a fully-instantiated
generic type (`Map<text, i64>.new()`) now parses correctly in interpreter mode
as of 2026-05-29. The `<…>` is recognised as type arguments, not comparison
operators, when immediately followed by `.`:

```text
val m = Map<text, i64>.new()         # previously failed to parse
val s = Set<text>.new()
val v = Vec<Point>.with_capacity(16)
```

### Class Alias

**Note:** `alias` creates an alternative **name** for an existing class/struct/enum. It is not inheritance. See [Not Part of Simple's Design](#not-part-of-simples-design) for the supported alternatives.

```text
# Class/struct/enum alias (using 'alias' keyword)
alias Optional = Option
alias Vec = Vector

# With visibility
pub alias PublicPoint = InternalPoint

# Generic class alias
alias IntSet = Set<i64>
alias StringMap<V> = Dict<text, V>
```

Class aliases work in type annotations (including applying type arguments to bare generic aliases such as `Optional<i64>`), constructors (`PublicPoint(x: 1, y: 2)`), static method receivers (`PublicPoint.new(...)`), and cross-module `pub alias` exports.

### Deprecation Pattern

```text
# Mark old API as deprecated, provide alias to new one
@deprecated("Use new_func instead")
fn old_func = implementation

fn new_func = old_func  # Non-deprecated alias

@deprecated("Use Point2D instead")
alias OldPoint = Point

# Usage emits a deprecation warning with the configured message
```

**Note:** Aliases are resolved at compile-time to their targets. Cyclic aliases and missing targets are rejected at compile-time.

---

## Lazy Imports (`use lazy`)

```text
use lazy app.tools.heavy.{heavy_fn, HeavyType}
use lazy app.tools.heavy            # namespace: heavy.f()
use lazy app.tools.heavy.*          # glob
```

- Interpreted lanes (the seed with `SIMPLE_EXECUTION_MODE=interpret`, and the
  pure-Simple interpreter): the module is **not opened, parsed or evaluated**
  at import time. It loads on the first use of a name the import binds: a
  call, a constructor, `Type.new()`, `Enum.Variant`, a constant read, or
  `ns.f()`.
- Its top-level code (initializers and statements such as `print`) runs once,
  at that first use, exactly as an eager import would run it. Before first use
  it costs nothing (no parse, no RSS), and an unused lazy import of a broken
  module never fails.
- A load failure (missing file, parse error, unprovided name, a failing
  top-level initializer) is reported at first use, and the same error is
  reported at every later use; the failed initialization is never re-run.
- Name visibility matches the eager `use`: a bare call resolves through the
  module's own named, namespace (`use lazy pkg.m`) and glob imports, and
  through another module's named import of exactly that name. An unknown name
  never loads another module's pending glob or namespace import.
- An importer's use-list error (a private or unprovided name) is reported to
  that importer only; other importers of the module are unaffected.
- An isolated worker thread (`thread_spawn`) gets a copy of the pending lazy
  imports and loads the module on its own first use, into its own copy of the
  module state: a module first used on several workers runs its top-level side
  effects once per worker.
- Once loaded it behaves like an eager `use` (same bindings, same globals).
- JIT lane (the seed's default `run`): the JIT compiles before `main` runs and
  cannot load a module at runtime first use. A `use lazy` is loaded at
  startup, as an eager `use` is, when its importing module names, anywhere
  outside its `use` lines (code, comment or string), an imported name, the
  source name behind an alias (`triple` in `{triple as t3}`) or, for a group,
  the module name; a glob, including the single-segment `use lazy m`, always
  counts. Otherwise it is not flattened, lowered or compiled, and the whole
  closure is loaded eagerly instead when any of these holds:
  - code that `main` can reach names one of those names, a top-level name
    declared anywhere in the part of the lazy target's import tree the closure
    does not already hold, or a method of an `impl`, trait impl or `extend`
    there of a type its module does not declare (with the default methods of
    a trait its module declares). The guard assumes such a method is reached
    only by its bare name; the JIT prune itself keeps every trait-impl method;
  - that part of the tree (read as text, never parsed; comma imports and
    the package siblings a lazy `__init__.spl` pulls in are followed as the
    eager load does) has a function body named like a runtime function
    (`rt_string_len`, ...: codegen-emitted calls bind to it); a foreign impl
    of a trait its module does not declare, or with a method the runtime calls by convention (`__*`,
    `iter`, `eq`, `to_string`, ...; allowed for a trait its module declares
    on a builtin type: a primitive such as `text`, `Option`, `Result`, an
    array or a tuple), a decorated method or a non-method member; a decorated
    default method in a trait its module declares; a `literal fn`; an inline
    `mod x:` body; a global initializer (`val`, `let`, `export`, ... or a bare
    `NAME = value`, its continuation lines included) that is not only
    literals (numbers, plain strings, `true` / `false` / `None` / `nil`, a
    unary minus, list / tuple / dict brackets, earlier literal globals, and
    `T(...)` of a struct or class of the same module with no `new` /
    `__init__` / `init` / `constructor` member, decorator or field default
    that runs code, whose arguments
    are these or the module's function names); a column-0
    line the scan does not recognise (a bodiless `mod a.b` only declares `b`;
    any other top-level statement (a call, `print`, a compound assignment),
    a decorator and an attribute such as `@init` or
    `@export` are skipped, since none of them runs at load on the JIT lane); a
    deprecated `std.ffi` import; an unreadable file; or `use` lines that do
    not parse. A file with a bracket still open at the end does not parse:
    it is read as broken and unused, not as an effect, so it is neither
    loaded nor warned about (trace only). If that eager load fails (a
    deferred module that does not parse), the deferred closure is kept. The
    causes in the file that failed are dropped; if any remain, a warning
    names every one (`file:line`) and the error, otherwise the failure goes
    to the trace only. The reload is all or nothing: when a different unused
    lazy module is the one that fails, the effects the remaining causes
    needed do not run either (todo 916);
  - there is no `main`, or `SIMPLE_JIT_AST_PRUNE=0` (the tree is then not
    scanned).

  `SIMPLE_LAZY_SCAN=full` (the default) does all of the above.
  `SIMPLE_LAZY_SCAN=fast` is an opt-in for speed: it skips the tree scan and
  guards only the names the `use lazy` line binds. It drops every check that
  needs the scan, so an unused lazy module stays deferred, and its load-time
  effects do not run, even when it has a foreign `impl` or trait default
  method reached by method name, a root or runtime-named function, a global
  initializer that runs code, a `T(...)` whose type has a construction hook
  or a field default that runs code, a `literal fn`, an inline `mod` body, or
  text the scan cannot read. It also stops guarding the top-level names of
  that tree, so code that names one of them without importing it no longer
  forces the eager load. Any other value prints a warning and means `full`.

  A nested module's lazy target is still read for signature types. On the
  JIT lane a module's top-level statements other than bare `NAME = value`
  globals do not run, deferred or not.
- Native and compile lanes need the whole closure up front and still load
  `use lazy` eagerly.
- Seed limits: the load is triggered by a failed name lookup, so a local or
  eager definition with the same name wins. A lazy name first used only as an
  assignment target or in a pattern does not trigger the load.

---

## Strings

### String Interpolation (Default)

```text
val name = "world"
val count = 42
print "Hello, {name}!"              # Hello, world!
print "Count: {count + 1}"          # Count: 43
print "Result: {compute()}"         # Expressions allowed

# Optionals print bare: the value, or nil (Ruby-like)
val v: i64? = Some(3)
val n: i64? = None
print "{v} {n}"                     # 3 nil
print "{d.get(k)} {r.ok()}"         # stored value / payload, or nil

# {x:?} is the debug form: the Option itself (Rust {:?}-like)
print "{v:?} {n:?}"                 # Option::Some(3) Option::None
print "{count:?}"                   # non-Optional: same as {count}
```

`:?` is the only interpolation format spec. Others (`{x:.2}`) are not
interpolations: they stay literal text with warning W-STR-BRACE-001. Use
`{{`/`}}` for literal braces. The Rust bootstrap seed does not accept `:?`
yet and still prints a typed `T?` in the Option form.
A `{{`/`}}` escape in a plain `"..."` literal still works but now warns
W-STR-BRACE-002 (warning only, once per literal, with line/column): for literal
brace payloads such as JSON or CSS, prefer `r"..."` or `"""..."""`, where braces
are never collapsed.

### Raw Strings (No Interpolation)

In this interpreter example, the raw string keeps the braces and variable name
literal. [String interpolation SSpec](../../../test/01_unit/compiler/interpreter/string_interpolation_spec.spl)

```sdoctest:tag=example-raw-string-no-interpolation
>>> val value = 7
>>> val raw = r"{value}"
>>> print raw
{value}
```

These excerpts show literal backslashes and multiline forms.

```text
# Raw text is r"..." (single quotes are char-only, see Text Indexing and ADR-005)
val regex = r"[a-z]+\d{2,3}"        # No escaping needed
val path = r"C:\Users\name"         # Backslashes are literal
val pattern = r"no\escape"

# Triple-quoted strings are raw and may span lines
val template = """Hello, {name}
This keeps braces literal."""
val raw_template = r"""C:\temp\{name}"""
```

### Typed String Literals

The checked text pilot registers `_ip`, `_ipv4`, `_ipv6`, and `_file`. Other
text suffixes require registration.

This interpreter example reads the first and last octets of an IPv4 address.
[Checked text literal SSpec](../../../test/03_system/language/policy/checked_text_literals_spec.spl)

```sdoctest:tag=example-checked-ipv4-literal
>>> val address = "10.0.0.1"_ipv4
>>> print address.octets[0]
10
>>> print address.octets[3]
1
```

This interpreter example inspects the path text stored by a `_file` literal.

```simple:tag=example-checked-file-literal
val icon = "nonexistent/../assets/icon.png"_file
assert(icon.path == "nonexistent/../assets/icon.png")
```

### Lazy System Path Templates

The implemented runtime contract uses an inert raw template. Construction does
not read the environment or inspect the platform:

```text
use std.nogc_sync_mut.env.system_location.{LazyPathTemplate}

var cache = LazyPathTemplate.new(r"{sys:compiler_cache}/objects")
val resolved = cache.resolve()?       # first environment/platform access
```

Registered references include `home`, `user_local`, `user_cache`,
`user_config`, `user_data`, `user_state`, `runtime`, `temp`, and
`compiler_cache`. `compiler_cache` honors `SIMPLE_CACHE`; general locations
honor their `SIMPLE_SYS_*` override before OS conventions. Resolved logical
paths always use `/`, including `C:/...` on Windows.

`"{sys:user_cache}/x"_path` and contextual `Path` literals are the canonical
planned surface, but require pure-Simple typed-string parser parity. Until that
gate passes, use the raw `LazyPathTemplate` constructor; an ordinary formatted
string would try to parse `sys:user_cache` as a Simple expression.

---

## Numbers

### Integer Literals

```text
val decimal = 1_000_000             # Underscores for readability
val hex = 0xFF5733                  # Hexadecimal
val binary = 0b1010_0101            # Binary
val octal = 0o755                   # Octal
```

### Float Literals

```text
val pi = 3.14159
val avogadro = 6.022e23             # Scientific notation
val tiny = 1.5e-10
```

### Typed Numbers

```text
val a = 42i32                       # i32
val b = 100u64                      # u64
val c = 3.14f32                     # f32
val d = 2.718f64                    # f64
```

### Unit Literals

```text
val distance = 100_km               # Length
val duration = 2_hr                 # Time
val weight = 5_kg                   # Mass
val discount = 20_pct               # Percentage (stored as 0.2)
```

### Unit Declarations and Constrained Units

Keyword is `unit` only (`newunit` / `newtype` are deprecated spellings and do
NOT take a constraint).

```text
unit FreeBytes: i64 as fbytes                    # nominal unit, optional `as suffix`
unit Speed = Meter / Second                      # declared derived unit

unit Port: u16 as pt where 1 <= self <= 65535    # (a) any predicate on `self`
unit Port: u16 as pt in 1..=65535                # (b) range sugar: same `where`
unit Byte: i64 in 0..256                         #     exclusive upper bound
unit Even: i64 where self % 2 == 0               #     non-range predicate
```

Operators work on the field, equally in the interpreter and in native code. A
`newtype` keeps `*` and `/` of two values as a value of its own type.

| operands | operators | result |
|---|---|---|
| same unit | `+` `-` | that unit |
| same unit | `==` `!=` `<` `<=` `>` `>=` | bool, by the field |
| two units | `*` `/` | the declared derived unit, else the plain number |
| unit and number | `u * n`, `n * u`, `u / n` | that unit |
| unit and a number, bool, text or another unit | `==` `!=` | `false` and `true`, whatever the fields hold; counted as `W-UNIT-EQ-MIXED` in compiled code, later an error: compare `.value` |
| anything else (`u + n`, `u < n`, `u % u`, `n / u`) | | refused; use `.value` |

An operator that the type declares for the kind of operand comes first. Only a
type declared as `unit` or `newtype` has these; a `struct` whose one field is
`value` has none.

A quotient of two integers must be exact: 7 / 2 stops with SPL-UNIT-002.

Both forms register ONE `where` predicate (the range form is rewritten to
`lo <= self and self <= hi`) through the refinement registry.

```text
val p = 70000 as Port        # compile error SPL-UNIT-005 (literal out of range)
val q = Port(70000)          # compile error SPL-UNIT-005
val r = 70000_pt             # compile error SPL-UNIT-005

val a = Port(raw)            # Result<Port, ConstraintError>: Ok(port) / Err(e)
val b = raw as Port          # the unit in range; SPL-UNIT-005 error out of range
```

Predicates may use numbers, `self`, `+ - * / %`, comparisons (chained),
`and` / `or` / `not` and parentheses. The old `# @unit_range X lo..hi`
annotation comment of the SFFI scanner is a deprecated alias of `in lo..=hi`.

---

## Collections

### Arrays/Lists

```text
val nums = [1, 2, 3, 4, 5]
val empty: [i64] = []
val mixed = [1, "two", 3.0]         # Interpreter mode
val more = nums + [6]               # a new list, nums stays as it is
```

`xs = xs + [v]` and `xs += [v]` make a new list, so anyone else who holds the
old list does not see the change. A loop that also passes `xs` on, or that adds
to a list of the module, copies the whole list every round; if nobody else uses
the old list, `xs.push(v)` avoids that.

### Dictionaries

```text
val person = {"name": "Alice", "age": 30}
val scores: {text: i64} = {}
```

### Sets

A set literal starts with `s{` and keeps one copy of each distinct value.
This interpreter example checks the resulting size and membership.

```sdoctest:tag=example-set-literal-membership
>>> use std.nogc_sync_mut.src.set.{Set}
>>> val unique = s{1, 2, 2, 3}
>>> print unique.len()
3
>>> print unique.contains(2)
true
>>> print unique.contains(4)
false
```

### Spread Operator

```text
val a = [1, 2, 3]
val b = [0, ...a, 4]                # [0, 1, 2, 3, 4]

val d1 = {"a": 1}
val d2 = {**d1, "b": 2}             # {"a": 1, "b": 2}
```

### Array Methods (Interpreter)

These excerpts assume an interpreter with array methods. The standalone
Windows rc.71 interpreter could not resolve `map` on an array in an isolated
project, even with a named callback. See [list comprehension](#list-comprehension)
for a self-contained filter and transform.

```text
val nums = [1, 2, 3, 4, 5]
nums.map(_ * 2)                     # [2, 4, 6, 8, 10]
nums.filter(_ > 2)                  # [3, 4, 5]
nums.any(_ > 4)                     # true
nums.all(_ > 0)                     # true
nums.flat_map(\x: [x, x * 10])      # [1, 10, 2, 20, ...]
nums.enumerate()                    # [(0, 1), (1, 2), ...]
```

---

## Slicing & Indexing

### Basic Indexing

```text
val lst = [10, 20, 30, 40, 50]
lst[0]                              # 10 (first)
lst[2]                              # 30 (third)
```

### Negative Indexing

```text
lst[-1]                             # 50 (last)
lst[-2]                             # 40 (second to last)
```

### Slicing

```text
lst[1:4]                            # [20, 30, 40] (index 1 to 3)
lst[:3]                             # [10, 20, 30] (first 3)
lst[2:]                             # [30, 40, 50] (from index 2)
lst[:-1]                            # [10, 20, 30, 40] (all but last)
```

### Slice with Step

```text
lst[::2]                            # [10, 30, 50] (every other)
lst[1::2]                           # [20, 40] (odd indices)
lst[1:5:2]                          # [20, 40] (slice with step)
lst[::-1]                           # [50, 40, 30, 20, 10] (reversed)
```

### String Slicing

```text
val s = "Hello, World!"
s[0:5]                              # "Hello"
s[7:]                               # "World!"
s[-6:-1]                            # "World"
"héllo€"[1..3]                      # "él" once C2 lands (s[a..b] counts code points, like s[i]); bytes until then
"héllo€".substring(1, 3)            # "é" — substring/slice(a, b) are BYTE offsets
```

### Text Indexing and `char` ([ADR-005](../../04_architecture/adr/ADR-005-text-index-yields-char.md))

`s[i]` yields a `char`: a 4-byte Unicode code point value that never
allocates. It is never an integer and never a 1-character `text`.

```text
val s = "72é"
s[0] == '7'                     # char literal: exactly one scalar or escape in single quotes (r"..." is raw text)
s[2] == 'é'                     # per code point, not per byte
s[-1] == 'é'                    # negative index counts from the end
s[0].ord()                          # 55 (code point); same as s[0] as i64
s[0].to_digit()                     # Some(7); 'a'.to_digit() is None
s[0].to_text()                      # "7"
char.from_code(233)                 # 'é'
s.char_code_at(0)                   # 55 (kept)
s.byte_at(2)                        # 195 (u8, O(1))
for c in s.chars(): use(c)          # O(n) iteration yielding char
s[0..2]                             # "72" (slices stay text)
s[99]                               # PANIC-W-INDEX: unproven index (ADR-006); use s.char_at_checked(i) ?? c
s.char_at(99)                       # "" (char_at keeps its over-run policy)
```

- `c == "7"` and `c + 1` are compile errors: compare with `'7'` or use
  `c.to_text()` / `c.ord()`.
- **Staged:** using `s[i]` where an `i64` is expected is a WARNING now and an
  ERROR after phase 3. `s[i]` is O(1) on ASCII text and O(i) otherwise, so
  use `s.chars()` or `s.byte_at(i)` in loops (a lint warns on `s[i]` inside
  `for i in 0..s.len()`). Use `byte_at` with `byte_len()` bounds and
  `substring` for byte-oriented lexing.
- **Single quotes mean ONLY `char`** (decision 2026-11-03): exactly one Unicode
  scalar (U+0000..U+10FFFF minus surrogates, 1-4 UTF-8 bytes) or one escape
  (`'\n'`, `'\''`, `'\u{1F600}'`). `'é'`, `'한'`, `'😀'` are each one char.
  Multi-scalar text in single quotes is not a char: write `r"..."` (raw) or
  `"..."`. A user-perceived character can be several scalars (decomposed
  `e` + U+0301, ZWJ emoji), so `'é'` written decomposed is NOT a valid char
  literal and stays text; grapheme handling is a separate API.
- **Length and slicing units (owner decision 2026-11-07,
  [design](../../05_design/language/text/text_len_counts_characters_2026-11-07.md)):**
  the index family is character-based and the named byte family is
  byte-based. `s.len()` (and `s.length()`, `s.char_count()`) = code points;
  `s[i]` and `s[a..b]` / `s[a:b]` index and slice by code point and are
  bounded by `len()`. `char_code_at(i)` returns the numeric Unicode code point
  at character index `i`. `s.byte_len()` counts UTF-8 bytes, and `byte_at`,
  `substring(a, b)`, `slice(a, b)`, `index_of`, and `to_bytes` operate on bytes.
  Never mix `len()` with `byte_at`/`substring` on one receiver: a byte scan
  is bounded by `byte_len()`. Rollout: callers that used `len()` as a byte
  offset (buffers, protocol framing, base64, SDN/JSON lexers) migrate to
  `byte_len()` first; then `len()` flips to code points in the interpreter
  and JIT together (C1); `s[a..b]` flips after its own byte-offset audit (C2).
  Until each flip lands, that form still counts bytes in both engines. The
  JIT `byte_len()` boxing gap is fixed
  (`177e47d13d9`). Spec: `test/01_unit/lib/text/text_len_units_spec.spl`.

This interpreter transcript uses index `1` as a code-point index and as a byte
offset. The [text indexing spec](../../../test/01_unit/language/text_index_branches/text_index_codepoint_vs_byte_spec.spl)
covers the two operations across UTF-8 widths.

```sdoctest:tag=example-utf8-index-units
>>> "a\u{20ac}b".char_code_at(1)
8364
>>> "a\u{20ac}b".byte_at(1)
226
```
- A `char` is not a condition: `if c:` / `while c:` is a type error. Write
  `c != '\0'`.
- Staged warnings (non-exhaustive match, `any` outside `unsafe:` or script mode,
  unannotated `pub` functions, char used as
  `i64`, char-vs-text compare, new `'...'` raw strings) become errors once
  Windows, macOS and Linux all have a working self-hosted Simple binary. For
  the `any` and annotation rules the flip additionally needs empty migration
  baselines for `src/`; the one exception proposed is disagreeing `if`/`match`
  arms, an error from the start (design doc §12).
- **Lexer switch is staged:** until it lands (after the stage3 self-build
  passes) the old multi-scalar `'...'` raw-string form still lexes; do not
  write new ones (`scripts/check/check-no-single-quoted-raw-string.shs`).

### Bitfield Slicing (`int.bits[lo..hi]`)

Read or write a contiguous bit range on an integer using `.bits[lo..hi]`,
where `lo` is the inclusive low bit and `hi` is the exclusive high bit
(field width is `hi - lo`).

```text
val state = 0xDEADBEEF
state.bits[24..32]                  # 0xDE  (top byte)
state.bits[0..8]                    # 0xEF  (low byte)
state.bits[4..8]                    # 0xE   (4-bit nibble)

var word = 0x12345600
word.bits[0..8]  = 0xEF             # word == 0x123456EF
word.bits[24..32] = 0xAB            # word == 0xAB3456EF

# Augmented assigns (Phase 2) — arithmetic only:
var counter = 0
counter.bits[0..8] = 0x10
counter.bits[0..8] += 5             # counter.bits[0..8] == 0x15
counter.bits[0..8] -= 1             # 0x14
counter.bits[0..8] *= 2             # 0x28
counter.bits[0..8] /= 4             # 0x0A
counter.bits[0..8] %= 3             # 0x01
```

Desugars at parse time to plain shift+mask:

| Sugar                          | Lowering                                                      |
|--------------------------------|---------------------------------------------------------------|
| `x.bits[lo..hi]`               | `(x >> lo) & ((1 << (hi - lo)) - 1)`                          |
| `x.bits[lo..hi] = v`           | `x = (x & ~(mask << lo)) \| ((v & mask) << lo)`               |
| `x.bits[lo..hi] <op>= v`       | `x = clear \| ((((x >> lo) & mask) <op> v) & mask) << lo`     |

Notes:
- The source value of a write is masked to the field width — bits above
  the field cannot bleed into adjacent fields. The same final `& mask`
  applies to augmented forms, so e.g. `+= 1` on a saturated field wraps
  the field to 0 without disturbing the next field up.
- Inclusive ranges (`bits[0..=7]`) are accepted and equivalent to
  `bits[0..8]`.
- Supported augmented ops are `+=`, `-=`, `*=`, `/=`, `%=` — the same
  set the language already defines on integers. Bitwise augmented forms
  (`&=`, `|=`, `^=`) are NOT supported — the language has no token for
  them. Suspend forms (`~=`, `~+=`, ...) on a bitfield slice are
  intentionally rejected since their semantics on a synthetic L-value
  are ambiguous.
- Side-effecting receivers (e.g. `arr[next()].bits[…]` with a mutating
  `next()`) are rejected at parse time as of B4-sugar Phase 3
  (2026-04-25) with a "bind to a temp first" diagnostic — the rewrite
  duplicates the lvalue 2-3 times, so calls on the lvalue spine would
  re-execute their side effects. Workaround:

  ```text
  var t = arr[next()]
  t.bits[lo..hi] = v
  arr[idx] = t
  ```

  Full single-eval temp binding inside the desugar is deferred (it
  needs multi-statement lowering the parse-time AST rewrite cannot
  synthesise on its own).
- `defer x.bits[lo..hi] = v` (single-line defer) and the equivalent
  block form `defer:\n    x.bits[lo..hi] = v` both desugar correctly
  as of B4-sugar Phase 3. Single-line defer bodies only support plain
  `=` (consistent with `parse_defer_body` itself); for augmented
  forms inside defer use the block form.
- Pure-Simple equivalents `extract_bits` / `insert_bits` /
  `get_byte` / `set_byte` live in `std.bitwise_utils` and remain
  available for cases where a function call is preferable.

---

## Comprehensions

### List Comprehension

```text
[for x in items: x * 2]                 # transform every element
[for x in items if x > 0: x]            # keep positive elements
```

Filter before squaring. The result omits both `-2` and `0` and keeps
the remaining elements in input order.

```sdoctest:tag=example-filtered-comprehension
>>> val items = [-2, 0, 3, 1]
>>> print [for x in items if x > 0: x * x]
[9, 1]
```

### Dict Comprehension

```text
# Basic
val squares = {x: x * x for x in 1..=5}
# {1: 1, 2: 4, 3: 9, 4: 16, 5: 25}

# With filter
val filtered = {k: v for k, v in items if v > 0}

# Transform keys
val upper = {k.upper(): v for k, v in data}
```

---

## Optional & Null Handling

**Rule:** `nil` is not allowed in safe compiled code. Handle `T?` only via `None`, `.?`, `??`, `if val`, or `match`; `nil` is allowed only inside `unsafe:` blocks and interpreted scripts.
**One exception — the unit type:** `Nil` is the unit type and `nil` its only value, so `fn f() -> Result<Nil, text>: Ok(nil)` and `-> Nil` / `return nil` are safe. `Nil` never means absence (`Nil?` is rejected). See `doc/07_guide/language/robust_semantic_absence.md` § Unit type.

### Safe Navigation (`?.`)

```text
# Returns None if any part is None
user?.address?.city
user?.profile?.settings?.theme

# Safe method calls
session?.user()?.display_name()

# Safe indexing
data?.items?[0]
```

#### `?.` on a `Result`

The type of the receiver selects the meaning of `?.`:

| Receiver | `recv?.member` |
|---|---|
| `T?` | safe navigation: the member of the value, or nil when it is absent |
| `Result<T, E>` | `(recv?).member`: an `Err` returns from the enclosing function, an `Ok` is opened |
| type not known at compile time (`Any`, a type parameter) | decided by the value at run time: an `Err` returns, an `Ok` or `Some` is opened, nil gives nil |

```text
fn size_of(path: text) -> Result<i64, text>:
    Ok(load(path)?.size)            # same as (load(path)?).size

fn owner_name(path: text) -> Result<text, text>:
    Ok(load(path)?.owner()?.name)   # each Result in the chain can return its Err
```

`??` after such a chain does not catch the `Err`: it has returned already. Use
`match`, or `load(path).ok?.size ?? 0`, to continue after an `Err`. In a function
whose return type has no `Err`, `recv?.member` does what `(recv?).member` does.
A declared `Result<T, E>?` is an optional: `?.` navigates to the `Result`, so
`slot?.is_err()` is the test, and `slot?.size` is not a member of the value.
In a chain that starts with an optional, a missing value gives nil and an `Err`
from a later member returns: `find(id)?.load()?.size`.

### Null Coalescing (`??`)

```text
# Provide default value
val name = user?.name ?? "Unknown"
val port = config["port"] ?? 8080
val theme = settings?.theme ?? "light"

# Chain with safe navigation
val city = user?.address?.city ?? "N/A"
```

### Combining `?.` and `??`

Use `?.` to read a field when the user is present. Use `??` to supply a
display name when the user is absent.

```sdoctest:tag=example-optional-field
>>> struct User:
...     name: text
>>> fn display(user: User?) -> text: user?.name ?? "Anonymous"
>>> print display(Some(User(name: "Ada")))
Ada
>>> print display(None)
Anonymous
```

A cast binds before `??`: `a as T ?? b` is `(a as T) ?? b` for every type form.
A cast type therefore cannot end in `??`: `x as T??` is not a cast to a double
optional. A type annotation keeps `T??`.

### Nested Optional Access

The interpreter example checks a complete chain, an absent intermediate
field, and an absent receiver. Execution on the admitted release candidate is
pending. [Safe navigation SSpec](../../../test/01_unit/compiler/hir/optional_chain_desugar_spec.spl)

```simple:tag=example-optional-chain-short-circuit
class OcBox:
    v: i64
    next: OcBox?

val tail = OcBox(v: 3, next: nil)
val head: OcBox? = Some(OcBox(v: 1, next: Some(tail)))
val lone: OcBox? = Some(OcBox(v: 5, next: nil))
val missing: OcBox? = nil

assert((head?.next?.v ?? -1) == 3)
assert((lone?.next?.v ?? -1) == -1)
assert((missing?.next?.v ?? -1) == -1)
```

This excerpt illustrates a fallback across application fields.

```text
# Try the profile first, then the account name, then a fallback.
val display = user?.profile?.display_name ?? user?.name ?? "Anonymous"
```

### `pop`, `first`, `last` and `get` on an Array

They return `T?`. `val x = a.pop()` is `T?` when a test form (`??`, `.?`,
`is_some`, `is_none`, `unwrap`, `if val`, `match Some`/`None`, `== nil`) names
`x` anywhere in its scope, closures included; otherwise `x` is a `T`, and an
empty array stops the program there with `pop on empty array`. An annotation
always wins.

### Optional Equality — `T? == T` Is a Type Error (2026-12-09)

An Optional is not its payload. Comparing a `T?` value with a bare `T`, with
`==` / `!=` or the `to_equal` / `to_be` / `to_not_equal` matchers, is a
compile-time type error (E1003). This is the owner decision of 2026-12-09.

```text
fn port() -> i64?: Some(80)

port() == 80                  # error[E1003]: cannot compare an optional `i64?` with a bare `i64`
port() == Some(80)            # ok: Optional vs Optional
port() == None                # ok
(port() ?? -1) == 80          # ok: unwrapped first
port().is_some()              # ok: presence

expect(port()).to_equal(80)        # error[E1003]
expect(port()).to_equal(Some(80))  # ok
expect(port() ?? -1).to_equal(80)  # ok
```

**Carve-out: `.?` comparisons.** `x.? == true` / `x.? == false` (and a local
bound directly to `x.?`) keep the 2026-11-09 nil-safe meaning: an absent `x`
is never equal to either literal. See the next section. The other side must
be a bool: `x.? == 3`, `x.? == name` (`name: text`) and
`expect(x.?).to_equal(3)` are E1003 too, because `.?` on a `T?` passes the
Optional through.

**A match arm is different.** An operator compares two values of one type; a
pattern asks "is it present and this". So a literal, a range or a variant of `T`
is a valid arm on a `T?`: it takes the present, equal value and never nil.
`case nil` and `case None` take the empty value and `_` the rest. When `T` has
its own `None` variant, a bare `case None` takes the empty value and also a
present `Own.None`; `case Own.None` takes only the variant; `case Some(x)` never
takes a present `Own.None`.
`match xs.last().?`, `xs.first().?` and `d.get(k).?` take the type of the list or
the dictionary. Over a list of `T?` the subject stays `T?`, as in
`val v = xs.last().?`: an absent element and an empty list are the same there.

```text
match color:                  # color: Color?
    case Red: "red"
    case nil: "no color"
    case _: "another color"
```

### Existence Check (`.?`) — Returns `T?`

The language contract for `.?` returns the value if present and `None`
if absent. For bare text,
`value.? ?? "Anonymous"` should keep `"Ada"` and replace `""` with
`"Anonymous"`. The standalone Windows rc.71 interpreter printed `true`
for both inputs. Verify this behavior on your target before relying on it.

```sdoctest:tag=example-bare-text-fallback
>>> fn display_name(value: text) -> text:
...     value.? ?? "Anonymous"
>>> print display_name("Ada")
Ada
>>> print display_name("")
Anonymous
```

In a control-flow condition, the optional empty string is present and the bare empty
string is absent.

```sdoctest:tag=example-empty-text-presence
>>> fn optional_empty_text_is_present() -> bool:
...     val wrapped: text? = Some("")
...     val bare = ""
...     if wrapped.? and not bare.?:
...         return true
...     false
>>> print optional_empty_text_is_present()
true
```

```text
# Returns T? (value if present, None if absent)
opt.?                         # T?:    pass-through (already optional); Some("") stays present
list.?                        # [T]?:  Some(list) if non-empty, None if []
dict.?                        # {K:V}?: Some(dict) if non-empty, None if {}
str.?                         # text?: Some(str) if non-empty, None if "" (bare `""` is absent)
res.?                         # Result: Err(_) is absent; Ok(v) checks presence of v (Ok("") absent)
num.?                         # i64?:  Some(num) — primitives always present
flag.?                        # bool?: Some(flag) — primitives always present

# Pattern binding — the key benefit
if val name = input.?:
    process(name)             # bound, guaranteed non-empty

# Nil coalescing — one-liner defaults
val host = config_host.? ?? env_host.? ?? "localhost"

# In a place declared bool (also a `-> bool` result) it asks whether the value is
# present, also as an arm
val found: bool = if ready: num.? else: false    # Some(0) and Some(false) give true
# (an empty list or dict is absent for `.?`, also inside Some)
# Without a declared type `T?` beside bool is E-OPT-BOOL-JOIN: declare the place
# bool or write `.is_some()`. `bool?` beside bool is a `bool?`, with a warning.
# Beside `nil` the value is a `T?`: `val x = if ready: 3 else: nil` is an `i64?`.
# The robust and critical profiles want that type written (E-OPT-JOIN).
# Beside another type (`i64?` beside 0.5, `i32?` beside an i64) it is E-OPT-JOIN in
# every profile: declare the type of the place. A number literal that fits is fine.

# Still works in boolean context (truthiness of T?)
if str.?:                     # truthy if non-None, non-empty
    use(str)
```

### `presence` / `presence_trimmed` — Text Presence Functions

Named alternatives to `.?` for text, providing readable presence checks:

```text
# Returns text? — value if non-empty, None if empty
presence("hello")             # "hello" (text?)
presence("")                  # None

# Returns text? — value if non-blank, nil if empty/whitespace
presence_trimmed("hello")     # "hello" (text?)
presence_trimmed("  ")        # None

# Pattern binding
if val name = input.presence:
    process(name)

# Nil coalescing
val display = input.presence ?? "Anonymous"

# Trimmed variant — skips whitespace-only strings
val query = user_input.presence_trimmed ?? "default search"
```

### Result with `.?`

For a Result, use `if val value = result.ok.?:` or match `Ok` / `Err`
explicitly. A bare `if val value = result:` or `while val value = result:`
is an error; it does not select the Ok payload or bind the whole Result.
`result ?? d` drops the error value; write `result.ok ?? d`
(`[W-RESULT-COALESCE]`, a warning now, later an error).

```text
# Result.ok returns Option, Result.err returns Option
result.ok.?                   # T? if Ok (replaces is_ok())
result.err.?                  # E? if Err (replaces is_err())

# Example: pattern binding with Result
val r: Result<i32, text> = Ok(42)
if val value = r.ok.?:
    print "Success: {value}"
```

### No-Paren Method Calls

Methods with no arguments can be called without parentheses:

```text
# These are equivalent
list.first()                  # with parens
list.first                    # without parens (Ruby-like)

# More examples
str.len                       # same as str.len()
str.trim                      # same as str.trim()
str.upper                     # same as str.upper()
list.last                     # same as list.last()

# Chaining without parens
text.trim.upper.split(",")    # split needs parens (has arg)
```

`.first`/`.last` return a raw nilable `T?` (nil when the collection is
empty), not an `Option<T>` — test presence with `.?` or `!= nil`, not
`.is_some()`.

### Combining `.?` with No-Paren

```text
# Extract first element if present
if val first = list.first.?:
    process(first)

# Extract trimmed string if non-empty
if val trimmed = str.trim.?:
    search(trimmed)

# Full pattern with optional chaining + existence + binding
if val tags = user?.profile?.tags.?:
    for tag in tags:
        print tag.upper.trim
```

### Refactoring Patterns

| Verbose | Concise | Notes |
|---------|---------|-------|
| `if opt.is_some(): use(opt!)` | `if val x = opt.?: use(x)` | Bind + use |
| `opt.is_none()` | `not opt.?` | Negated existence — **only for scalar `T?`.** On a collection optional (`[T]?`, `text?`) `.?` also treats EMPTY as absent, so `not xs.?` is NOT `xs.is_none()`; keep `is_none()` when empty must mean "present" (e.g. an empty `dir_list_optional` result) |
| `if s.not_empty: use(s)` | `if val s = s.?: use(s)` | Bind non-empty text |
| `if s.not_empty: use(s) else: use(d)` | `val s = s.presence ?? d` | With fallback |
| `s.not_empty` (bool) | `s.presence` (text?) | Value-returning check |
| `result.is_ok()` | `result.ok.?` | `ok` returns Option |
| `result.is_err()` | `result.err.?` | `err` returns Option |
| `list.is_empty()` | `not list.?` | Empty = not present |
| `list.first != nil` | `list.first.?` | No-paren + existence — `.first`/`.last` return a raw nilable `T?` (nil when empty), not `Option<T>`, so they have no `.is_some()` |

---

## Functions

### Basic Functions

```sdoctest:tag=example-function-and-interpolation
>>> fn add(a: i64, b: i64) -> i64:
...     a + b
>>> print add(2, 3)
5
>>> fn greet(name: text):
...     print "Hello, {name}!"
>>> greet("Alice")
Hello, Alice!
```

Only a function body's FINAL expression is its implicit return. A `match` or `if/else`
used as a statement (e.g. at the end of an `if` body followed by more code) has its value
dropped, so it needs an explicit `return`. Lint `DISCARDED-VALUE-001` warns on the
literal-arm case.

```text
fn label(ok: bool, k: i64) -> text:
    if ok:
        match k:                    # WRONG: value dropped, falls through
            1: "one"
            _: "other"
    "fallback"

fn label(ok: bool, k: i64) -> text:
    if ok:
        return match k:             # RIGHT: explicit return
            1: "one"
            _: "other"
    "fallback"
```

### Multi-Return Tuples

```text
fn div_rem(n: i64, d: i64) -> (quotient: i64, remainder: i64):
    return (quotient: n / d, remainder: n % d)

val r = div_rem(10, 3)
print r.quotient
print r.remainder
```

Anonymous tuple returns remain valid when the fields are not ambiguous:

```text
fn bounds(x: i64) -> (i64, bool):
    return (x, x == 0)
```

Functions may not return repeated same-type anonymous tuple fields such as
`-> (u8, u8)`; label those fields instead.

### Default Parameters

In this interpreter example, instance and static methods use the declared
default when the caller omits the argument. An explicit argument supplies its
own value. [Default parameter SSpec](../../../test/01_unit/compiler/default_param_method_call_forms_spec.spl)

```sdoctest:tag=example-default-method-parameters
>>> class DefaultParamCallForms:
...     fn instance_i64(self, value: i64 = 41) -> i64: value
...     static fn static_i64(value: i64 = 41) -> i64: value
>>> val probe = DefaultParamCallForms()
>>> print probe.instance_i64()
41
>>> print probe.instance_i64(73)
73
>>> print DefaultParamCallForms.static_i64()
41
>>> print DefaultParamCallForms.static_i64(73)
73
```

### Named Arguments

In this interpreter example, `machine:` selects the second parameter and leaves
the first at its default. [Named argument SSpec](../../../test/01_unit/compiler/interpreter/named_arg_skip_default_spec.spl)

```sdoctest:tag=example-named-argument-skips-default
>>> fn mk(arch: text = "x86", machine: text = "virt") -> text:
...     arch + "/" + machine
>>> print mk(machine: "q35")
x86/q35
```

### Variadic Parameters

```text
fn sum(numbers...):
    numbers.reduce(0, \a, b: a + b)

sum(1, 2, 3, 4, 5)                  # 15
```

### text.to_int() is Option (2026-12-04)

`text.to_int()` returns `i64?`: `Some(n)` for a valid integer (surrounding
whitespace and a sign are accepted), `None` for empty/invalid/overflowing
text. Use `s.to_int() ?? default` or `match`. It is the same parse as
`parse_int`. Numeric `to_int` (`f64`, `i32`, enum, bool) still returns `i64`,
and `to_i64`/`to_i32` on text keep their lenient raw behaviour. For a character
code use `ch.char_code_at(0)`, not `ch.to_int()`.

### Lambda Syntax

```text
# Short form
val zero = \: 7
val double = \x: x * 2
val add = \a, b: a + b

# Parenthesized parameter list (accepted by both seed and pure-Simple parsers)
val zero_paren = \(): 7
val single_paren = \(frame): frame
val pair_paren = \(a, b): a + b

# With type annotations
val parse = \s: text: s.to_int() ?? 0   # text.to_int() is i64?

# Block form
val process = \x:
    val result = compute(x)
    result * 2
```

`\(): expr` and `\: expr` both declare a zero-parameter lambda. Each captures
the outer locals referenced by its body. The Rust bootstrap seed also accepts
`\ *: expr` to request capture of all outer locals.

### Trailing Lambda

```text
items.map \x: x * 2
items.filter \x: x > 0
items.each \item:
    print "Item: {item}"
```

### Placeholder Lambda

```text
# `_` stands for each successive parameter
items.map(_ * 2)                     # \__p0: __p0 * 2
items.filter(_ > 3)                  # \__p0: __p0 > 3
items.reduce(_ + _)                  # \__p0, __p1: __p0 + __p1

# Numbered placeholders: explicit parameter ordering
items.map(_1 * 10)                   # \__p0: __p0 * 10
pairs.reduce(_2 - _1)               # \__p0, __p1: __p1 - __p0

# Nested scoping: each call's args are independent
_.items.any(_ > 3)                   # outer: \__p0: __p0.items.any(INNER)
                                     # inner: \__p0: __p0 > 3
```

A bare `_` or `_1` argument belongs to the call around it, and without one to
the `val` or `var`; an expression with a placeholder is a callback at its own
argument. Parameter types never decide. `apply(_1, 4)` passes no callback:
write `apply(\x: x, 4)`.

```text
show(dbl(_1), 5)                     # show(\__p0: dbl(__p0), 5)
show(dbl(_1 + 1), 5)                 # show(dbl(\__p0: __p0 + 1), 5)
val f = _1 * 2                       # val f = \__p0: __p0 * 2
```

### Method Reference

```text
# &:method → \__p0: __p0.method()
words.map(&:len)                     # [2, 5, 3]
nums.map(&:to_s)                     # ["1", "2", "3"]
val get_len = &:len                  # store as value
```

### Curry and Partial Application

```text
use std.common.functions.{curry2, curry3, partial1, partial2}

val curried_add = curry2(add)        # curry2(f) → \a: \b: f(a, b)
val add5 = curried_add(5)            # \b: add(5, b)
add5(3)                              # 8

val inc = partial1(add, 1)           # partial1(f, a) → \b: f(a, b)
[1, 2, 3].map(inc)                   # [2, 3, 4]
```

---

## Pattern Matching

**`Some`/`None` patterns require an Option subject.** `match x: Some(j)` where
`x` is a plain `i64`/`text`/`bool`/`f64`/`char` is `error[SPL-PAT-001]`
("pattern `Some(_)` expects Option<T>, found i64"). Bind the value directly
(`val j = x`) or drop the pattern; use `T?` + `if val j = x:` when absence is real.
The same holds for `if val x = e` and `while val x = e` on a plain value
(`warning[SPL-PAT-001]`, later an error).
`if val x = a and b:` is refused: the value would be the truth value `a and b`.
Write `if val x = a:` and test `b` inside.
`text.index_of` returns `i64` (`-1` on miss), not an Option.

### Basic Match

Two syntaxes are supported. **Erlang-style `| ->` is preferred** (shorter):

```text
# Preferred: Erlang-style (shorter, cleaner)
match value:
    | 0 -> "zero"
    | 1 -> "one"
    | _ -> "other"

# Traditional: case syntax (also valid)
match value:
    case 0: "zero"
    case 1: "one"
    case _("all remaining values use the fallback label"): "other"
```

### No Arm Matched Is an Error

A `match` whose scrutinee matches **no arm fails at runtime** — as a statement
and as an expression alike (owner decision 2026-11-14). It never silently does
nothing. An arm whose guard is false does not count as matched.

```text
match n:            # n == 7
    case 1: print "one"
    case 2: print "two"
# error: invalid pattern: match statement exhausted without matching any
#        pattern for i64 value 7; arms [...]
```

Say what you mean instead: add the missing arm, or an explicit catch-all when
doing nothing is really the intent.

```text
match n:
    case 1: print "one"
    case _: pass    # explicit: every other value is ignored on purpose
```

Seed interpreter: error names the scrutinee type, value, source location and
arms. Seed JIT/native: `rt_panic` with the same wording and the match line,
then abort. The pure-Simple core interpreter still warns by default and aborts
only under the `critical` profile (`doc/07_guide/language/strictness_tiers.md`);
see `doc/08_tracking/bug/match_statement_no_arm_silent_noop_2026-11-14.md`.

### Pattern Guards

When a guard is false, matching continues to the next arm. This interpreter
example checks the first arm, fallthrough to the second arm, and the default
arm. Execution on the admitted release candidate is pending.
[Pattern guard SSpec](../../../test/03_system/feature/usage/guard_clause_spec.spl)

```simple:tag=example-pattern-guard-fallthrough
fn classify(x: i64) -> text:
    match x:
        case n if n > 10:
            "large"
        case n if n > 0:
            "small"
        case _:
            "non-positive"

assert(classify(15) == "large")
assert(classify(5) == "small")
assert(classify(-5) == "non-positive")
```

These excerpts show the two spellings for a guarded match.

```text
# Preferred: | -> with guards
match value:
    | n if n < 0 -> "negative"
    | 0 -> "zero"
    | n if n > 0 -> "positive"

# Traditional: case with guards
match value:
    case n if n < 0: "negative"
    case 0: "zero"
    case n if n > 0: "positive"
```

### Destructuring Patterns

```text
# Tuple destructuring
match point:
    case (0, 0):
        print "origin"
    case (x, 0):
        print "on x-axis at {x}"
    case (0, y):
        print "on y-axis at {y}"
    case (x, y):
        print "at ({x}, {y})"

# Mutable bindings inside constructor and tuple patterns (`match`, `if val`, `while val`)
match opt:
    case Some(mut x):
        x = x + 1
    case None:
        pass

if val Ok(mut stream) = listener.accept():
    stream.close()

while val Some(mut item) = queue.pop():
    item.process()

match pair:
    case Pair(mut a, b):
        a = a + b

# Struct destructuring
match person:
    case {name: n, age: a} if a >= 18:
        print "{n} is an adult"
    case {name: n}:
        print "{n} is a minor"
```

### Binding Destructuring

```text
val (x, y) = get_point()
val (first, second, ...rest) = items
val [a, b, c] = triple
val {name, age} = person
```

---

## Control Flow

### A `{` After a Name in a Condition (2026-12-26)

In the condition of `if`, `elif`, `while` and `if val`, a `{` after a name does
not open a struct literal; it opens the branch (`if flag { ... }`). To compare
with a brace literal there, put it in parentheses:

```text
if p == (Pt { x: 1 }):
    ...
```

Inside `( )`, `[ ]`, call arguments, an index and a dict literal the literal
reads as everywhere else. The seed has the same rule; the parenthesised form
above was run on the seed interpreter only.

### If/Else

```text
if condition:
    do_something()
else if other_condition:
    do_other()
else:
    do_default()

# Expression form
val result = if x > 0: "positive" else: "non-positive"

# Expression form, value and else/elif on indented continuation lines
# (accepted by the seed and the pure-Simple parser)
r = if n > 0:
    1
    else: 2
```

### Chained Comparisons

```text
# These are equivalent:
if 0 < x < 10:
    print "in range"

if 0 < x and x < 10:
    print "in range"

# Multiple chains work too
if 0 <= x <= y <= 100:
    print "valid range"
```

### For Loops

```text
for item in items:
    process(item)

for i in 0..10:
    print i

for key, value in dict.items():
    print "{key}: {value}"

for i, item in items.enumerate():     # index + item — `.enumerate()` is required
    print "{i}: {item}"
```

A bare comma pattern is **always** a tuple destructure, of any arity, and
means exactly what the parenthesized spelling means: `for a, b in xs:` ==
`for (a, b) in xs:`. The iterable is never consulted. There is no
"enumerate shorthand" — `for i, x in xs:` over a plain array does NOT give
you the index; it tries to unpack each element and fails to bind the parts
a non-tuple does not have. Write `xs.enumerate()` when you want positions.

### While Loops

```text
while condition:
    process()

loop:
    match iterator.next():
        Some(item): process(item)
        None: break
```

### With Statement (Context Managers)

These excerpts illustrate the proposed context-manager syntax. The
[context-manager SSpec](../../../test/03_system/feature/features/with_statement_basic_spec.spl)
is marked in development, so automatic cleanup through `with` has no
qualified execution mode in this reference.

```text
with File.open("data.txt") as f:
    content = f.read()
# File automatically closed

with Connection.open(url) as conn:
    data = conn.fetch()
# Connection automatically closed

# Multiple resources
with File.open("in.txt") as input, File.create("out.txt") as output:
    output.write(input.read())
```

### Empty Statements / No-op

**Both `()` and `pass` are valid and equivalent** - use whichever is clearer in context:

```text
# Unit value () - expression-oriented style (Rust-like)
match value:
    Some(x):
        process(x)
    None:
        ()  # Do nothing, return unit value

# pass keyword - statement style (Python-like)
match value:
    Some(x):
        process(x)
    None:
        pass  # Do nothing

# Both are synonyms - choose based on preference:
# - () is more consistent with expression-oriented design
# - pass is more explicit about intent "intentionally doing nothing"

# In match arms (both work identically):
match result:
    Ok(value): value
    Err(_): ()       # Returns unit value

match result:
    Ok(value): value
    Err(_): pass     # No-op statement
```

**Design Note:** Simple supports both for flexibility:
- **`()`** - Unit value (type is `()`), follows Rust/Scala conventions
- **`pass`** - No-op statement, familiar to Python developers

They compile to identical code. Use `()` for expression contexts, `pass` for clarity in statement contexts.

**`pass` is reserved as a free-function and parameter name.** `pass(message)` is the
pass-with-message statement, so a bare call can never reach a user function:
`fn pass(x: i64)` at module level is a compile error (`reserved keyword 'pass' cannot
be used as a function name`). Members stay legal because they are reached through
`.`: `static fn pass(..)` / `fn pass(self)` called as `T.pass(..)` / `obj.pass()`.

---

## Operators

### Arithmetic

```text
a + b       # Addition
a - b       # Subtraction
a * b       # Multiplication
a / b       # Division
a % b       # Modulo
a ** b      # Power
```

### Comparison

```text
a == b      # Equal
a != b      # Not equal
a < b       # Less than
a <= b      # Less or equal
a > b       # Greater than
a >= b      # Greater or equal
```

### Logical

```text
a and b     # Logical AND
a or b      # Logical OR
not a       # Logical NOT
```

### Bitwise

```text
a & b       # Bitwise AND
a | b       # Bitwise OR
a ^ b       # Bitwise XOR
~a          # Bitwise NOT
a << n      # Left shift
a >> n      # Right shift
```

### Assignment Operators

```text
a += b      # a = a + b
a -= b      # a = a - b
a *= b      # a = a * b
a /= b      # a = a / b
a %= b      # a = a % b
a **= b     # a = a ** b
```

### Special Operators

```text
# Functional update (reassignment sugar)
data->normalize()               # data = data.normalize()
data->filter(min: 0)->sort()    # Chainable

# Optional operators
x?.y        # Safe navigation; (x?).y when x is a Result
x ?? y      # Null coalescing
x.?         # Existence check (is present/non-empty)
```

`??` is weaker than arithmetic, bit operators and ranges, and stronger than
comparisons, shifts, `in`, `is`, `and`, `or` and `|>`. It is right-associative:

```text
a ?? b == c     # (a ?? b) == c
a ?? b and c    # (a ?? b) and c
a ?? b + c      # a ?? (b + c)
x + a ?? b      # error: write x + (a ?? b) or (x + a) ?? b
```

An operator expression (arithmetic, bit operator, range, unary operator)
directly left of `??` needs parentheses, also in a chain: `a ?? b + c ?? d` is
an error. A dereference may stand there: `*p ?? b` is `(*p) ?? b`. The Rust seed still reads these forms
in another way (`seed_reads_coalesce_with_other_precedence_2026-12-25`), so
write parentheses in code that the seed also runs.

### Multi-line Operator Continuation

Owner decision 2026-11-29 (`parser_same_indent_leading_operator_continuation_2026-08-17`):
a line starting with ANY binary operator (`+`, `-`, `*`, `/`, `%`, `**`, `|>`, `and`, `or`, comparison/equality ops, `??`, `as`, bitwise/shift ops, etc.) at the **same indent** (or deeper indent) as the previous expression line continues that expression.

```text
val msg = "DirtyRect(sid=" + r.surface_id.to_text()
+ " x=" + r.x.to_text()
+ " y=" + r.y.to_text()

# Standalone negative return at the same indent must use `return -1`
# (otherwise `-1` continues the previous expression line):
fn find_idx(c: text) -> i64:
    if c == "f": return 15
    return -1

# Deref assignment immediately after an expression line at the same indent
# must be parenthesized so `*` is not parsed as binary multiplication:
(*ptr) = value
```

---

## Pipeline Operators

Pipeline operators enable functional programming patterns and neural network composition.

### Pipe Forward (`|>`)

`x |> f` passes `x` as the argument to `f`.

```sdoctest:tag=example-pipeline-functions
>>> fn double(n: i64) -> i64: n * 2
>>> fn square(n: i64) -> i64: n * n
>>> print 5 |> double |> square
100
```

```text
# Data processing pipeline
val output = data
    |> preprocess
    |> validate
    |> transform
```

### Placeholder Lambdas in Pipes

Use a parenthesized `_1` placeholder expression when the pipe supplies one argument.

```sdoctest:tag=example-pipeline-placeholder
>>> print 5 |> (_1 * 3)
15
```

### Function Composition (`>>`, `<<`)

Create new functions by composition:

```text
# f >> g means: λx. g(f(x))
val pipeline = normalize >> augment >> to_tensor
val result = pipeline(data)

# << is backward composition (like Haskell's .)
val same = to_tensor << augment << normalize
```

### Parallel (`//`)

Run operations in parallel:

```text
# f // g runs both and returns tuple
val both = encode_audio // encode_video
val (audio, video) = both(raw_audio, raw_video)
```

### Layer Connect (`~>`)

Compose neural network layers with **dimension checking**:

```text
# Dimension-checked pipeline
val model = Linear(784, 256) ~> ReLU() ~> Linear(256, 10)
# Type: Layer<[batch, 784], [batch, 10]>

# Compile-time error on mismatch:
val bad = Linear(784, 256) ~> Linear(128, 64)
# ERROR: output [batch, 256] != input [batch, 128]
```

### Pipeline Precedence (Low to High)

```
|>, ~>    (lowest - pipeline)
//        (parallel)
>>        (composition)
or, ||    (logical or)
and, &&   (logical and)
...       (other operators)
```

---

## Tensor & Matrix Operators

### Matrix Multiplication (`@`)

```text
val C = A @ B           # Matrix multiply
# [M, K] @ [K, N] -> [M, N]

val batched = X @ W     # Batched matmul
# [batch, M, K] @ [K, N] -> [batch, M, N]
```

### Broadcast Operators (`.+`, `.-`, `.*`, `./`, `.^`)

Element-wise operations with broadcasting:

```text
val result = A .+ B     # Broadcast add
val scaled = X .* 2.0   # Scalar broadcast
val powered = M .^ 2    # Element-wise power

# Broadcasting rules (NumPy-style):
# [3, 4] .+ [1, 4] -> [3, 4]  (1 broadcasts to 3)
# [3, 4] .+ [4]    -> [3, 4]  (missing dim = 1)
```

### Power Operators

```text
# Outside math blocks: use **
val x = 2 ** 10         # 1024

# Inside m{} blocks: use ^
val formula = m{ x^2 + 2*x*y + y^2 }
```

### XOR Operator

```text
val result = 5 xor 3    # Bitwise XOR: 6
```

### `@simd` (data-parallel kernel intent)

```text
@simd                       # one intent; the iteration domain decides
fn scale(xs: [f32]): ...    # outside gpu.tiles: CPU SIMD vectorization
# for t in gpu.tiles(c):    # inside a tile domain: cooperative GPU (SIMT)
```

Owner decision 2026-11-30 ("One intent, target decides"): same annotation,
domain resolves semantics. See `doc/05_design/compiler/simple_tile_dsl_2026-11-29.md` section 2.2.

---

## Ranges

### Exclusive Range (`..`)

`0..10` excludes `10`.

```sdoctest:tag=example-exclusive-range
>>> for i in 0..3:
...     print i
0
1
2
```

### Inclusive Range (`..=`)

`0..=10` includes `10`.

```sdoctest:tag=example-inclusive-range
>>> for i in 1..=3:
...     print i
1
2
3
```

### Range in Collections

```text
# Create list from range
val nums = [for i in 1..=10: i]     # [1, 2, ..., 10]

# Check membership (stdlib method needed)
if (1..100).contains(x):
    print "valid"
```

---

## Resource Cleanup

### The Resource Trait

Resources like files, sockets, and threads implement the `Resource` trait:

```text
trait Resource:
    fn close()              # Close and release the resource
    fn is_open() -> bool    # Check if still open
    fn resource_name() -> text  # Name for error reports
```

### defer Statement

Single-line `defer expression` schedules an action for scope exit. In this
interpreter example, two actions run in reverse registration order when the
function finishes normally. [Interpreter defer SSpec](../../../test/01_unit/compiler/interpreter/defer_question_mark_prevention_spec.spl)

```sdoctest:tag=example-defer-lifo
>>> fn record_event(message: text):
...     print message
>>> fn leave_scope():
...     defer record_event("first")
...     defer record_event("second")
...     record_event("body")
>>> leave_scope()
body
second
first
```

This illustrative file-cleanup pattern uses the same single-line form.

```text
val file = File.open("data.txt")?
defer file.close()
# ... use file ...
```

### with Statement for Resources

This illustrative excerpt shows how [context managers](#with-statement-context-managers)
are intended to close one or more resources at scope exit.

```text
# File automatically closed when block exits
with File.open("data.txt") as file:
    val content = file.read()
# file.close() called automatically

# Multiple resources
with File.open("in.txt") as input, File.create("out.txt") as output:
    output.write(input.read())
```

### Async with Statement

This illustrative excerpt shows the proposed async form for resources such
as network sockets. It has no qualified execution mode in this reference.

```text
async with await TcpStream.connect_str("127.0.0.1:8080") as stream:
    await stream.write_all(data)?
    val response = await stream.read()?
# stream.close() called automatically
```

### Leak Detection

Check for unclosed resources:

```text
use core.resource_registry.ResourceRegistry

val leaks = ResourceRegistry.check_leaks()
if leaks.len() > 0:
    print ResourceRegistry.leak_report()
```

### LeakTracked Mixin

Add automatic tracking to custom resources:

```text
use core.leak_tracked.LeakTracked

struct MyResource with LeakTracked:
    handle: i64

impl MyResource:
    static fn open() -> MyResource:
        var r = MyResource(handle: native_open())
        r._start_tracking("MyResource.open()")
        return r

    fn close():
        self._stop_tracking()
        native_close(self.handle)
```

---

## Traits

The `trait` keyword declares an interface. The compiler resolves trait methods
and capabilities. The native [trait default-body fixture](../../../test/01_unit/compiler/trait_dispatch/trait_default_body_via_trait_object_spec.spl)
exercises calls through a trait-typed local binding.

### Declaring a Trait

```text
trait OrderRepo:
    fn save(order: text)
    fn find(id: text) -> text
    fn list() -> [text]
```

Methods without bodies declare requirements for implementations. A method with
a body provides a default.

### Implementing a Trait

The following excerpt is input for the separate `app/desugar` tool.

```text
impl OrderRepo for sql:
    fn save(order: text): sql_insert(order)
    fn find(id: text) -> text: sql_select(id)
    fn list() -> [text]: sql_select_all()
```

The tool lowers abstract methods to function fields and generates
`sql_as_OrderRepo() -> OrderRepo` to construct the corresponding record.

### Forwarding a Trait to a Field

Use `alias Trait = field` inside a class body to forward all abstract methods of the trait to a
composed field:

```text
class Logger with Printable, Clickable:
    printer: Printer
    handler: Handler
    alias Printable = printer    # all Printable abstract methods forwarded to printer
    alias Clickable = handler    # all Clickable abstract methods forwarded to handler
    fn on_click(event: Event):   # explicit fn overrides forwarded method
        handle_click(event)
```

See [No-Inheritance Ergonomics](../../01_research/language/traits/no_inheritance_ergonomics_2026-02-16.md) for full
forwarding syntax and design rationale.

### Trait-header `with` groups — **works; the `.from()` acquisition does not**

> **CORRECTED 2026-08-09.** An earlier revision of this section said the sugar
> "parses but is inert, do not use". **That was wrong** and is retracted. The
> group trait itself works natively. Only the generated `G__from()` acquisition
> helper is unreachable. See "What actually works" below.

The `with` clause already used on `struct X with Mixin:` is also accepted in a
**trait** header, expressing a *capability group* — one trait that is the
literal union of its members' method sets, with no new keyword and no new token:

```text
trait DebugProfiler with DebugTarget, ProfileTarget:
    pass                     # pure group: zero new methods
```

**What actually works.** The parser records `with` members in the **same
`TraitDef.super_traits` field** as `trait G: A + B`, so `with A, B` is exactly
sugar for that — and the trait solver resolves it **natively, with no desugar
pass involved at all**. Verified by execution: a class implementing both members
used where the group is expected computed correctly, and a class missing one
member failed to compile with `method 'b_id' not found`. **The desugar tool is
irrelevant to the group trait** — it is a *separate* trait model
(traits → struct-of-fn-fields), not a missing compiler pass, which is why
importing it would both invert layering and conflict with the compiler's own
trait handling.

**The one real limitation — `G__from()`.** The generated acquisition helper is
not reachable from a compile path. Acquire capabilities explicitly instead (a
single accessor returning the group — never by pairing two accessors; see the
value-type rules below).

**You must be running a binary built after 2026-08-09 11:43 UTC.** The seed
deployed at `bin/simple` predates the parser change and rejects the syntax with
`Unexpected token: expected Colon, found With`. That error means *your binary is
stale*, not that the grammar is missing — an A/B against a freshly built seed
confirmed it. Rebuild through the normal bootstrap lane; do not hand-copy a
cargo artifact over `bin/release/**`.

Writing the group longhand — a trait listing every method of both members —
remains valid and is what the landed
`src/lib/common/debug/debug_profiler.spl` does.

Two rules that go with groups and are *not* optional. `class` values are
**reference types** on every engine (owner decision 2026-11-06; the seed
interpreter's shared `Value::ClassInstance` carrier is the default since
2026-11-04); `struct` values are **value types** that copy on bind, store and
read-back. A group shaped around a struct therefore silently does nothing:

- A group is **one trait over one value**, acquired through a **single**
  accessor. Never a struct pairing two accessors (that holds two diverging
  copies).
- Every mutating trait method must be `me`, not `fn`. On a `struct` receiver a
  `fn` method gets a **copy** and discards mutation with no diagnostic; on a
  `class` receiver the mutation is visible, but `fn` still declares a
  non-mutating contract.

Full treatment, including the acquisition-position aliasing trap:
[Authoring a capability library](../language/capability_library_authoring.md).
Requirement: `doc/02_requirements/language/grammar/trait_with_capability_groups.md`.

### Existing Trait Example (Resource)

The built-in `Resource` trait uses the same syntax:

```text
trait Resource:
    fn close()
    fn is_open() -> bool
    fn resource_name() -> text
```

---

## Visibility & Friend Access

Control symbol visibility across packages and layers.

### Visibility Modifiers

```text
# Public — visible everywhere (default for exported symbols)
pub fn public_api() -> text: "hello"

# Friend-visible — accessible by declared friend packages only
pub(friend) fn internal_helper() -> text: "internal"

# Peer-visible — accessible from same-path sibling layers only
pub(peer) fn sibling_helper() -> text: "peer"

# Parent-visible — accessible from the immediate parent facade only
pub(up) fn parent_helper() -> text: "up"

# Package-visible — accessible within the same package only
pub(package) fn package_util() -> text: "package"

# Private — accessible within the same file only (default)
fn private_impl() -> text: "private"
```

### Friend Declarations (in `__init__.spl`)

```text
# Declare which packages can access internal symbols
friend types
friend traits
friend mir

# Export symbols publicly
export HirModule, HirExpr, HirStmt

# Export symbols to friends only
internal_export HirLowering, HirBuilder
```

### Semantics

- **Non-transitive:** A's friend seeing B's friend's internals is NOT allowed
- **Unidirectional:** `friend X` means X can see our internals, not vice versa
- **Non-inherited:** Friend status does not extend to subpackages
- **Scoped sibling access:** `pub(peer)` is for same-path modules in different numbered layers
- **Scoped parent access:** `pub(up)` is for the nearest parent `__init__.spl`
- **Compatibility mode:** sibling access to a private symbol still warns until it is migrated to `pub(peer)`

See [Friend Access Control](../../05_design/language/language_features/types/friend_access_control.md) and [Layered Compiler Architecture](../../05_design/compiler/architecture/layered_compiler_architecture.md).

---

## Method Chaining / Fluent API

Methods exist on classes and can be called as `receiver.method(args)`. However, the `.claude/rules/language.md` runtime rule states:

> **Chained methods broken — use intermediate `var`**

Until `doc/05_design/compiler_rfc_method_chain_fix.md` lands, write each call as a separate assignment:

```text
# Correct — intermediate var pattern
var node = WidgetNode(kind: WidgetKind.Panel, layout: LayoutKind.Column)
node = node.width(320)
node = node.label("Settings")
node = node.padding(theme, Spacing.Lg)
node = node.child(body_node)

# NOT YET WORKING — chained form (conditional on chain-fix RFC)
# val node = WidgetNode(...).width(320).label("Settings").padding(theme, Spacing.Lg)
```

The intermediate-var form will continue to compile correctly after the chain-fix RFC lands.

See also: `doc/05_design/ui_typed_core_rfc.md` Phase 3 for the full list of fluent methods on `WidgetNode`.

---

## Enum Construction & Inference

Today, enum variants must be fully qualified:

```text
use std.ui.{WidgetKind, LayoutKind, Spacing, SurfaceRole}

val kind = WidgetKind.Panel          # qualified — works today
val layout = LayoutKind.Column       # qualified — works today
val space = Spacing.Md               # qualified — works today
val role = SurfaceRole.Card          # qualified — works today
```

**Future — bare enum literals** (pending `doc/05_design/compiler_rfc_bare_enum_literals.md`): once that RFC lands, the compiler will infer the enum type from context and bare names will work:

```text
# Future only — not available yet
val node = WidgetNode(kind: Panel, layout: Column)
node = node.padding(theme, Md)
```

Until the RFC ships, always write the fully-qualified `Foo.Bar` form.

---

## Not Yet Implemented

These features are **not available**:

| Feature | Workaround |
|---------|------------|
| Byte strings `b"..."` | Use array of bytes |
| For-else | Use flag variable |
| Elvis `?:` | Use `??` instead |

### Not Part of Simple's Design

**Class inheritance (`class Child(Parent):`) is NOT supported** and will not be implemented. Simple intentionally avoids implementation inheritance. Use these patterns instead:

| Pattern | Syntax | Purpose |
|---------|--------|---------|
| **Composition** | `class X: inner: OtherType` | Embed and delegate to fields |
| **Alias forwarding** | `alias TraitName = field` | Auto-forward trait methods to a field |
| **Traits/mixins** | `struct X with Mixin:` | Mix in shared behavior |
| **Type alias** | `type NewName = Existing` | Create alternative type names |
| **Class alias** | `alias NewName = Existing` | Create alternative class names |

See [coding_style.md](../language/coding_style.md) for the current inheritance policy and migration guidance.

---

## See Also

- [language/syntax.md](../language/syntax.md) - Main syntax guide
- [Representation boundary manifests](../language/representation_boundary.md) - Exact declaration metadata, scoped MC011 exemption, and explicit unsafe capability bounds (source candidate; runtime unqualified)
- [language/error_handling.md](../language/error_handling.md) - `Result`, `Option`, and `?`
- [language/coding_style.md](../language/coding_style.md) - Canonical style rules
- [Simple grammar](../../06_spec/01_unit/compiler/parser/grammar_simple_spec.md) - Grammar specification manual
- [../import_quick_reference.md](import_quick_reference.md) - Import patterns
- [Pipeline operator design](../../05_design/language/language_features/syntax_features/pipeline_operators_design.md)

---

## Reserved Words Used as Names

`on` is a reserved keyword (it introduces AOP advice: `on pc{...} use X`). It is
accepted in expressions and as `on = ...` / `on.field`, but a statement that
starts with `on` followed by anything other than a `pc{...}` pointcut is rejected
with "`on` is a reserved keyword and cannot be used as an identifier". Pick a
different name (`enabled`, `is_on`). Bug:
`doc/08_tracking/bug/on_is_an_undocumented_reserved_word_2026-08-02.md`.
