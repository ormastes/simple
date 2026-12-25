# Simple Language Module System

This guide covers imports, exports, module paths, and the `__init__.spl` directory manifest.

---

## Module Path Syntax

Simple uses dot-separated paths for modules and items:

```
crate.sys.http
std.spec.describe
app.io.file_read
```

Rules:
- Never use `/`, `::`, or string literals in module paths
- All paths resolve inside the project root specified in `simple.sdn`
- `use std.X` and `use lib.X` both resolve from `src/lib/`; prefer `use std.X` in new code

---

## Imports (use)

### Importing Specific Names (Recommended)

```text
use std.spec.{describe, it, expect}
use app.io.{file_read, file_write, shell}
use std.math.{sin, cos, sqrt}
```

### Parentheses Syntax (Alternative)

```text
use app.io.mod (env_get, env_set)     # Explicit import from mod.spl
```

Both curly braces and parentheses work identically. Curly braces are preferred for consistency.

### Glob Imports

```text
use crate.net.http.*                  # Imports all non-macro public items
```

Glob imports include macros only if they are listed in `auto import` in the module's `__init__.spl`.

### Rules

- **Module-scope imports** make names available to code throughout the module. Prefer them for code shared across compiler stages and backends.
- **Use specific names** rather than glob imports for better dependency tracking.
- An explicitly aliased enum remains authoritative in qualified patterns even
  when a later glob exports a different enum with the same canonical source
  name; `case Alias.Variant(...)` resolves `Alias` before comparing the runtime
  enum identity.
- **Bare imports don't expose functions**: `use app.io` loads the module but does not make its functions callable.

```text
# Correct
use app.io.{shell}
shell("echo hi")

# Wrong -- shell is not accessible
use app.io
shell("echo hi")                      # function not found
```

### Trait methods on builtin types

A trait can give a method to a builtin type such as `i64` or `text`. The
method resolves only in a module that imports the trait: by name, by alias or
with a glob. Importing a function of the same module is not enough.

```text
use meter.{make, Meter}       # Meter gives i64 the method doubled()
val n = make(21).doubled()    # with only {make}: unresolved in a native build
```

The native build refuses the call without the import (`unresolved method
call: doubled`). The Rust seed still accepts it, so a run on the seed does not
show a missing import. The self-hosted interpreter has not been measured.

The matchers of `std.spec` are such methods: `to_equal` and the others belong
to the trait `ExpectScalarMatcher`. A spec handed directly to `native-build`
therefore uses `use std.spec.*`. The native route of the test runner adds the
trait import itself.

Decision and remaining work:
[bug record](../../08_tracking/bug/native_named_spec_import_misses_matcher_trait_2026-12-24.md).

### Function-local imports

The frontend keeps a `use` in a function body as a lexical statement. HIR
resolves the imported names in that scope when the module loader supplies
the target. Use module-scope imports on bootstrap or native routes where
local-import resolution and dependency discovery have yet to be verified.

This excerpt from the [function-local import fixture](../../../test/01_unit/compiler/loader/function_local_use_enum_scope/entry_local_use.spl)
uses a [sibling module](../../../test/01_unit/compiler/loader/function_local_use_enum_scope/enum_owner.spl).
Keep both files together for the relative import.

```text
fn report() -> text:
    use .enum_owner.{default_level, describe_level}
    describe_level(default_level())
```

From the repository root with the admitted full CLI, run the
[frontend spec](../../../test/01_unit/compiler/frontend/flat_ast_local_use_spec.spl)
to check statement placement and alias retention. Run the fixture separately
to check the interpreter behavior. Its expected output is `level=warning`.

```sh
SIMPLE_NO_BOOTSTRAP_DELEGATE=1 "$candidate" test \
  test/01_unit/compiler/frontend/flat_ast_local_use_spec.spl --mode=interpreter --no-db
SIMPLE_NO_BOOTSTRAP_DELEGATE=1 "$candidate" run --mode=interpreter \
  test/01_unit/compiler/loader/function_local_use_enum_scope/entry_local_use.spl
```

---

## Directory Manifests: __init__.spl

Any directory containing `__init__.spl` becomes a directory-scoped module. The manifest controls what the directory exports and what child modules share.

### Allowed Constructs

Only these constructs belong in `__init__.spl`:
1. Directory header (attributes, profile, features)
2. Child module declarations (`mod`)
3. Directory-wide imports (`common use`)
4. Public re-exports (`export use`)
5. Macro auto-import declarations (`auto import`)

No functions, types, variables, or other code belongs here.

### Directory Header

```text
#[no_gc, strong]
#[profile("server")]
#[deny(primitive_api)]
mod http
```

The identifier after `mod` must match the directory name. Attributes flow into all files and subdirectories unless overridden.

### Child Module Declarations

```text
pub mod router                        # Public: part of directory's API
mod internal                          # Private: internal only
#[no_gc]
pub mod driver                        # Public with attributes
```

Resolution: `mod router` resolves to either `router.spl` or `router/__init__.spl`. If both exist, the compiler reports an error.

### Directory Prelude (common use)

Imports applied to every file in the directory:

```text
common use crate.core.base.*
common use crate.net.Url
```

These are inherited by child directories unless overridden. A specific file can opt out:

```text
#[no_common_imports]
mod somefile
```

### Public Re-exports (export use)

Defines the directory's public API:

```text
export use router.Router
export use router.{Client, Request}
export use router.*                   # Glob: non-macro items only
```

### Macro Exports (auto import)

Macros are never included in glob imports unless explicitly listed:

```text
auto import router.route
auto import router.route_get
```

With these declarations, `use crate.sys.http.*` will include `route` and `route_get`. Macros not listed in `auto import` must be imported explicitly.

---

## Visibility Rules

The effective visibility of any item is the intersection of:
1. Its own declaration (`pub` or not)
2. Directory visibility
3. Parent/ancestor visibility

A directory's public API consists only of:
- Child modules declared as `pub mod`
- Symbols re-exported via `export use`

Nothing inside a child `.spl` file can bypass `__init__.spl` visibility controls.

### Private functions across directories

A bare `fn` (no `pub`, not named by an `export`) is private to its file. The
seed (`check_private_use_names` / `check_private_call_visibility` in
`src/compiler_rust/compiler/src/interpreter_module/module_loader.rs`) and the
self-hosted compiler (`private_fn_import_denied` in
`src/compiler/20.hir/hir_lowering/_Items/module_import_resolution.spl`) apply
the same rule:

| importer / caller | braced `use m.{name}` of a private fn | call through a glob import |
|---|---|---|
| same directory as `m` | allowed (compatibility exception) | allowed |
| test file | **allowed** (owner decision 2026-11-13: "test is special, can access") | allowed |
| any other file (`src/**`, `scripts/**`, `examples/**`, outside a `/test/` component) | error `private fn ... is not visible to ...`, unless `<path>\|<name>` is frozen in `scripts/check/private_import_baseline.txt` (then a `[visibility-warning]`) | same |

### Files in one directory

Files in one directory see each other's public names without an import
(`resolve_package_sibling_symbols` in
`src/compiler/20.hir/hir_lowering/_Items/module_import_resolution.spl`). This is
a compatibility exception, kept for 1.0.0. Write the import in new code: the
exception gets a warning after 1.0.0, and then becomes an error.

A **test file** is a path that starts with `test/` or contains a `/test/`
component (after `\` -> `/`, leading `./` stripped) — the seed's
`is_test_caller`, shared by both rules. Note this also matches any product
path with a `/test/` component (`src/app/test/**`, `src/**/test/**`,
`examples/**/test/**`; ~325 tracked files on 2026-11-13), and - because the
seed sees absolute paths - every file of a checkout that itself lives under a
`/test/` directory. Narrowing it to a repo-relative `test/` prefix (in both
rules and the HIR mirror) is an open owner question. A directory whose name merely contains `test` (for example
`contest/`) is not a test directory. Only the importer is exempt: the
module's fn stays private, and product code importing it is still rejected.
The baseline counts at the root of the repository (the first ancestor with a
`.git` entry). An installed package has no `.git`: there the baseline shipped
at `<package>/scripts/check/private_import_baseline.txt` counts, but only when
the importing file is itself in the package's `src/` or `examples/`. A program
of your own gets no exemption from it.

In the self-hosted compiler the non-baselined case is the staged warning
`W-HIR-PRIVATE-IMPORT-001` (error `E-HIR-PRIVATE-IMPORT-001` under
`SIMPLE_STRICT_PRIVATE_IMPORTS=1`).

---

## When Module Values Are Evaluated

A module-level `val` or `var` is evaluated once, when the program starts. It
keeps what it got: after `val OLD = box`, a later `box = ...` does not change
`OLD`.

The values of a module run in the order in which they are written. A value that
names a later one, or calls a function of the module that reads one, waits for it:

```simple
val COUNT = NAMES.len()      # runs second
val NAMES = ["a", "b"]       # runs first

fn main():
    print "{COUNT}"          # 2
```

A top-level statement runs after every value above it. A value below the
statement runs before it only if a waiting value above it needs that value:

```text
val COUNT = NAMES.len()      # runs second
start()                      # runs third
val STATE = status()         # runs last: sees what `start` did
val NAMES = ["a", "b"]       # runs first
```

The bootstrap seed does not have this order; `imported_module_statements_run_spec.spl` checks it.

It is a compile error if that value and the statement name the same module value,
directly or through functions and other values. No order would be the written one:

```text
var steps = 1
val TOTAL = PART + 1         # needs `PART`
steps = steps + 1            # changes what `PART` reads
val PART = steps             # error: needed above the statement, but both read or change `steps`
```

Write the value above the statement, or what needs it below. State that is only reached
through a method or a function of another module is not seen. Native code and the
interpreter use the same order.

Values that need each other are a compile error. A need in one branch of an `if`,
or to the right of `??`, `and` or `or`, counts too; the body of a lambda does not:

```text
val P: i64 = if FAST: 5 else: Q    # the module values `P` and `Q` need each other
val Q: i64 = P + 1
```

Native code does not see a need that goes through a method or a function value,
or a circle through a function call: the later value is then read as empty. Write
the needed value first in that case.

## Access Control Policies

Each directory has one of three access policies:

| Policy | Condition | Behavior |
|--------|-----------|----------|
| **Open** | No `__init__.spl` | All public files freely accessible |
| **Boundary** | `__init__.spl` present | Only exported symbols accessible from outside |
| **Bypass** | `__init__.spl` with `#[bypass]` | Directory is transparent (pass-through, no code files allowed) |

---

## Complete Example

```
src/
  sys/
    __init__.spl
    http/
      __init__.spl
      router.spl
```

**src/sys/__init__.spl**
```text
#[strong]
mod sys

pub mod http
```

**src/sys/http/__init__.spl**
```text
#[profile("server")]
mod http

pub mod router

export use router.Router
export use router.route
export use router.route_get

auto import router.route
auto import router.route_get
```

**src/sys/http/router.spl**
```text
pub struct Router:
    # ...

pub macro route(path: Str, handler):
    # ...

pub macro route_get(path: Str, handler):
    # ...
```

**User code**
```text
use crate.sys.http.*                  # Imports Router, route, route_get
use crate.sys.http.route_debug        # Must be explicit (not in auto import)
```

---

## Project Configuration

The `simple.sdn` (or `simple.toml`) file at the project root controls source resolution and profiles:

```sdn
project:
  name: "my_app"
  version: "0.1.0"
  root: "src"

profiles:
  server:
    attributes: ["async", "strong"]
    imports:
      - "crate.core.base.*"
      - "crate.net.http.*"
```

With `root: "src"`, module `crate.sys.http` resolves to `src/sys/http.spl` or `src/sys/http/__init__.spl`.

Profiles are applied within `__init__.spl` via `#[profile("server")]`.

---

## Macro Behavior Summary

| Operation | Without auto import | With auto import |
|-----------|-------------------|------------------|
| `use module.*` | Non-macros only | Includes listed macros |
| `common use module.*` | Non-macros only | Includes listed macros |
| `export use module.*` | Non-macros only | Includes listed macros |
| `use module.name` | Always allowed | Always allowed |
| `export use module.name` | Always allowed | Always allowed |

---

## Troubleshooting

### "function not found"

Check that a selective import binds the name in the scope of the call.
For a bare module import, list the function explicitly. If the chosen
pipeline does not resolve a function-local import, move it to module scope.

```text
use app.io.{shell}
it "test":
    shell("echo hi")
```

### "module imports as dict type"

You used a bare import without listing specific names:

```text
# Wrong
use app.io

# Fix
use app.io.{shell, file_read}
```

### E0410 "name not exported" — export strictness (seed ≥ 2026-06)

The seed compiler enforces strict exports. Three rules that commonly bite:

1. **`pub val` alone does not export.** Module-level constants need an
   explicit `export` statement listing each name:

   ```simple:skip
   pub val ZSTD_MAGIC = 0xFD2FB528    # NOT visible to importers by itself
   export ZSTD_MAGIC                  # required
   ```

2. **Plain `use X.*` in a shim re-exports nothing.** A hub/shim module
   must use `export use`:

   ```text
   # Wrong (importers of this shim get E0410)
   use nogc_sync_mut.sffi.cli*
   # Fix
   export use nogc_sync_mut.sffi.cli*
   ```

3. **`extern fn` declarations and plain `fn` need `pub fn` or an
   `export` statement** to be importable.

Also check for **stale `.smf` files**: a sibling `.smf` shadows the
edited `.spl` and keeps reporting old export errors — delete it.

Tier rule for where exports should live: `doc/07_guide/lib/api/lib_tier_defaults.md`.
