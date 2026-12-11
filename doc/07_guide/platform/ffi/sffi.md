# SFFI - Simple Foreign Function Interface

**Version:** 0.5.0
**Status:** Partially hardened; global verified/signed admission is not complete

---

## Overview

SFFI (Simple FFI) is Simple's mechanism for calling C/C++/Rust functions. It uses a layered wrapper pattern that keeps unsafe code isolated and provides clean Simple APIs.

> **Assurance boundary (2026-08-26):** A scoped raw binding is not globally
> safe, verified, or signed merely because it has an `unsafe(ffi)` annotation.
> That annotation records an unproven foreign boundary. A provider is admitted
> as signed only after its exact artifact, ABI registry, build inputs, compiler,
> and verification receipt are bound to a trusted Ed25519 key.

**Key Concepts:**
- **Raw FFI** (`extern fn rt_*`) -- Direct C function declarations
- **SFFI Wrapper** (`fn safe_name()`) -- Safe Simple wrapper around raw FFI
- **External Library Pattern** -- Three-tier wrapping for third-party libraries

> **Target shape (owner decision 2026-11-27, not implemented yet):** the raw
> layer stays a thin, monomorphic C-ABI layer of `unsafe` `rt_*` externs,
> twinned in Rust and C, each declared **once** in the SFFI v2 registry, which
> generates the Simple `extern fn`, the Rust signature, the C prototype and a
> parity check. On top sits a safe generic Simple wrapper: `Handle<T>` (a
> phantom newtype over the handle word, erased at codegen) and `FfiCodec<T>`
> (monomorphized and inlined; identity for scalars and handles). With full
> monomorphization decided the same day, the inlined codec and unboxed
> `Array<f64>` storage are the default design, not an option; they depend on
> the monomorphization stage, which does not exist yet.
> **Generics never cross the ABI**, tag checks exist only in the unsafe decode
> layer, and collections store typed unboxed elements. `any` is not a wrapper
> type: it is allowed only in `unsafe` (any `unsafe` block or function) and
> script mode. Design:
> `doc/05_design/language/type_system/no_any_inference_generics.md` §7; staged
> work: `doc/03_plan/language/type_system/no_any_inference_plan.md` stage S6.
> Everything below describes what exists today.

---

## Two-Tier Pattern (Runtime Functions)

The standard pattern for wrapping runtime C functions:

### Tier 1: Raw FFI Declaration

```simple:skip
# In the canonical no-GC sync runtime owner.
# Actual declarations must state their exact ABI and error contract.
@unsafe(reason: "raw runtime ABI", capabilities: [ffi])
extern fn rt_file_read_text(path: text) -> text?
@unsafe(reason: "raw runtime ABI", capabilities: [ffi])
extern fn rt_file_write_text(path: text, content: text) -> bool
@unsafe(reason: "raw runtime ABI", capabilities: [ffi])
extern fn rt_file_exists(path: text) -> bool
```

Naming convention: `rt_` prefix maps to C functions in `src/runtime/runtime.c`.

### `@extern` alias vs bodied function (TODO #1141 rule, 2026-12-11)

`@extern("runtime", "rt_x")` (also `"c"` / `"C"`, or `@extern(name: "rt_x")`)
has one meaning in every execution lane — seed `native-build` (Cranelift and
LLVM), `simple run` (Cranelift JIT and interpreter), and the pure-Simple
compiler:

- **Body-less declaration** (`@extern("runtime", "rt_x") fn alias(...) -> T`
  with no `:` body): an **alias**. There is no Simple body, so calls to
  `alias` bind to `rt_x`.
- **Bodied function** (`@extern("runtime", "rt_x") fn f(...): <body>`): **the
  written body wins**. `f` is an ordinary Simple function whose implementation
  is `<body>`; the compiler never discards `<body>` to call `rt_x` instead.
  (Non-`runtime` kinds such as `@extern("bare", ...)` and `@extern("browser", ...)`
  likewise keep a written body.)

Rationale: silently deleting a written body in `native-build` while `simple
run` and `simple test` executed it made the same source produce different
results across lanes. Nor was the discarded body a working "fallback stub" —
`native-build` emitted an unresolved `rt_x` import when the symbol was absent.
To wrap or extend a runtime symbol, declare a body-less alias (or `extern fn
rt_x(...)`) and call it from your bodied wrapper:

```simple:skip
@extern("runtime", "rt_getpid")
fn raw_getpid() -> i64

fn my_pid() -> i64:
    raw_getpid()
```

Pinned by `src/compiler_rust/compiler/src/pipeline/native_project/mangle_symbol_tests.rs`,
`src/compiler_rust/driver/tests/extern_alias_run_tests.rs`, and
`test/01_unit/compiler/backend/extern_bodied_body_wins_spec.spl`.

### Tier 2: Safe Simple Wrapper

```simple
# In src/lib/fs/mod.spl
use std.ffi.{rt_file_read_text, rt_file_write_text, rt_file_exists}

fn file_read(path: text) -> text?:
    unsafe(capabilities: [ffi]):
        rt_file_read_text(path)

fn file_write(path: text, content: text) -> bool:
    unsafe(capabilities: [ffi]):
        rt_file_write_text(path, content)

fn file_exists(path: text) -> bool:
    unsafe(capabilities: [ffi]):
        rt_file_exists(path)
```

### Boundary admission checklist

Before publishing an ordinary wrapper, preserve the actual ABI result and:

1. Mark the raw declaration `unsafe(ffi)` and use the smallest lexical
   `unsafe(capabilities: [ffi])` call scope.
2. Map a failed status, missing symbol, null/invalid handle, or malformed
   descriptor to an explicit error—not `nil`, `0`, `false`, or empty data.
3. Validate nullability, sentinels, pointer/length relations, UTF-8,
   ownership/release domain, and unwind/callback policy before lifting rich
   Simple values.
4. Keep calls direct: no per-call hashing, signature verification, registry
   lookup, generic all-integer marshalling, or avoidable copies.
5. For signed admission, bind the exact provider artifact and evidence to a
   trusted key during loading. Admission never belongs on the hot call path.

If an obligation is unknown, retain an unsafe API or isolate the provider.

### Direct runtime-hook warning and migration

Run `scripts/audit/sffi-unsafe-backlog.shs` to inventory owned direct `rt_*`
declarations that do not yet carry a contract-bearing unsafe boundary. Treat
its output as a source-only warning queue: it can prioritize containment work,
but it cannot establish ABI compatibility, nullability, ownership, loaded
artifact identity, provider verification, or signature admission.

For a module+symbol review queue, run
`scripts/audit/rt-unsafe-priority.shs`. Its `textual_rt_token_estimate` is
deliberately **not** a lexical call count: strings and docstrings can increase
it, although line comments are removed. Contract classification comes from the
declaration and annotations, never from names such as `try_*` or `*_checked`.
Use it only as a stable ordering hint.
Before any narrow mechanical edit, validate an exact module+symbol unsafe-tag,
contract, and state policy with
`scripts/audit/rt-unsafe-autofix-contract.shs POLICY.tsv`. It rejects prefixes,
wildcards, duplicate mappings, and ambiguous declarations; it does not edit
source or establish provider verification/signing/admission. The focused
sabotage fixture is `test/01_unit/scripts/rt_unsafe_priority_contract_test.shs`.

Do **not** apply a blanket autofix to direct `rt_*` calls. A rewrite is allowed
only when the symbol has an approved per-contract mapping to a canonical safe
facade, or when it can add the exact declaration annotation and smallest
lexical `unsafe(capabilities: [ffi])` scope without changing the ABI, error
meaning, ownership, call count, allocation/copy behavior, lookup/lock work, or
hot-path dispatch. Otherwise leave the boundary explicitly unsafe and record a
migration task. In particular, never auto-convert a nullable/sentinel result
to `nil`, zero, `false`, or empty data.

The current approved rename set is deliberately small and exact: process
tuple transport (`rt_process_run` → `process_run`), environment mutation
(`rt_env_set` → `env_set`), exact one-call file/directory status operations
(`rt_file_delete`, `rt_file_copy`, `rt_file_write_text` → `file_write_exact`,
`rt_file_write_bytes`, `rt_file_append_text`, `rt_dir_create_all`,
`rt_dir_remove_all`, `rt_dir_exists`, `rt_file_rename`, `rt_file_move`), and
exact scalar/unit transport (`rt_process_run_timeout`, `rt_thread_sleep`,
`rt_hash_text`, `rt_time_now_monotonic_ms`). The linter applies one of these
renames only for a direct call whose target wrapper is already selectively
imported from the exact reviewed module
`std.nogc_sync_mut.io_runtime`; it does not add imports or alter declarations.
Same-named `app.io.mod` and `std.io_runtime` exports remain warning-only: a
facade can add preflight, process-slot, timeout, temp-file, retry, or other
behavior that changes the raw contract or its cost. `rt_file_read_text`,
`rt_env_get`, `rt_file_size`, and `rt_dir_list` also remain warnings because
their nullable/sentinel contracts need human review. These mappings are source
policy only and do not assert ABI compatibility, null safety, ownership,
provider verification, artifact identity, or signature admission.

### `char*` returns are borrowed (owner decision 2026-11-18)

A C `char*` returned across SFFI is **borrowed by default**: the C side keeps
ownership, the caller frees nothing, and Simple copies the bytes into `text`
immediately on return. `sffi_gen` (`ffi-gen --gen-units`) turns
`extern fn rt_version(major: i32) -> CStr` into a private
`__raw_rt_version(...) -> i64` plus a facade `pub fn rt_version(...) ->
Option<text>` that calls `rt_cstring_to_text(ptr)` at once; a null pointer is
`None`. No pointer ever escapes the facade, and no `free` is emitted. A
provider that transfers ownership (malloc'd result) needs an explicit,
separately reviewed adapter; it is not the default. Pinned by
`test/01_unit/compiler/sffi_gen/sffi_borrowed_cstr_spec.spl`.

### Return representation is part of the ABI

Names do not authorize a conversion between integer and floating-point return
families. For example, legacy `rt_time_now_seconds()` is an `i64` C ABI;
fractional time uses the distinct `rt_time_now_seconds_f64() -> f64` provider.
Interpreter registration, native declarations, and callers must use the same
symbol and return type. A wrapper may convert only after the raw call in a
small lexical unsafe scope, and must retain an explicit failure contract.
Do not add a second clock read, allocation, lookup, lock, or retry merely to
bridge representations.

### Usage

```simple
use std.fs.{file_read, file_write, file_exists}

fn main():
    if file_exists("config.sdn"):
        val config = file_read("config.sdn")
        print "Config: {config}"
```

---

## Three-Tier Pattern (External Libraries)

For wrapping external C/C++ libraries (PyTorch, OpenCV, SQLite, etc.):

### Tier 1: C/C++ Glue Code

Write a thin C wrapper that exposes a C-compatible interface:

```c
// src/lib/ffi/torch_ffi.cpp
#include <torch/torch.h>

extern "C" {
    void* spl_torch_zeros(int rows, int cols) {
        auto* t = new torch::Tensor(torch::zeros({rows, cols}));
        return static_cast<void*>(t);
    }

    int spl_torch_numel(void* handle) {
        auto* t = static_cast<torch::Tensor*>(handle);
        return t->numel();
    }

    void spl_torch_free(void* handle) {
        delete static_cast<torch::Tensor*>(handle);
    }
}
```

### Tier 2: Raw FFI Declaration

```simple
# src/lib/ffi/torch.spl
extern fn spl_torch_zeros(rows: i32, cols: i32) -> i64
extern fn spl_torch_numel(handle: i64) -> i32
extern fn spl_torch_free(handle: i64)
```

### Tier 3: Safe Simple API

```simple:skip
# src/lib/torch/tensor.spl
use std.ffi.torch.{spl_torch_zeros, spl_torch_numel, spl_torch_free}

class Tensor:
    handle: i64

    static fn zeros(rows: i32, cols: i32) -> Tensor:
        val h = spl_torch_zeros(rows, cols)
        Tensor(handle: h)

    fn numel() -> i32:
        spl_torch_numel(self.handle)

    fn free():
        spl_torch_free(self.handle)
```

### Usage

```simple:skip
use std.torch.tensor.{Tensor}

fn main():
    val t = Tensor.zeros(3, 4)
    print "Elements: {t.numel()}"
    t.free()
```

For the maintained optional host-library workflow, including explicit bridge
discovery and runtime loading, see `doc/07_guide/ffi/external_native_libraries.md`
and `examples/10_tooling/libraries/external_compression/`.

---

## Common Patterns

> **SFFI v2 hardening status (2026-08-21):** the normative P0/P1 contract is
> specified in `doc/02_requirements/feature/sffi_v2_hardening.md`. Until it is
> implemented and verified across interpreter, JIT, native, dynload, and
> SimpleOS, raw foreign returns are not mission-critical-safe. Missing symbols,
> missing returns, null violations, or bridge failures must never be interpreted
> as ordinary nil/zero/empty values.

### Opaque Handle Pattern

External objects are represented as `i64` handles in Simple. (Planned: a typed
`Handle<T>` over the same word, so a handle of one kind cannot be passed where
another is expected, at no run-time cost; see the target-shape note at the top.)

```simple:skip
extern fn spl_db_open(path: text) -> i64      # Returns handle
extern fn spl_db_query(handle: i64, sql: text) -> text
extern fn spl_db_close(handle: i64)           # Frees handle

class Database:
    handle: i64

    static fn open(path: text) -> Database:
        Database(handle: spl_db_open(path))

    fn query(sql: text) -> text:
        spl_db_query(self.handle, sql)

    fn close():
        spl_db_close(self.handle)
```

New bindings must define an explicit sentinel/status and ownership contract,
keep the raw handle inside `unsafe(ffi)`, and publish a generated/reviewed
`Result<Resource, SffiError>` wrapper. Never assume that `0`, `-1`, or null has
the same meaning for every provider. The eventual generated resource wrapper
must bind the matching allocator/destructor and reject use after close.

> **Partially implemented, not yet reachable from source:** a `resource R`
> declaration is designed to replace this raw-`i64`-handle-plus-manual-`_free`
> pattern with origin-neutral ownership (`R` unique/move-only + auto-release,
> `*R` shared RC, `@R` atomic RC, `-R` weak) for both native and foreign
> resources, so callers wouldn't need to see `Foreign<T>`/`SffiHandle<T>` at
> all. As of 2026-08-07: parsing (`resource`/`@sffi` as soft keywords) and HIR
> metadata round-tripping (all seven `@sffi` keys into a per-resource registry)
> are landed and test-verified, plus a fail-closed naming-convention inference
> engine for the 85 foreign-resource families. **None of this reaches
> production `.spl` source yet** — `bin/simple` is still the Rust seed, whose
> parser reads a spec/source file's own syntax directly, so no `.spl` file
> outside the compiler's own test harness can use `resource` syntax until
> stage-3 self-host lands. Keep writing the opaque-handle pattern above. See
> `doc/00_llm_process/feature_expert/resource_ownership/skill.md` for the
> landed-work table, and `doc/05_design/language/resource/resource_sffi_binding_design_2026-08-06.md`
> / `doc/04_architecture/language/resource/resource_declaration_architecture_2026-08-06.md`
> for the design.
>
> **Related rule, spec landed, checker not implemented:** `REQ-MC-023` in
> `doc/02_requirements/language/mission_critical_profile.md` specifies that,
> in the `critical` profile, a bare handle returned by `rt_file_open` above
> must not escape the acquire call site unwrapped (warn now, deny at profile
> v2) — the `class Database` wrapper shown here is the compliant shape. No
> `W-MC-RES-001` checker exists yet, and `bin/simple` (the Rust seed) has no
> lint code for this family regardless — see the requirement's own
> "SPECIFIED, NOT IMPLEMENTED" note before assuming this fires anywhere. A
> canonical policy resolver (WP-3) now exists for wiring a checker's severity
> once one is written, but the checker itself is still greenfield.

### Feature Detection Pattern

Check if an external library is available before using it:

```simple:skip
extern fn spl_torch_available() -> bool

fn with_torch():
    if not spl_torch_available():
        print "PyTorch not available, using CPU fallback"
        return
    # Use PyTorch...
```

### Error Handling Pattern

Return error codes or Result types:

```simple:skip
extern fn spl_file_open(path: text) -> i64  # Returns -1 on error

fn open_file(path: text) -> Result<i64, text>:
    val handle = spl_file_open(path)
    if handle < 0:
        Err("Failed to open: {path}")
    else:
        Ok(handle)
```

---

## Custom Primitives at SFFI Boundaries

Custom primitives (newtypes over `u8`..`u64`, `i8`..`i64`, `bool`, `f32`, `f64`) cross the SFFI boundary **by value** using the underlying primitive's ABI. No boxing or object handles are involved.

### Declaring a Custom Primitive for SFFI

```text
use std.compiler.custom_primitive_info

var info = CustomPrimitiveInfo.create("FileHandle", "i32", "handle")
// info.signedness -> "signed", info.bit_width -> 32, info.byte_size -> 4
```

Register it and query ABI names:

```text
use std.compiler.sffi_custom_primitive

var mapper = sffi_abi_mapper_new()
sffi_abi_map_to_c("i32")    // -> "int32_t"
sffi_abi_map_to_rust("i32")  // -> "i32"
sffi_abi_map_to_llvm("i32")  // -> "i32"
```

### Transparency Validation

Before exporting a custom primitive through SFFI, validate it:

```text
var check = sffi_primitive_check_from_info("FileHandle", "i32")
// check.is_transparent -> true, check.is_value_type -> true
```

### Bitfield Backing

Unsigned integer custom primitives (`u8`/`u16`/`u32`/`u64`) can back bitfield layouts:

```text
use std.compiler.custom_primitive_bitfield

var layout = BitfieldLayout.create("StatusReg", 32)
layout.add_field("ready", 1)
layout.add_field("error", 1)
layout.add_field("data", 16)
// layout.remaining_bits() -> 14
```

### Domain Wrappers

The `DomainWrapperCatalog` provides 12 predefined wrappers for OS/HAL patterns (`FileHandle`, `ProcessId`, `PhysAddr`, `IrqVector`, etc.). Use `PrimitiveClassification` to audit raw primitive usage at SFFI boundaries and identify candidates for migration.

Full reference: [Custom Primitive SFFI Spec](../../06_spec/app/compiler/custom_primitive_sffi.md)

---

## SFFI-Gen: Code Generation

SFFI-gen automatically generates FFI wrappers from specification files.

### Specification Format

```simple:skip
# specs/file_io.spl
class InternFnSpec:
    name: text           # Function name (e.g., "file_read")
    rt_name: text        # C function name (e.g., "rt_file_read_text")
    params: List<Param>  # Parameter list
    ret_type: text       # Return type
    category: text       # Module category (e.g., "fs")
```

### Type Mappings

| Simple Type | C Type | FFI Declaration |
|-------------|--------|-----------------|
| `text` | `const char*` | `text` |
| `i32` | `int32_t` | `i32` |
| `i64` | `int64_t` | `i64` |
| `bool` | `bool` | `bool` |
| `f64` | `double` | `f64` |
| `()` (unit) | `void` | (no return) |

### Running SFFI-Gen

```bash
# Generate all FFI wrappers from specs
bin/simple sffi-gen

# Generate for specific module
bin/simple sffi-gen --module fs

# Preview without writing
bin/simple sffi-gen --dry-run
```

### Generated Output

SFFI-gen produces:
1. **Raw FFI declarations** in `src/lib/ffi/`
2. **Safe wrappers** in the appropriate `src/lib/` module
3. **C stubs** in `src/runtime/` (if needed)

### Adding a New FFI Function

1. Add the C implementation to `src/runtime/runtime.c`
2. Add the spec to the appropriate spec file
3. Run `bin/simple sffi-gen`
4. Or manually: add `extern fn` to `src/lib/ffi/mod.spl` and wrapper to module

---

## FFI Syscalls Reference

### File I/O

| Function | Signature | Description |
|----------|-----------|-------------|
| `rt_file_read_text` | `(path: text) -> text?` | Read entire file as text; `nil` indicates failure |
| `rt_file_write_text` | `(path: text, content: text) -> bool` | Write text to file |
| `rt_file_exists` | `(path: text) -> bool` | Check if file exists |
| `rt_file_delete` | `(path: text) -> bool` | Delete a file |
| `rt_file_size` | `(path: text) -> i64` | Get file size in bytes |

### Directory Operations

| Function | Signature | Description |
|----------|-----------|-------------|
| `rt_dir_create` | `(path: text) -> bool` | Create directory |
| `rt_dir_list` | `(path: text) -> text` | List directory entries (newline-separated) |
| `rt_dir_exists` | `(path: text) -> bool` | Check if directory exists |

### Environment and Process

| Function | Signature | Description |
|----------|-----------|-------------|
| `rt_env_get` | `(name: text) -> text` | Get environment variable |
| `rt_env_set` | `(name: text, value: text) -> bool` | Set environment variable |
| `rt_process_exit` | `(code: i32)` | Exit with status code |
| `rt_process_args` | `() -> text` | Get command-line arguments |

### System Information

| Function | Signature | Description |
|----------|-----------|-------------|
| `rt_sys_platform` | `() -> text` | Get platform name (linux/darwin/windows) |
| `rt_sys_arch` | `() -> text` | Get CPU architecture |
| `rt_time_now_ms` | `() -> i64` | Current time in milliseconds |
| `rt_time_monotonic_ns` | `() -> i64` | Monotonic clock in nanoseconds |

### Memory Management

All FFI calls that return text or handles manage memory automatically through the runtime. Text values returned from C are copied into Simple's managed heap. Handles (`i64`) must be explicitly freed using the corresponding `_free` or `_close` function.

### Platform Support

| Function Group | Linux | macOS | Windows |
|---------------|-------|-------|---------|
| File I/O | Full | Full | Full |
| Directory | Full | Full | Full |
| Environment | Full | Full | Full |
| Process | Full | Full | Partial |
| System Info | Full | Full | Full |
| Time | Full | Full | Full |

---

## Signal Handler SFFI

Signal handling for graceful shutdown and cleanup:

### API

```simple:skip
extern fn rt_signal_handler_available() -> bool
extern fn rt_signal_handler_install(signal: i32) -> bool
extern fn rt_atexit_register(callback_id: i32) -> bool
```

### Signal Constants

| Signal | Value | Description |
|--------|-------|-------------|
| `SIGINT` | 2 | Interrupt (Ctrl+C) |
| `SIGTERM` | 15 | Termination request |
| `SIGHUP` | 1 | Hangup (Linux/macOS only) |

### Usage

```simple:skip
fn setup_signal_handling():
    if not rt_signal_handler_available():
        print "Signal handling not available on this platform"
        return

    # Install handler for Ctrl+C
    if rt_signal_handler_install(2):
        print "SIGINT handler installed"

    # Register cleanup on exit
    rt_atexit_register(0)
```

### Platform Support

| Feature | Linux | macOS | Windows |
|---------|-------|-------|---------|
| SIGINT | Yes | Yes | Partial |
| SIGTERM | Yes | Yes | No |
| SIGHUP | Yes | Yes | No |
| atexit | Yes | Yes | Yes |

### Thread Safety

Signal handlers run in signal context. Only async-signal-safe operations are permitted in handlers. The runtime queues signals for processing in the main thread.

---

## File Organization

```
src/lib/ffi/           # Raw FFI declarations (extern fn)
  mod.spl              # Runtime FFI functions
  torch.spl            # PyTorch FFI
  opencv.spl           # OpenCV FFI
  sqlite.spl           # SQLite FFI

src/lib/               # Safe wrappers (organized by module)
  fs/mod.spl           # File system wrappers
  net/mod.spl          # Network wrappers
  torch/tensor.spl     # PyTorch wrappers

src/runtime/           # C implementations
  runtime.c            # Core runtime functions
  runtime.h            # C headers
```

---

## Best Practices

1. **Always wrap raw FFI** -- Never use `extern fn` directly in application code
2. **Use opaque handles** -- Represent C objects as `i64`, not raw pointers
3. **Check availability** -- Use feature detection before calling optional FFI
4. **Handle errors** -- Return `Result<T, E>` from wrappers, not raw error codes
5. **Document ownership** -- Clearly state who frees handles (Simple or C)
6. **Prefix conventions** -- `rt_` for runtime, `spl_` for external library glue
7. **Keep glue minimal** -- C/C++ glue should only convert types, not implement logic

---

## Troubleshooting

| Error | Cause | Fix |
|-------|-------|-----|
| `undefined symbol: rt_*` | Missing C implementation | Add function to `runtime.c` |
| `link error: spl_torch_*` | Library not linked | Add `-ltorch` to link flags |
| Segfault in FFI call | Invalid handle or null pointer | Check handle validity before use |
| Wrong return value | Type mismatch between C and Simple | Verify type mappings match |
| `extern fn` not found | Missing FFI declaration | Add to `src/lib/ffi/mod.spl` |

---

## Bidirectional Interop

SFFI supports bidirectional C/C++ interop: Simple code can be exported for use from C/C++ (Direction A), and C/C++ libraries can be imported into Simple (Direction B).

For the full type compatibility matrix, see `doc/06_spec/app/compiler/sffi_interop_support_matrix.md`.

---

### Direction A: Simple to C/C++ Export

Mark classes and functions with `@export("C")` to generate C-callable wrappers. Use `@repr("C")` for structs that must be passed by value across the boundary.

#### Exporting a Class

```simple:skip
@export("C")
class Calculator:
    precision: i32

    static fn create(precision: i32) -> Calculator:
        Calculator(precision: precision)

    fn add(a: f64, b: f64) -> f64:
        a + b
```

#### Building a Shared Library

```bash
# Build shared library
bin/simple build --shared -o libcalc.so calculator.spl

# Generate C header
bin/simple build --emit-header -o calculator.h calculator.spl

# Generate C++ wrapper header
bin/simple build --emit-cxx-header -o calculator.hpp calculator.spl
```

#### Generated C Header (simplified)

```c
typedef struct spl_Calculator* spl_Calculator_t;

void spl_library_init(void);
void spl_library_shutdown(void);

spl_Calculator_t spl_Calculator_create(int32_t precision);
void             spl_Calculator_destroy(spl_Calculator_t self);
double           spl_Calculator_add(spl_Calculator_t self, double a, double b);
```

#### Using from C

```c
#include "calculator.h"

int main() {
    spl_library_init();
    spl_Calculator_t calc = spl_Calculator_create(10);
    double result = spl_Calculator_add(calc, 1.5, 2.5);
    spl_Calculator_destroy(calc);
    spl_library_shutdown();
    return 0;
}
```

The C++ header (`--emit-cxx-header`) wraps the C API in a RAII class under the `spl` namespace with move semantics, so C++ callers get `spl::Calculator calc(10); calc.add(1.5, 2.5);`.

---

### Direction B: C/C++ to Simple Import

External C/C++ libraries can be imported using a plugin manifest in SDN format and `extern fn` declarations.

#### Plugin Manifest (`manifest.sdn`)

```sdn
name: "mathlib"
version: "1.0.0"
library: "libmathlib.so"

functions:
    - name: "fast_sin"
      symbol: "mathlib_fast_sin"
      params: [{name: "x", type: "f64"}]
      return_type: "f64"

classes:
    - name: "Matrix4"
      create_symbol: "mathlib_Matrix4_create"
      destroy_symbol: "mathlib_Matrix4_destroy"
      methods:
          - name: "multiply"
            symbol: "mathlib_Matrix4_multiply"
            params: [{name: "other", type: "handle"}]
            return_type: "handle"
```

#### Plugin CLI

```bash
bin/simple plugin install path/to/mathlib/
bin/simple plugin list
bin/simple plugin remove mathlib
```

#### Using Imported Functions

```simple:skip
extern fn mathlib_fast_sin(x: f64) -> f64
extern fn mathlib_Matrix4_create() -> i64
extern fn mathlib_Matrix4_destroy(handle: i64)

fn main():
    val angle = mathlib_fast_sin(3.14159)
    print "sin(pi) = {angle}"
```

---

### Type Compatibility

| Simple Type | C Type | C++ Type | Notes |
|-------------|--------|----------|-------|
| `i8`-`i64` | `int8_t`-`int64_t` | same | Fully supported |
| `u8`-`u64` | `uint8_t`-`uint64_t` | same | Fully supported |
| `f32`, `f64` | `float`, `double` | same | Fully supported |
| `bool` | `bool` | `bool` | Fully supported |
| `text` | `const char*` | `std::string_view` | UTF-8, borrowed |
| `@export("C") class` | opaque handle (`spl_Foo_t`) | `spl::Foo` wrapper | Heap-allocated, opaque |
| Function pointer | `T (*)(args)` | same | Stateless only |

---

### Error Handling Across FFI

Simple `Result<T, E>` return types are converted to an out-parameter pattern in the C API:

```c
/* C: error out-param */
double spl_Calculator_divide(spl_Calculator_t self, double a, double b,
                             spl_error_t** err_out);

/* Usage */
spl_error_t* err = NULL;
double result = spl_Calculator_divide(calc, 1.0, 0.0, &err);
if (err) {
    fprintf(stderr, "Error: %s\n", spl_error_message(err));
    spl_error_free(err);
}
```

C++ wrappers throw `std::runtime_error` instead:

```cpp
try {
    double result = calc.divide(1.0, 0.0);
} catch (const std::runtime_error& e) {
    std::cerr << "Error: " << e.what() << std::endl;
}
```

---

### Known Limitations

- **No closures with captures across FFI** -- only stateless function pointers are supported (SFFI001 lint enforces this)
- **No generic types across FFI** -- `@export("C")` classes cannot have type parameters. This is by design and stays: generic code lives in the safe Simple wrapper and selects among monomorphic `rt_*` entry points
- **No trait objects across FFI** -- dynamic dispatch is not supported across the C boundary
- **Interpreter mode** -- Direction A features (header generation, SFFI lint) work in interpreter mode; Direction B (`dlopen`-based plugin loading) requires compiled mode

---

## Related Documentation

- Full syntax reference: `doc/07_guide/quick_reference/syntax_quick_reference.md`
- Wrapper generator: `doc/07_guide/ffi/wrapper_gen.md`
- GPU FFI: `doc/07_guide/apps/gpu.md`
- Interop support matrix: `doc/06_spec/app/compiler/sffi_interop_support_matrix.md`
- Bidirectional interop design: `doc/05_design/sffi_bidirectional_interop.md`
- **Hardware SFFI (VHDL):** `doc/07_guide/hardware/misc/sffi_vhdl_guide.md` — Simple-to-VHDL compilation, GHDL/Yosys tool bindings, FPGA synthesis workflow

## Verification and signing contract (measured 2026-08-23)

**There is no signing, attestation, or provenance check for SFFI bindings —
cryptographic or otherwise.** "Signature" everywhere in this tree means an ABI
arity/type signature, never a cryptographic one. Loader admission, where such a
gate would live, is still *planned* (`doc/00_llm_process/layer_expert/sffi_boundary/skill.md`,
P3/P4). Do not describe a binding as "signed" or "verified"; it is at best
*backed* (a defined symbol in a real link artifact).

What actually exists:

| mechanism | where | state |
|---|---|---|
| `@unsafe(reason: ..., capabilities: [ffi])` boundary tag | HIR `UnsafeCapability.Ffi`; 112 files | live, but voluntary |
| `raw_sffi_call` / RAW-RT-001 lint (requires that tag on raw extern calls) | `35.semantics/lint/raw_sffi_call.spl` | wired, **`allow` by default** (`_LintMain/config_and_model.spl:230`); `deny` only under Robust/Critical |
| `FfiManifest` / `validate_library` arity check for `dlopen`'d providers | `src/lib/nogc_sync_mut/ffi/ffi_signature.spl` | implemented and tested, **zero production callers** |
| unbacked-extern ratchet + `rt_*` call ratchet + unresolved-symbol guard | `scripts/check/` | live, but they FREEZE debt; they verify nothing |

Consequence: **an extern with no runtime backing silently returns nil instead
of failing** (`doc/08_tracking/bug/unregistered_extern_silent_nil_2026-08-01.md`).
As of 2026-08-23, 1,501 of 3,959 distinct extern symbols (37.9%) are neither
backed nor `@unsafe`-tagged. Audit and full list:
`doc/09_report/sffi_signing_audit_2026-08-23.md`; open items:
`doc/08_tracking/bug/sffi_no_signing_raw_sffi_call_default_allow_2026-08-23.md`.

When adding a binding: put the raw call in the smallest function carrying an
explicit `@unsafe(reason: "...", capabilities: [ffi])`, and confirm it is backed
with `sh scripts/check/extern-backing-census.shs` — the single source of truth,
which reads `nm` off real link artifacts rather than grepping text.

---

<!-- antigravity-early-defect-detection-2026-11-18 -->

## Early SFFI Preflight Facts and ABI/Resource Lints (`WP-07`, 2026-11-18)

Reconciled with [early_defect_detection_2026-11-18.md](../../../03_plan/compiler/early_defect_detection_2026-11-18.md) (`ED-01`, `ED-04`, `ED-T21..ED-T23`, `ED-T34`):

### SFFI Preflight Fact Contracts (`sffi_preflight_facts_v1.spl`)

Foreign provider verification reuses the canonical diagnostic and cache pipeline rather than a separate FFI error engine (`src/compiler/35.semantics/lint/sffi_preflight_facts_v1.spl`, `src/lib/nogc_sync_mut/sffi/sffi_signature.spl`):

- Each `extern fn` / `@c_abi` boundary emits an immutable target-explicit preflight fact binding declaration identity and span, target triple, pointer width, endianness, C ABI/calling convention, admitted header/library artifact digest (when available), required export symbol/ordinal/weak policy, and explicit verification state (`validated`, `incompatible`, `pending`, or `unavailable`).
- **Normal build vs. full lint (`ED-02`, `ED-T23`, `ED-T34`):** Normal compilation enforces mandatory call typing, local representation/ABI compatibility, and already-admitted `Low`-cost export metadata without cold-scanning archives or hashing external SDK trees on cache miss; when optional preflight bytes are absent, it records `unavailable` and leaves final link authoritative rather than claiming exports were verified. Full lint performs `Medium`/`High` header/archive/signature audits and caches reusable target-bound indexes.

### Target-Explicit `@c_abi` Obligations (`SPL-SFFI-ABI-001`)

`src/compiler/35.semantics/lint/sffi_abi_mismatch.spl` and `src/compiler/90.tools/lint/rules/sffi_abi_mismatch_rule.spl` enforce `SPL-SFFI-ABI-001` (`ED-04`, `ED-T21`):

- Every `@c_abi` / foreign signature is checked against the explicit target data layout for integer/float width, signedness, register-class family, platform-dependent C widths (`c_long`, `size_t`, pointer width), and imported custom-primitive or unit backing types.
- Bare Simple `text` or non-transparent aggregates without an explicit C ABI representation/wrapper are rejected, and a matching exported symbol name in a link artifact never overrides an ABI width/signedness/unit mismatch.

### Constrained-Unit Return Validation (`SPL-SFFI-RANGE-001`)

When an SFFI wrapper lifts a raw foreign scalar or pointer return into a constrained unit, bounded custom primitive, non-null handle, or sentinel-checked status type, `SPL-SFFI-RANGE-001` requires explicit range/sentinel validation inside the wrapper's minimal `unsafe(capabilities: [ffi])` scope before constructing the safe Simple return value (returning `Result<T, SffiError>` or `Option<T>` as specified by the boundary contract rather than passing unchecked raw values through).

### Raw-Extern and Foreign-Resource Boundary Metadata

`src/compiler/90.tools/lint/rules/raw_sffi_rule.spl` (`RAW-RT-001`) and `src/compiler/90.tools/lint/rules/unwrapped_foreign_resource_rule.spl` publish structured boundary metadata onto canonical `DiagnosticV1` findings:

- **Raw-extern containment:** Flags direct `extern fn` invocations outside an explicit `@unsafe(reason: "...", capabilities: [ffi])` boundary and attaches reviewed facade metadata only where exact contract-preserving rewrites exist (never auto-inserting `unsafe` or converting sentinel failures into `nil`/`0`).
- **Foreign-resource wrapping:** Tracks foreign handle acquisition sites so raw integer/pointer handles escaping without an owning resource/wrapper type carry explicit allocator/destructor obligation metadata under `DiagnosticRulePolicy` profile schedules.
