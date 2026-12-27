# Lane W5-MEMLIMIT-MIXIN-P2 Audit, Fix, and Verification Receipt (2026-12-27)

- **Branch / Base:** `work/rel100-w5-memlimit-mixin-p2-20261227` from `origin/release/1.0.0`
- **Host:** Linux (`linux_x86_64`)
- **Binaries / toolchains used:**
  - Rust seed interpreter: `/home/yoon/dev/wt-rel100-bootstrap/build/rust-target/bootstrap/simple test --mode=interpreter --no-db`
  - Host C compiler for `runtime_native.c` live selfchecks: `clang -std=gnu11` (plus `-Wall -Wextra -fsyntax-only`)

---

## 1. `simple_memory_limit_mb_only_logged_by_self_hosted_2026-12-24`

- **Canonical shard:** `doc/08_tracking/bug/db/simple_memory_limit_mb_only_logged_by_self_hosted_2026-12-24.sdn`
- **Primary files:**
  - `src/runtime/platform/runtime_memory_limit.h` (new, static-linkage RSS enforcement header)
  - `src/runtime/runtime_native.c` (`__simple_runtime_init`, `__simple_runtime_shutdown`, `rt_core_alloc_registered`)
  - `src/app/mcp/startup_log.spl`, `src/app/simple_lsp_mcp/startup_log.spl` (comment cross-reference; `env_get` guard pattern preserved)
- **Recommended disposition:** **`MOVE TO VP`** (runtime enforcement is implemented in `runtime_native.c` and verified live against compiled `runtime_native.c` binaries across all 7 scenarios in `runtime_memory_limit_spec.spl`; moves to `verification_pending` until a rebuilt self-hosted `simple` / `simple_mcp_server` binary executes under `SIMPLE_MEMORY_LIMIT_MB` in the next bootstrap verification pass)

### Audit Findings
1. `SIMPLE_MEMORY_LIMIT_MB` (and legacy `SIMPLE_TEST_MEMORY_LIMIT_MB`) was enforced only in the Rust seed (`src/compiler_rust/compiler/src/watchdog.rs`, `memory_guard.rs`, `driver/src/cli/native_build.rs`).
2. Every hosted self-hosted binary (`simple`, `simple_build_runner`, `simple_test_runner`, `simple_mcp_server`, `simple_lsp_mcp_server`, and user native executables) links `src/runtime/runtime_native.c` and calls `__simple_runtime_init()` at startup (`entry_point.spl`, `llvm_native_link_hosted_support.spl`), which was previously an empty function (`void __simple_runtime_init(void) {}`).
3. `src/app/mcp/startup_log.spl` and `src/app/simple_lsp_mcp/startup_log.spl` logged `SIMPLE_MEMORY_LIMIT_MB` to `.simple/logs/<server>_startup.log` (and their exact `env_get` shape is guarded by `scripts/check/check-env-get-dead-fallback-guard.shs`), so self-hosted processes launched by `scripts/setup/setup.shs:350` or `src/app/dashboard/framework_policy.spl:230` ran without enforcement.

### Exact Fixes Applied
1. Added `src/runtime/platform/runtime_memory_limit.h` with internal (`static`) linkage (zero new exported symbols in the Stage 4 core-runtime archive contract):
   - Reads `SIMPLE_MEMORY_LIMIT_MB` (falling back to `SIMPLE_TEST_MEMORY_LIMIT_MB` when unset/empty), using `_dupenv_s` on `_MSC_VER` / `_WIN32 && _UCRT` for MinGW/UCRT parity.
   - Unset, empty, or `"0"` disables enforcement with zero overhead (no `/proc` read, no background thread).
   - Positive integer `N` (MiB) enforces `RSS <= N * 1024 * 1024` across Linux (`/proc/self/statm`), macOS (`proc_pidinfo(PROC_PIDTASKINFO)`), FreeBSD (`sysctl(CTL_KERN, KERN_PROC, KERN_PROC_PID)`), and Windows (`K32GetProcessMemoryInfo`):
     1. Synchronously at `__simple_runtime_init()` startup.
     2. Periodically (~every 1 MiB of `rt_alloc` traffic via `spl_mem_limit_on_alloc`) so short-lived burst allocations cannot exit before a poll tick.
     3. Continuously on a detached background watchdog thread (50 ms poll, using `SIMPLE_XRAY_STARTUP_PTHREAD_CREATE_V1` on POSIX and `CreateThread` on Windows) so non-`rt_alloc` (`malloc`/`mmap`/LLVM) RSS growth is caught.
   - On exceedance, writes `error: simple-runtime aborted: RSS <rss_mb>MB exceeds SIMPLE_MEMORY_LIMIT_MB=<limit_mb>MB` to stderr (stack-formatted, no heap allocation) and exits with status `137` (matching `watchdog.rs`).
2. Wired `spl_mem_limit_init()` into `__simple_runtime_init()`, `spl_mem_limit_shutdown()` into `__simple_runtime_shutdown()`, and `spl_mem_limit_on_alloc((size_t)size)` into `rt_core_alloc_registered()` in `src/runtime/runtime_native.c`.
3. Added `src/runtime/test/rt_memory_limit_selfcheck.c` and `test/01_unit/runtime/runtime_memory_limit_spec.spl` covering unset, `0`, generous `4096`, tiny startup `1` (exit 137), `rt_alloc` burst `24` (exit 137), raw `malloc` watchdog `24` (exit 137), and `SIMPLE_TEST_MEMORY_LIMIT_MB=1` fallback (exit 137).

### Passing Verification Evidence (`>= 2` distinct existing `_spec.spl` files + new spec)
- Existing specs (`--mode=interpreter --no-db`):
  - `test/01_unit/runtime/runtime_bdd_exit_status_spec.spl`: **1/1 passed**
  - `test/01_unit/runtime/mem_guard_owner_report_spec.spl`: **1/1 passed**
  - `test/01_unit/app/dashboard_framework_policy_spec.spl`: **9/9 passed**
- New runtime enforcement spec (`--mode=interpreter --no-db`, compiles & executes `runtime_native.c` live):
  - `test/01_unit/runtime/runtime_memory_limit_spec.spl`: **1/1 passed** (all 7 live runtime scenarios verified)
- Static & platform contract checks:
  - `sh test/01_unit/runtime/mingw_ucrt_runtime_compile_contract_test.shs`: **PASS**
  - `clang -fsyntax-only -Wall -Wextra -std=gnu11 -Isrc/runtime -Isrc/runtime/platform src/runtime/platform/runtime_memory_limit.h`: **PASS** (0 warnings)

---

## 2. `selfhosted_frontend_does_not_know_mixin_2026-12-25`

- **Canonical shard:** `doc/08_tracking/bug/db/selfhosted_frontend_does_not_know_mixin_2026-12-25.sdn`
- **Primary files:**
  - `src/compiler/10.frontend/core/_Ast/decl_nodes.spl`
  - `src/compiler/10.frontend/core/ast.spl`
  - `src/compiler/10.frontend/core/lexer.spl`
  - `src/compiler/10.frontend/core/_ParserDecls/fn_struct_decls.spl`
  - `src/compiler/10.frontend/core/parser_decls.spl`
  - `src/compiler/10.frontend/core/_ParserDecls/enum_module_body.spl`
  - `src/compiler/10.frontend/_FlatAstBridge/module_assembly.spl`
- **Recommended disposition:** **`MOVE TO VP`** (self-hosted frontend, flat AST bridge, HIR `required_field_init_v1`, MIR `lower_struct_construct_core`, and self-hosted interpreter execution are all implemented and verified green in `mixin_declaration_lowering_spec.spl` with 8/8 passing examples; moves to `verification_pending` until a rebuilt self-hosted Stage-2/Stage-3 binary runs mixin programs natively)

### Audit Findings
1. `TOK_KW_MIXIN` (`203`) existed in `tokens.spl`, but `enum_module_body.spl` had no declaration arm for `mixin Name:` or `pub mixin Name:`, so top-level `mixin` declarations fell through to expression parsing (`primary_expr.spl:458`), which unconditionally parsed `mixin(code_text)` as `__mixin(...)`.
2. In `fn_struct_decls.spl`, `class X with Mixin:` discarded mixin names (except a single-name trait candidate on classes with direct methods) and did not parse generic type arguments (`with Box<i64>`). Inside class/struct bodies, `use Mixin` / `use Mixin<T>` was not handled and was misparsed as fields named `use` and `Mixin`.
3. Consequently, `ParserClass`/`ParserStruct` lacked mixin fields and methods, causing `20.hir` (`required_field_init_v1.spl` `has_declared_field`) and `50.mir` (`lower_struct_construct_core`) to reject valid mixin field initializers with `E_CTOR_UNKNOWN_FIELD`.

### Exact Fixes Applied
1. `src/compiler/10.frontend/core/_Ast/decl_nodes.spl` & `src/compiler/10.frontend/core/ast.spl`:
   - Added `DECL_FLAG_MIXIN = 2048`, `decl_set_mixin`, `decl_get_is_mixin`, `decl_set_mixins`, and `decl_get_mixins` (reusing existing `decl_flags`, `decl_body_stmts`, and `decl_imports` slots with zero arena-layout or `ParserModule` ABI changes).
2. `src/compiler/10.frontend/core/_ParserDecls/enum_module_body.spl`:
   - Added `current_mixin_is_decl()` lookahead distinguishing `mixin Name:` / `pub mixin Name<T>:` declarations from `mixin(code_text)` builtin calls (preserving `primary_expr.spl` and `mixin_expr_spec.spl`).
3. `src/compiler/10.frontend/core/_ParserDecls/fn_struct_decls.spl`, `parser_decls.spl`, `lexer.spl`:
   - Added `parse_mixin_decl()`, optional `requires` clause on mixins, generic type-argument parsing on `with Mixin<T>` and body `use Mixin<T>` (calling `lex_mark_current_token_as_generic_close()` on `>` so following dedents are never swallowed as `>` line continuations), and recorded applied mixin references via `decl_set_mixins`.
   - Skipped phantom `impl` emission for `mixin` declarations (matching `trait`).
4. `src/compiler/10.frontend/_FlatAstBridge/module_assembly.spl`:
   - Pre-scanned module `mixin` declarations so composition resolves regardless of declaration order.
   - Expanded applied mixins (including generic type-argument substitution, multiple mixins, and transitive mixins with cycle guard) directly into the target `class`/`struct` field list (with own-field conflict precedence) and inherent `impl` methods (rewriting `self`/`me` receiver type to the target class/struct, skipping abstract required methods, and keeping own-method overrides).
   - Preserved `class X with Trait:` trait conformance when the `with` target is not a `mixin`; reported unknown body-`use` mixin names cleanly.
   - Because expanded fields populate `ParserClass.fields` and `ParserStruct.fields`, both `20.hir` (`required_field_init_v1.spl`) and `50.mir` (`lower_struct_construct_core`) automatically recognize mixin fields as declared fields while continuing to reject unknown fields with `E_CTOR_UNKNOWN_FIELD`.

### Passing Verification Evidence (`>= 2` distinct existing `_spec.spl` files + new spec)
- Existing specs (`--mode=interpreter --no-db`):
  - `test/01_unit/compiler_core/mixin_expr_spec.spl`: **4/4 passed**
  - `test/01_unit/compiler/20.hir/trait_imported_by_alias_repro_spec.spl`: **2/2 passed**
  - `test/01_unit/compiler/hir/ctor_unknown_field_repro_spec.spl`: **3/3 passed**
  - `test/01_unit/compiler/50.mir/ctor_unknown_field_prevention_spec.spl`: **3/3 passed**
- New self-hosted frontend + HIR + MIR + interpreter spec (`--mode=interpreter --no-db`):
  - `test/01_unit/compiler/10.frontend/mixin_declaration_lowering_spec.spl`: **8/8 passed** (class `with`, struct `with`, class body `use`, struct body `use`, `pub mixin Box<T>` + `use Box<i64>`, multiple + transitive mixins, `E_CTOR_UNKNOWN_FIELD` rejection on bogus fields, and `class Dog with Namer` trait conformance)
