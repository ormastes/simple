//! Simple Language - Unified CLI
//!
//! Usage like Python:
//!   simple              - Start interactive REPL
//!   simple file.spl     - Run source file
//!   simple file.smf     - Run compiled binary
//!   simple -c "code"    - Run code string
//!   simple compile src.spl [-o out.smf]  - Compile to SMF
//!   simple watch file.spl  - Watch and auto-recompile
//!
//! TODO(P2/driver): port this whole Rust driver crate to pure Simple.
//! Per CLAUDE.md, all code must live in .spl/.shs — this crate is the
//! bootstrap seed only. The production binary is self-hosted at bin/simple
//! and built from src/app/cli/main.spl + src/app/test_runner_new/**.
//! Until the port lands, fixes here (e.g. test_runner/runner.rs system-spec
//! fast-path bypass) must be mirrored on the pure-Simple side or the seed
//! and production binaries drift. Tracked under area=driver in doc/TODO.md.
//!
//! --- Port inventory (2026-04-13, Agent Q beachhead) ---
//!
//! ALREADY PORTED (Rust copy is seed-only; MIRROR comments added):
//!   * cli/** command dispatch           -> src/app/cli/main.spl (+ app.io.cli_ops)
//!   * cli/test_runner/runner.rs         -> src/app/test_runner_new/** (full runner
//!     already powers `bin/simple test`; the
//!     static fast-path bypass is N/A on the
//!     Simple side — there is no static fast
//!     path there yet)
//!   * string_interner.rs                -> src/app/test_runner_new/string_interner.spl
//!   * dependency_cache.rs               -> src/app/watch/deps.spl
//!     + src/app/watch/watcher.spl
//!   * todo_parser.rs (consumer)         -> src/app/todo_scan/main.spl
//!   * cli/code_quality (lint/fmt)       -> src/app/lint, src/app/formatter
//!   * cli/check                         -> src/app/cli/check.spl
//!   * cli/repl                          -> src/app/repl, app.io.cli_ops.cli_run_repl
//!   * cli/llm_tools (mcp/diff/ctx)      -> src/app/mcp, src/app/diff, src/app/context
//!   * cli/doc_gen (todo/feature/task)   -> src/app/todo_gen, src/app/feature_gen,
//!     src/app/task_gen, src/app/spipe_docgen
//!   * cli/help + version                -> src/app/cli/main.spl (inline)
//!
//! NEW PEER ADDED THIS SLICE:
//!   * is_system_spec predicate          -> src/app/test_runner_new/test_runner_helpers.spl
//!     (mirrors runner.rs:733 system-spec gate)
//!
//! REMAINING (Rust-only, not yet ported — pick next for future slices):
//!   * auth_db.rs / oauth_flow.rs (OAuth/user auth DB)            313/404 LOC
//!   * bug_db.rs                                                  837 LOC
//!   * feature_db.rs                                             1130 LOC
//!   * todo_db.rs                                                 990 LOC
//!   * unified_db.rs                                              595 LOC
//!   * test_db/** (Rust test record DB)                           large
//!   * signature.rs (qualified-ignore SHA256 sign/verify)         297 LOC
//!   * simple_test.rs / exec_core.rs (bootstrap test exec)        730/779 LOC
//!   * startup_metrics.rs + prefetch.rs                           326/350 LOC
//!   * gpu_init.rs + resource_manager.rs                          556/397 LOC
//!   * early_startup.rs + lazy_init.rs                            272/408 LOC
//!   * log.rs (tracing_subscriber init)                           167 LOC
//!   * db_lock.rs / jj_state.rs / task_db.rs                      156/260/276 LOC
//!   * compile_options.rs (already half-wrapped)                  588 LOC
//!   * interpreter.rs (Rust interpreter glue; the Simple interpreter
//!     itself already lives under src/compiler/runtime_interp)    540 LOC
//!
//! Next realistic slice: pick one of `log.rs`, `startup_metrics.rs`, or
//! `db_lock.rs` — they're small, self-contained, and have no pure-Simple
//! peer yet. See doc/TODO.md area=driver for ordering.

// Allocation accounting wraps the REAL allocator (mimalloc by default) rather
// than replacing it, so `SIMPLE_MEM_TRACE=1` reports on the same allocator the
// production binary uses. See compiler/src/mem_trace.rs.
#[cfg(feature = "alloc-mimalloc")]
#[global_allocator]
static GLOBAL: simple_compiler::mem_trace::TrackingAlloc<mimalloc::MiMalloc> =
    simple_compiler::mem_trace::TrackingAlloc::new(mimalloc::MiMalloc);

#[cfg(not(feature = "alloc-mimalloc"))]
#[global_allocator]
static GLOBAL: simple_compiler::mem_trace::TrackingAlloc<std::alloc::System> =
    simple_compiler::mem_trace::TrackingAlloc::new(std::alloc::System);

#[cfg(unix)]
mod bootstrap_session;

use std::path::{Path, PathBuf};

use simple_common::target::Target;
use simple_driver::cli::analysis::{run_info, run_query};
use simple_driver::cli::audit::{run_replay, run_spec_coverage};
use simple_driver::cli::basic::{
    create_runner, resolve_existing_input_path, run_code, run_file_with_args, watch_file,
    with_strict_runtime_family_for_target,
};
use simple_driver::cli::check::{CheckOptions, run_check};
use simple_driver::cli::code_quality::{run_fmt, run_lint};
use simple_driver::cli::gen_lean::run_gen_lean;
use simple_driver::cli::help::{print_sffi_gen_help, print_help, print_test_help, print_version, version};
use simple_driver::cli::llm_tools::{run_constr, run_context, run_diff, run_mcp};
use simple_driver::cli::migrate::run_migrate;
use simple_driver::cli::native_build::handle_native_build;
use simple_driver::cli::repl::run_repl;
use simple_driver::cli::sandbox::{apply_sandbox, parse_sandbox_config};
use simple_driver::cli::security::run_security;
use simple_driver::cli::test_runner;
use simple_driver::cli::verify::run_verify;
#[cfg(feature = "tui")]
use simple_driver::cli::tui::run_tui_repl;
use simple_driver::cli::doc_gen::{
    run_bug_gen, run_check_dbs, run_feature_gen, run_spec_gen, run_task_gen, run_todo_gen, run_todo_scan,
    run_traceability_check, run_tracking,
};
use simple_driver::cli::qualify_ignore::{handle_qualify_ignore, parse_qualify_ignore_args};
use simple_driver::seed_warning::{print_seed_warning, seed_warning_suppressed};

// Import our new command modules
use simple_driver::cli::commands::*;

fn warn_seed_binary(args: &[String]) {
    if !seed_warning_suppressed(args) {
        print_seed_warning();
    }
}

// ---------------------------------------------------------------------------
// Table-driven command dispatch
// ---------------------------------------------------------------------------

/// Handler type – covers the different function signatures used by CLI commands.
enum Handler {
    /// `fn(&[String]) -> i32`
    Args(fn(&[String]) -> i32),
    /// `fn() -> i32`  (no args)
    NoArgs(fn() -> i32),
    /// `fn(&[String], bool, bool) -> i32`  (args + gc_log + gc_off)
    ArgsGc(fn(&[String], bool, bool) -> i32),
    /// Custom handler that receives everything and returns exit code
    Custom(fn(&CommandContext) -> i32),
}

/// Everything a command handler might need.
struct CommandContext<'a> {
    args: &'a [String],
    gc_log: bool,
    gc_off: bool,
}

/// One row in the command table.
struct CommandEntry {
    /// CLI name (e.g. "compile", "targets")
    name: &'static str,
    /// Relative path to the Simple app, e.g. "src/app/compile/main.spl"
    app_path: &'static str,
    /// Rust fallback handler
    rust_handler: Handler,
    /// Env var that forces Rust handler (e.g. "SIMPLE_COMPILE_RUST")
    env_override: &'static str,
    /// Flags that require the Rust handler (empty = none)
    needs_rust_flags: &'static [&'static str],
}

/// Execute a command entry: Simple-first with Rust fallback.
fn dispatch_command(entry: &CommandEntry, ctx: &CommandContext) -> i32 {
    let pure_simple_tool = command_is_pure_simple_tool(entry.name);

    // Explicit repair-only escape hatch. Normal `simple test` remains pure-Simple;
    // this exact opt-in keeps test evidence available while a stale deployed
    // self-hosted runner is rebuilt.
    if entry.name == "test"
        && temporary_rust_test_runner_override(std::env::var("SIMPLE_TEST_RUNNER_RUST").ok().as_deref())
    {
        return run_rust_handler(&entry.rust_handler, ctx);
    }

    if entry.name == "native-build"
        && native_build_rust_override(std::env::var("SIMPLE_NATIVE_BUILD_RUST").ok().as_deref())
    {
        return run_rust_handler(&entry.rust_handler, ctx);
    }

    // Cross-target executable builds still need the Rust handler. Object emission is
    // already implemented by the Simple path and must not be linked into an executable.
    if entry.name == "native-build" && native_build_wants_cross_target(ctx.args) {
        return run_rust_handler(&entry.rust_handler, ctx);
    }

    // 1. Check env var override → Rust
    if !pure_simple_tool && !entry.env_override.is_empty() && std::env::var(entry.env_override).is_ok() {
        return run_rust_handler(&entry.rust_handler, ctx);
    }

    // 2. Check if any args require the Rust handler
    if !pure_simple_tool && !entry.needs_rust_flags.is_empty() {
        let needs_rust = ctx.args[1..].iter().any(|a| {
            entry
                .needs_rust_flags
                .iter()
                .any(|f| a.as_str() == *f || a.starts_with(f))
        });
        if needs_rust {
            return run_rust_handler(&entry.rust_handler, ctx);
        }
    }

    // Help must not pay for the command's implementation closure. This sits
    // above the `test` runner-selection branches below so a help request never
    // reaches the single-runner or light-daemon client either.
    if let Some(help_app) = tool_help_entry_for(entry.name, &ctx.args[1..]) {
        if let Some(code) = dispatch_to_simple_app(help_app, ctx.args, ctx.gc_log, ctx.gc_off) {
            return code;
        }
    }

    if entry.name == "test" {
        if test_should_use_single_runner(ctx.args) {
            if let Some(code) = dispatch_to_simple_app(
                "src/app/test_runner_new/test_runner_single.spl",
                ctx.args,
                ctx.gc_log,
                ctx.gc_off,
            ) {
                return code;
            }
        }
        if test_should_use_light_daemon_client(ctx.args) {
            if let Some(code) = dispatch_to_simple_app(
                "src/app/test_runner_new/test_runner_client.spl",
                ctx.args,
                ctx.gc_log,
                ctx.gc_off,
            ) {
                return code;
            }
        }
    }

    // 3. Try Simple app
    if !entry.app_path.is_empty() {
        if let Some(code) = dispatch_to_simple_app(entry.app_path, ctx.args, ctx.gc_log, ctx.gc_off) {
            return code;
        }
    }

    if pure_simple_tool {
        eprintln!(
            "error: pure-Simple tool '{}' unavailable; refusing Rust fallback",
            entry.name
        );
        return 1;
    }

    // 4. Fallback → Rust
    run_rust_handler(&entry.rust_handler, ctx)
}

fn test_should_use_single_runner(args: &[String]) -> bool {
    args.iter().skip(1).any(|arg| arg == "--no-session-daemon")
}

fn test_should_use_light_daemon_client(args: &[String]) -> bool {
    test_requests_interpreter_mode(args)
        && args
            .iter()
            .skip(1)
            .any(|arg| !arg.starts_with('-') && arg.ends_with(".spl"))
}

fn test_requests_interpreter_mode(args: &[String]) -> bool {
    let mut i = 1;
    while i < args.len() {
        let arg = &args[i];
        if arg == "--compile" {
            return false;
        }
        if arg == "--mode" && i + 1 < args.len() {
            return args[i + 1] == "interpreter";
        }
        if let Some(mode) = arg.strip_prefix("--mode=") {
            return mode == "interpreter";
        }
        if let Some(mode) = arg.strip_prefix("--compile=") {
            return mode == "interpreter";
        }
        i += 1;
    }
    true
}

/// True for cross-target executable builds owned by the Rust handler.
fn native_build_wants_cross_target(args: &[String]) -> bool {
    let args = &args[1..];
    args.iter().any(|a| a == "--target" || a.starts_with("--target=")) && !args.iter().any(|a| a == "--emit-object")
}

fn native_build_rust_override(value: Option<&str>) -> bool {
    value == Some("1")
}

fn temporary_rust_test_runner_override(value: Option<&str>) -> bool {
    value == Some("1")
}

/// The thin pure-Simple entry that prints `lint|fmt|fix|test` help.
///
/// A tool command's real entry resolves its whole implementation closure before
/// `main()` can reach its help branch, so `simple lint --help` cost 533 `.spl`
/// opens and `simple test --help` cost 10,151 opens and then printed
/// `Error: unknown option: --help` instead of any help. `use lazy` is loaded
/// eagerly by this interpreter and a function-local `use` drops the module out
/// of the JIT, so the fix is to dispatch a DIFFERENT, closure-free entry for a
/// help request. `src/app/cli/dispatch.spl` routes identically, from the same
/// predicate owner (`src/app/cli/tool_help.spl`).
/// See doc/08_tracking/bug/subcommand_help_loads_implementation_closure_2026-09-12.md
const TOOL_HELP_ENTRY: &str = "src/app/cli/tool_help_entry.spl";

/// `lint|fmt|fix` help rule, identical to `lint_entry.spl`'s own
/// `args_request_help`: help iff there is no argument after the command, or
/// exactly one and it is `--help`/`-h`. Deliberately NOT "any argument is
/// `--help`" -- `simple lint foo.spl --help` lints `foo.spl` today.
fn lint_family_help_request(rest: &[String]) -> bool {
    match rest.len() {
        0 => true,
        1 => rest[0] == "--help" || rest[0] == "-h",
        _ => false,
    }
}

/// `test` help rule: `--help`/`-h` in any position. Every position errors
/// today, so there is no behaviour to preserve, and this matches the predicate
/// `handle_test_rust` already uses. A bare `simple test` runs the suite and is
/// not a help request.
fn test_help_request(rest: &[String]) -> bool {
    rest.iter().any(|a| a == "--help" || a == "-h")
}

/// App path to dispatch for a tool help request, or None when this is not one.
fn tool_help_entry_for(command: &str, rest: &[String]) -> Option<&'static str> {
    let requested = match command {
        "lint" | "fmt" | "fix" => lint_family_help_request(rest),
        "test" => test_help_request(rest),
        _ => return None,
    };
    if requested {
        Some(TOOL_HELP_ENTRY)
    } else {
        None
    }
}

fn command_is_pure_simple_tool(name: &str) -> bool {
    matches!(
        name,
        "test"
            | "test-daemon"
            | "check"
            | "examples-check"
            | "native-build"
            | "vscode"
            | "electron"
            | "fmt"
            | "lint"
            | "fix"
            | "i18n"
            | "migrate"
            | "mcp"
            | "diff"
            | "context"
            | "query"
            | "info"
            | "spec-coverage"
            | "replay"
            | "gen-lean"
            | "feature-gen"
            | "task-gen"
            | "bug-gen"
            | "spec-gen"
            | "todo-scan"
            | "todo-gen"
            | "brief"
            | "dashboard"
            | "coverage"
            | "spl-coverage"
            | "depgraph"
            | "lsp"
            | "dap"
            | "spipe-docgen"
            | "spec-to-sspec"
            | "security"
            | "verify"
            | "doc-coverage"
            | "stats"
    )
}

fn run_rust_handler(handler: &Handler, ctx: &CommandContext) -> i32 {
    match handler {
        Handler::Args(f) => f(ctx.args),
        Handler::NoArgs(f) => f(),
        Handler::ArgsGc(f) => f(ctx.args, ctx.gc_log, ctx.gc_off),
        Handler::Custom(f) => f(ctx),
    }
}

// ---------------------------------------------------------------------------
// Rust handler wrappers (adapt existing functions to uniform signatures)
// ---------------------------------------------------------------------------

fn handle_targets_wrapper() -> i32 {
    handle_targets()
}
fn handle_linkers_wrapper() -> i32 {
    handle_linkers()
}
fn handle_install_wrapper() -> i32 {
    handle_install()
}
fn handle_list_wrapper() -> i32 {
    handle_list()
}
fn handle_tree_wrapper() -> i32 {
    handle_tree()
}

fn handle_check_wrapper(ctx: &CommandContext) -> i32 {
    handle_check_impl(ctx.args)
}

fn handle_watch_wrapper(ctx: &CommandContext) -> i32 {
    if ctx.args.len() < 2 {
        eprintln!("error: watch requires a source file");
        eprintln!("Usage: simple watch <file.spl>");
        return 1;
    }
    let path = PathBuf::from(&ctx.args[1]);
    watch_file(&path)
}

fn handle_qualify_ignore_wrapper(ctx: &CommandContext) -> i32 {
    let qi_args = parse_qualify_ignore_args(&ctx.args[1..]);
    match handle_qualify_ignore(qi_args) {
        Ok(()) => 0,
        Err(e) => {
            eprintln!("error: {}", e);
            1
        }
    }
}

fn handle_i18n_wrapper(args: &[String]) -> i32 {
    simple_driver::cli::i18n::run_i18n(args)
}

fn handle_ui_wrapper(_ctx: &CommandContext) -> i32 {
    eprintln!("error: the UI command requires Simple app dispatch support");
    eprintln!("Use a Simple binary built with UI app support, or run the UI app source directly.");
    1
}

fn handle_sffi_gen_wrapper(_ctx: &CommandContext) -> i32 {
    print_sffi_gen_help();
    0
}

fn handle_plugin_wrapper(_ctx: &CommandContext) -> i32 {
    eprintln!("error: plugin app not found (install Simple or run from project root)");
    1
}

fn handle_wrapper_gen_wrapper(_ctx: &CommandContext) -> i32 {
    eprintln!("error: wrapper-gen app not found (install Simple or run from project root)");
    1
}

fn handle_run_wrapper(args: &[String], gc_log: bool, gc_off: bool) -> i32 {
    // `run` owns its source-file position. Recognize help before passing argv
    // to the compatibility handler, which otherwise opens it as a filename.
    if args.len() == 2 && matches!(args[1].as_str(), "--help" | "-h") {
        eprintln!("Usage: simple run <file.spl> [args...]");
        return 0;
    }
    handle_run(args, gc_log, gc_off)
}

// ---------------------------------------------------------------------------
// Command table
// ---------------------------------------------------------------------------

const COMMAND_TABLE: &[CommandEntry] = &[
    // Build system (bootstrap, lint, fmt, check, etc.)
    CommandEntry {
        name: "build",
        app_path: "src/compiler/80.driver/build/cli_entry.spl",
        rust_handler: Handler::ArgsGc(handle_build),
        env_override: "",
        needs_rust_flags: &["agents"],
    },
    // Compilation commands
    CommandEntry {
        name: "compile",
        app_path: "src/app/compile/main.spl",
        rust_handler: Handler::Args(handle_compile),
        env_override: "SIMPLE_COMPILE_RUST",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "native-build",
        app_path: "src/app/cli/native_build_main.spl",
        rust_handler: Handler::Args(handle_native_build),
        env_override: "",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "targets",
        app_path: "src/app/targets/main.spl",
        rust_handler: Handler::NoArgs(handle_targets_wrapper),
        env_override: "SIMPLE_TARGETS_RUST",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "linkers",
        app_path: "src/app/linkers/main.spl",
        rust_handler: Handler::NoArgs(handle_linkers_wrapper),
        env_override: "SIMPLE_LINKERS_RUST",
        needs_rust_flags: &[],
    },
    // Web framework
    CommandEntry {
        name: "web",
        app_path: "src/app/web/main.spl",
        rust_handler: Handler::Args(handle_web),
        env_override: "SIMPLE_WEB_RUST",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "vscode",
        app_path: "src/app/cli/vscode_entry.spl",
        rust_handler: Handler::Args(handle_vscode),
        env_override: "",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "electron",
        app_path: "src/app/cli/electron_entry.spl",
        rust_handler: Handler::Args(handle_electron),
        env_override: "",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "ui",
        app_path: "src/app/ui/cli_entry.spl",
        rust_handler: Handler::Custom(handle_ui_wrapper),
        env_override: "",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "theme-sync",
        app_path: "src/app/cli/theme_sync.spl",
        rust_handler: Handler::Custom(|_| {
            eprintln!("error: theme-sync app not found (install Simple or run from project root)");
            1
        }),
        env_override: "",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "llm-process-gen",
        app_path: "src/app/llm_process_gen/main.spl",
        rust_handler: Handler::Custom(|_| {
            eprintln!("error: llm-process-gen app not found (install Simple or run from project root)");
            1
        }),
        env_override: "",
        needs_rust_flags: &[],
    },
    // Direct Tauri entry — lightweight path that outputs JSON IPC to stdout
    CommandEntry {
        name: "tauri-entry",
        app_path: "src/app/ui.tauri/tauri_entry.spl",
        rust_handler: Handler::Custom(|_| {
            eprintln!("error: tauri-entry app not found");
            1
        }),
        env_override: "",
        needs_rust_flags: &[],
    },
    // File watching
    CommandEntry {
        name: "watch",
        app_path: "src/app/watch/main.spl",
        rust_handler: Handler::Custom(handle_watch_wrapper),
        env_override: "SIMPLE_WATCH_RUST",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "examples-check",
        app_path: "src/app/cli/examples_check_entry.spl",
        rust_handler: Handler::Args(handle_examples_check),
        env_override: "",
        needs_rust_flags: &[],
    },
    // Testing stays pure-Simple unless the explicit repair-only override above is set.
    CommandEntry {
        name: "test",
        app_path: "src/app/test_runner_new/main.spl",
        rust_handler: Handler::ArgsGc(handle_test_rust),
        env_override: "",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "test-daemon",
        app_path: "src/app/test_daemon/main.spl",
        rust_handler: Handler::Custom(|_| {
            eprintln!("error: test-daemon app not found");
            1
        }),
        env_override: "",
        needs_rust_flags: &[],
    },
    // Code quality
    CommandEntry {
        name: "lint",
        app_path: "src/app/cli/lint_entry.spl",
        rust_handler: Handler::Args(run_lint),
        env_override: "",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "fix",
        app_path: "src/app/cli/lint_entry.spl",
        rust_handler: Handler::Args(run_lint),
        env_override: "",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "fmt",
        app_path: "src/app/cli/lint_entry.spl",
        rust_handler: Handler::Args(run_fmt),
        env_override: "",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "check",
        app_path: "src/app/cli/check_entry.spl",
        rust_handler: Handler::Custom(handle_check_wrapper),
        env_override: "",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "check-skip",
        app_path: "src/app/check_skip/main.spl",
        rust_handler: Handler::Args(handle_check_skip),
        env_override: "",
        needs_rust_flags: &[],
    },
    // Localization
    CommandEntry {
        name: "i18n",
        app_path: "src/app/i18n/main.spl",
        rust_handler: Handler::Args(handle_i18n_wrapper),
        env_override: "SIMPLE_I18N_RUST",
        needs_rust_flags: &[],
    },
    // Migration and tooling
    CommandEntry {
        name: "migrate",
        app_path: "src/compiler/90.tools/migrate/main.spl",
        rust_handler: Handler::Args(run_migrate),
        env_override: "SIMPLE_MIGRATE_RUST",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "mcp",
        app_path: "src/app/mcp/main.spl",
        rust_handler: Handler::Args(run_mcp),
        env_override: "SIMPLE_MCP_RUST",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "diff",
        app_path: "src/app/diff/main.spl",
        rust_handler: Handler::Args(run_diff),
        env_override: "SIMPLE_DIFF_RUST",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "context",
        app_path: "src/app/context/main.spl",
        rust_handler: Handler::Args(run_context),
        env_override: "SIMPLE_CONTEXT_RUST",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "llm-runtime-control",
        app_path: "src/app/llm_runtime/control_cli.spl",
        rust_handler: Handler::Custom(|_| {
            eprintln!(
                "error: llm-runtime-control app not found (run from project root or rebuild deployed app sources)"
            );
            1
        }),
        env_override: "",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "constr",
        app_path: "src/app/constr/main.spl",
        rust_handler: Handler::Args(run_constr),
        env_override: "SIMPLE_CONSTR_RUST",
        needs_rust_flags: &[],
    },
    // Analysis
    CommandEntry {
        name: "query",
        app_path: "src/app/query/main.spl",
        rust_handler: Handler::Args(run_query),
        env_override: "SIMPLE_QUERY_RUST",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "info",
        app_path: "src/app/info/main.spl",
        rust_handler: Handler::Args(run_info),
        env_override: "SIMPLE_INFO_RUST",
        needs_rust_flags: &[],
    },
    // Auditing
    CommandEntry {
        name: "spec-coverage",
        app_path: "src/app/spec_coverage/main.spl",
        rust_handler: Handler::Args(run_spec_coverage),
        env_override: "SIMPLE_SPEC_COVERAGE_RUST",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "security",
        app_path: "src/app/cli/security_entry.spl",
        rust_handler: Handler::Args(run_security),
        env_override: "",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "replay",
        app_path: "src/app/replay/main.spl",
        rust_handler: Handler::Args(run_replay),
        env_override: "SIMPLE_REPLAY_RUST",
        needs_rust_flags: &[],
    },
    // Code generation
    CommandEntry {
        name: "gen-lean",
        app_path: "src/app/gen_lean/main.spl",
        rust_handler: Handler::Args(run_gen_lean),
        env_override: "SIMPLE_GEN_LEAN_RUST",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "feature-gen",
        app_path: "src/app/feature_gen/main.spl",
        rust_handler: Handler::Args(run_feature_gen),
        env_override: "SIMPLE_FEATURE_GEN_RUST",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "task-gen",
        app_path: "src/app/task_gen/main.spl",
        rust_handler: Handler::Args(run_task_gen),
        env_override: "SIMPLE_TASK_GEN_RUST",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "bug-gen",
        app_path: "src/app/bug_gen/main.spl",
        rust_handler: Handler::Args(run_bug_gen),
        env_override: "SIMPLE_BUG_GEN_RUST",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "spec-gen",
        app_path: "src/app/spec_gen/main.spl",
        rust_handler: Handler::Args(run_spec_gen),
        env_override: "SIMPLE_SPEC_GEN_RUST",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "todo-scan",
        app_path: "src/app/todo_scan/main.spl",
        rust_handler: Handler::Args(run_todo_scan),
        env_override: "SIMPLE_TODO_SCAN_RUST",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "todo-gen",
        app_path: "src/app/todo_gen/main.spl",
        rust_handler: Handler::Args(run_todo_gen),
        env_override: "SIMPLE_TODO_GEN_RUST",
        needs_rust_flags: &[],
    },
    // Dependency analysis
    CommandEntry {
        name: "deps",
        app_path: "src/app/deps/main.spl",
        rust_handler: Handler::Custom(|_| {
            eprintln!("error: deps app not found (install Simple or run from project root)");
            1
        }),
        env_override: "",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "check-dbs",
        app_path: "src/app/cli/check_dbs.spl",
        rust_handler: Handler::Args(run_check_dbs),
        env_override: "SIMPLE_CHECK_DBS_RUST",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "traceability-check",
        app_path: "src/app/traceability/main.spl",
        rust_handler: Handler::Args(run_traceability_check),
        env_override: "SIMPLE_TRACEABILITY_CHECK_RUST",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "tracking",
        app_path: "src/app/tracking/main.spl",
        rust_handler: Handler::Args(run_tracking),
        env_override: "SIMPLE_TRACKING_RUST",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "spipe-docgen",
        app_path: "src/app/spipe_docgen/main.spl",
        rust_handler: Handler::Custom(|_| {
            eprintln!("error: pure Simple spipe-docgen app not found or failed to launch");
            1
        }),
        env_override: "",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "spec-to-sspec",
        app_path: "src/app/spipe_docgen/main.spl",
        rust_handler: Handler::Custom(|_| {
            eprintln!("error: pure Simple spec-to-sspec app not found or failed to launch");
            1
        }),
        env_override: "",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "md-diagram-update",
        app_path: "src/app/md_diagram_update/main.spl",
        rust_handler: Handler::Custom(|_| {
            eprintln!("error: pure Simple md-diagram-update app not found or failed to launch");
            1
        }),
        env_override: "",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "ffi-gen",
        app_path: "src/compiler/90.tools/sffi_gen/main.spl",
        rust_handler: Handler::Custom(handle_sffi_gen_wrapper),
        env_override: "",
        needs_rust_flags: &["--help", "-h"],
    },
    CommandEntry {
        name: "wrapper-gen",
        app_path: "src/app/wrapper_gen/mod.spl",
        rust_handler: Handler::Custom(handle_wrapper_gen_wrapper),
        env_override: "",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "plugin",
        app_path: "src/app/plugin/main.spl",
        rust_handler: Handler::Custom(handle_plugin_wrapper),
        env_override: "",
        needs_rust_flags: &[],
    },
    // Brief view
    CommandEntry {
        name: "brief",
        app_path: "src/app/brief/main.spl",
        rust_handler: Handler::ArgsGc(handle_brief),
        env_override: "SIMPLE_BRIEF_RUST",
        needs_rust_flags: &[],
    },
    // Dashboard
    CommandEntry {
        name: "dashboard",
        app_path: "src/app/dashboard/main.spl",
        rust_handler: Handler::ArgsGc(handle_dashboard),
        env_override: "SIMPLE_DASHBOARD_RUST",
        needs_rust_flags: &["agents"],
    },
    // Doc coverage / stats (pure-Simple only; the Rust seed has no native
    // implementation, so an unroutable failure here is a real error, not a
    // fallback path).
    CommandEntry {
        name: "doc-coverage",
        app_path: "src/app/cli/doc_coverage_command.spl",
        rust_handler: Handler::Custom(|_| {
            eprintln!("error: pure Simple doc-coverage app not found or failed to launch");
            1
        }),
        env_override: "",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "stats",
        app_path: "src/app/cli/stats_entry.spl",
        rust_handler: Handler::Custom(|_| {
            eprintln!("error: pure Simple stats app not found or failed to launch");
            1
        }),
        env_override: "",
        needs_rust_flags: &[],
    },
    // Office suite
    CommandEntry {
        name: "office",
        app_path: "src/app/office/mod.spl",
        rust_handler: Handler::Custom(|_| {
            eprintln!("error: office app not found (install Simple or run from project root)");
            1
        }),
        env_override: "",
        needs_rust_flags: &[],
    },
    // Verification
    CommandEntry {
        name: "verify",
        app_path: "src/app/verify/main.spl",
        rust_handler: Handler::ArgsGc(run_verify),
        env_override: "",
        needs_rust_flags: &[],
    },
    // Qualified ignore
    CommandEntry {
        name: "qualify-ignore",
        app_path: "src/app/qualify_ignore/main.spl",
        rust_handler: Handler::Custom(handle_qualify_ignore_wrapper),
        env_override: "SIMPLE_QUALIFY_IGNORE_RUST",
        needs_rust_flags: &[],
    },
    // Diagram
    CommandEntry {
        name: "diagram",
        app_path: "src/app/diagram/main.spl",
        rust_handler: Handler::Args(handle_diagram),
        env_override: "SIMPLE_DIAGRAM_RUST",
        needs_rust_flags: &[],
    },
    // Package management
    CommandEntry {
        name: "init",
        app_path: "src/app/init/main.spl",
        rust_handler: Handler::Args(handle_init),
        env_override: "SIMPLE_INIT_RUST",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "add",
        app_path: "src/app/add/main.spl",
        rust_handler: Handler::Args(handle_add),
        env_override: "SIMPLE_ADD_RUST",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "remove",
        app_path: "src/app/remove/main.spl",
        rust_handler: Handler::Args(handle_remove),
        env_override: "SIMPLE_REMOVE_RUST",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "install",
        app_path: "src/app/install/main.spl",
        rust_handler: Handler::NoArgs(handle_install_wrapper),
        env_override: "SIMPLE_INSTALL_RUST",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "update",
        app_path: "src/app/update/main.spl",
        rust_handler: Handler::Args(handle_update),
        env_override: "SIMPLE_UPDATE_RUST",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "list",
        app_path: "src/app/list/main.spl",
        rust_handler: Handler::NoArgs(handle_list_wrapper),
        env_override: "SIMPLE_LIST_RUST",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "tree",
        app_path: "src/app/tree/main.spl",
        rust_handler: Handler::NoArgs(handle_tree_wrapper),
        env_override: "SIMPLE_TREE_RUST",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "cache",
        app_path: "src/app/cache/main.spl",
        rust_handler: Handler::Args(handle_cache),
        env_override: "SIMPLE_CACHE_RUST",
        needs_rust_flags: &[],
    },
    // LLM Caret apps. Without these rows a bare `simple caret` fell through to
    // file resolution, which walks the exe's ancestors and parsed the POSIX
    // `bin/caret` shell launcher as Simple source.
    CommandEntry {
        name: "caret",
        app_path: "src/app/llm_caret/main.spl",
        rust_handler: Handler::Custom(|_| {
            eprintln!("error: caret app not found (run from project root)");
            1
        }),
        env_override: "",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "cs",
        app_path: "src/app/llm_caret/cs_main.spl",
        rust_handler: Handler::Custom(|_| {
            eprintln!("error: cs app not found (run from project root)");
            1
        }),
        env_override: "",
        needs_rust_flags: &[],
    },
    // Environment management
    CommandEntry {
        name: "env",
        app_path: "src/app/env/main.spl",
        rust_handler: Handler::Args(handle_env),
        env_override: "SIMPLE_ENV_RUST",
        needs_rust_flags: &[],
    },
    // Lock file
    CommandEntry {
        name: "lock",
        app_path: "src/app/lock/main.spl",
        rust_handler: Handler::Args(handle_lock),
        env_override: "SIMPLE_LOCK_RUST",
        needs_rust_flags: &[],
    },
    // Coverage (app-only)
    CommandEntry {
        name: "coverage",
        app_path: "src/app/coverage/main.spl",
        rust_handler: Handler::Custom(|_| {
            eprintln!("error: coverage app not found (install Simple or run from project root)");
            1
        }),
        env_override: "",
        needs_rust_flags: &[],
    },
    // Simple-source branch/decision coverage CLI (app-only)
    CommandEntry {
        name: "spl-coverage",
        app_path: "src/app/spl_coverage/main.spl",
        rust_handler: Handler::Custom(|_| {
            eprintln!("error: spl-coverage app not found (install Simple or run from project root)");
            1
        }),
        env_override: "",
        needs_rust_flags: &[],
    },
    // Dependency graph (app-only)
    CommandEntry {
        name: "depgraph",
        app_path: "src/app/depgraph/main.spl",
        rust_handler: Handler::Custom(|_| {
            eprintln!("error: depgraph app not found (install Simple or run from project root)");
            1
        }),
        env_override: "",
        needs_rust_flags: &[],
    },
    // LSP (app-only)
    CommandEntry {
        name: "lsp",
        app_path: "src/app/lsp/main.spl",
        rust_handler: Handler::Custom(|_| {
            eprintln!("error: lsp app not found (install Simple or run from project root)");
            1
        }),
        env_override: "",
        needs_rust_flags: &[],
    },
    // DAP (app-only)
    CommandEntry {
        name: "dap",
        app_path: "src/app/dap/main.spl",
        rust_handler: Handler::Custom(|_| {
            eprintln!("error: dap app not found (install Simple or run from project root)");
            1
        }),
        env_override: "",
        needs_rust_flags: &[],
    },
    // Run command
    CommandEntry {
        name: "run",
        app_path: "src/app/run/main.spl",
        rust_handler: Handler::ArgsGc(handle_run_wrapper),
        env_override: "SIMPLE_RUN_RUST",
        needs_rust_flags: &[],
    },
    CommandEntry {
        name: "os",
        app_path: "src/app/os/main.spl",
        rust_handler: Handler::Custom(|_| {
            eprintln!("error: os app not found (install Simple or run from project root)");
            1
        }),
        env_override: "",
        needs_rust_flags: &[],
    },
    // Playwright-compatible UI automation (app-only)
    CommandEntry {
        name: "play",
        app_path: "src/app/play/main.spl",
        rust_handler: Handler::Custom(|_| {
            eprintln!("error: play app not found (install Simple or run from project root)");
            1
        }),
        env_override: "",
        needs_rust_flags: &[],
    },
];

// ---------------------------------------------------------------------------
// Canonical CLI-argument providers for the seed binary
// ---------------------------------------------------------------------------
// The runtime (cli_sffi.rs) declares `spl_arg_count`/`spl_get_arg` as extern
// symbols normally provided by Simple-generated native code (Stage4 runtime
// providers). The pure-Rust seed has no generated code in its link, so provide
// them here from std::env::args. Bin-crate-only: these cannot collide with the
// Simple-side providers linked into user native binaries.

static SEED_PROCESS_ARGS: std::sync::OnceLock<Vec<std::ffi::CString>> = std::sync::OnceLock::new();

fn seed_process_args() -> &'static [std::ffi::CString] {
    SEED_PROCESS_ARGS.get_or_init(|| {
        std::env::args()
            .map(|a| std::ffi::CString::new(a).unwrap_or_default())
            .collect()
    })
}

#[no_mangle]
pub extern "C" fn spl_arg_count() -> i64 {
    seed_process_args().len() as i64
}

#[no_mangle]
pub extern "C" fn spl_get_arg(index: i64) -> *const std::os::raw::c_char {
    if index < 0 {
        return std::ptr::null();
    }
    seed_process_args()
        .get(index as usize)
        .map(|a| a.as_ptr())
        .unwrap_or(std::ptr::null())
}

// ---------------------------------------------------------------------------
// Main entry point
// ---------------------------------------------------------------------------

fn main() {
    // macOS GUI mode: run on main thread (Cocoa requires EventLoop on main thread).
    // Shared-WM browser mode also needs this even when SIMPLE_GUI is not set.
    if std::env::var("SIMPLE_GUI").is_ok() || browser_shared_wm_needs_main_thread() {
        real_main();
        return;
    }

    // Ensure generous stack size for deep recursive module loading chains.
    // Default is 8 MB which can overflow with deeply nested imports.
    const DESIRED_STACK: usize = 64 * 1024 * 1024; // 64 MB
    // Linux: give the MAIN thread the large stack instead of hopping to a
    // helper thread, so the interpreted program runs on the thread-group
    // leader (gettid() == getpid()). Process-origin checks such as
    // linux_machine_process_origin_check_v1 refuse any other thread, and the
    // thread hop made them fail in every seed process (`run` and each
    // `simple test` spec child alike).
    // doc/08_tracking/bug/seed_interpreter_off_main_thread_2026-12-03.md
    #[cfg(target_os = "linux")]
    if linux_main_thread_stack_ready(DESIRED_STACK) {
        real_main();
        return;
    }
    // Other hosts (or a Linux host whose hard RLIMIT_STACK forbids raising
    // it): spawn the real main on a 64 MB stack thread.
    if std::env::var("_SIMPLE_STACK_SET").is_err() {
        std::env::set_var("_SIMPLE_STACK_SET", "1");
        let builder = std::thread::Builder::new()
            .name("simple-main".to_string())
            .stack_size(DESIRED_STACK);
        let handler = builder
            .spawn(|| {
                // Re-enter main with the large stack.
                real_main();
            })
            .expect("failed to spawn main thread with larger stack");
        let result = handler.join();
        match result {
            Ok(()) => {}
            Err(_) => std::process::exit(1),
        }
        return;
    }
    real_main();
}

/// Linux sizes the main thread's stack from the soft RLIMIT_STACK in force at
/// execve. If it is already at least `desired` (or unlimited) the main thread
/// can run `real_main` directly. Otherwise raise the soft limit and re-exec
/// this binary once through /proc/self/exe; execve keeps the pid, argv, env
/// and fds, so a supervisor's MainPID stays this process. Returns false
/// (caller falls back to the helper thread) when the hard limit is too low,
/// setrlimit fails, the exec fails, or a re-exec already happened and the
/// limit still did not take.
#[cfg(target_os = "linux")]
fn linux_main_thread_stack_ready(desired: usize) -> bool {
    const REEXEC_MARKER: &str = "_SIMPLE_STACK_REEXEC";
    let reexeced = std::env::var_os(REEXEC_MARKER).is_some();
    if reexeced {
        // Never leak the marker to children: they must evaluate their own limit.
        std::env::remove_var(REEXEC_MARKER);
    }
    let mut limit = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
    if unsafe { libc::getrlimit(libc::RLIMIT_STACK, &mut limit) } != 0 {
        return false;
    }
    let want = desired as libc::rlim_t;
    if limit.rlim_cur == libc::RLIM_INFINITY || limit.rlim_cur >= want {
        return true;
    }
    if reexeced || (limit.rlim_max != libc::RLIM_INFINITY && limit.rlim_max < want) {
        return false;
    }
    let raised = libc::rlimit { rlim_cur: want, rlim_max: limit.rlim_max };
    if unsafe { libc::setrlimit(libc::RLIMIT_STACK, &raised) } != 0 {
        return false;
    }
    use std::os::unix::ffi::OsStrExt;
    let args: Vec<std::ffi::CString> = match std::env::args_os()
        .map(|arg| std::ffi::CString::new(arg.as_bytes()))
        .collect::<Result<_, _>>()
    {
        Ok(args) => args,
        Err(_) => {
            unsafe { libc::setrlimit(libc::RLIMIT_STACK, &limit) };
            return false;
        }
    };
    let mut argv: Vec<*const libc::c_char> = args.iter().map(|arg| arg.as_ptr()).collect();
    argv.push(std::ptr::null());
    std::env::set_var(REEXEC_MARKER, "1");
    unsafe { libc::execv(c"/proc/self/exe".as_ptr(), argv.as_ptr()) };
    // execv returned: the exec failed. Restore the caller's state.
    std::env::remove_var(REEXEC_MARKER);
    unsafe { libc::setrlimit(libc::RLIMIT_STACK, &limit) };
    false
}

#[cfg(target_os = "macos")]
fn browser_shared_wm_needs_main_thread() -> bool {
    if std::env::var("SIMPLE_UI_BROWSER_SHARED_WM").as_deref() == Ok("1") {
        return true;
    }
    let args: Vec<String> = std::env::args().collect();
    // `browser --open` (src/app/browser) opens a winit window, and Cocoa
    // panics when the EventLoop is built off the main thread. Route it to the
    // main thread exactly like SIMPLE_GUI=1 does, so `--open` works without
    // the env var.
    let browser_open = args.iter().any(|arg| arg == "--open")
        && args
            .iter()
            .any(|arg| arg == "browser" || arg.ends_with("src/app/browser/main.spl"));
    if browser_open {
        return true;
    }
    let shared = args.iter().any(|arg| arg == "--shared-wm");
    if !shared {
        return false;
    }
    args.iter()
        .any(|arg| arg == "browser" || arg == "src/app/ui.browser/main.spl")
}

#[cfg(not(target_os = "macos"))]
fn browser_shared_wm_needs_main_thread() -> bool {
    false
}

/// Write the coverage artifact if coverage collection is enabled.
///
/// Returns 0 when there was nothing to do or the artifact was written, and a
/// non-zero exit code when coverage was requested but could not be produced.
/// Never returns success without having verified the file exists on disk — a
/// coverage run that reports success but wrote nothing is exactly the silent
/// no-op this function exists to prevent.
fn flush_coverage_before_exit() -> i32 {
    if !simple_compiler::is_coverage_enabled() {
        return 0;
    }

    if let Err(e) = simple_compiler::save_global_coverage() {
        eprintln!("error: SIMPLE_COVERAGE was set but the coverage artifact could not be written: {e}");
        return 1;
    }

    // Verify rather than trust: confirm the artifact is actually on disk at the
    // path the caller asked for.
    if let Some(path) = simple_compiler::get_coverage_output_path() {
        if !std::path::Path::new(&path).exists() {
            eprintln!("error: SIMPLE_COVERAGE was set but no coverage artifact exists at {path} after writing");
            return 1;
        }
    }

    0
}

fn real_main() {
    // Emit the allocation census at end of run when SIMPLE_MEM_TRACE=1.
    // Installed here, on the simple-main thread, because the per-module cost
    // tables in mem_trace are thread-local; a no-op when the env var is unset.
    let _mem_report = simple_compiler::mem_trace::ExitReport::install();

    // Initialize metrics and startup tracking
    let (metrics_enabled, mut metrics) = init_metrics();

    // Initialize coverage if SIMPLE_COVERAGE env var is set
    simple_compiler::init_coverage_from_env();

    // PHASE 1: Early startup - parse args and start prefetching
    let early_config = early_startup(&mut metrics);

    // Start prefetching input files in background (if enabled)
    let mut prefetch_handle = start_prefetch(&early_config, &mut metrics);

    // Pre-allocate resources based on app type
    let _resources = allocate_resources(&early_config, &mut metrics);

    // PHASE 2: Normal initialization (happens in parallel with prefetching)
    simple_driver::cli::init::init_runtime(&mut metrics);

    // Reconstruct args from early config for compatibility with existing code
    let args: Vec<String> = early_config
        .remaining_args
        .iter()
        .map(|s| s.to_string_lossy().to_string())
        .collect();
    warn_seed_binary(&args);

    // Parse global flags
    let global_flags = GlobalFlags::parse(&args);
    global_flags.apply();

    // Parse --lang flag for i18n localization
    parse_lang_flag(&args);

    // Parse and apply sandbox configuration before running code (#916-919)
    let sandbox_start = std::time::Instant::now();
    if let Some(sandbox_config) = parse_sandbox_config(&args) {
        if let Err(e) = apply_sandbox(&sandbox_config) {
            eprintln!("warning: {}", e);
            eprintln!("Continuing without full sandboxing...");
        }
        metrics.record(simple_driver::StartupPhase::SandboxSetup, sandbox_start.elapsed());
    }

    // Filter out internal flags
    let args = filter_internal_flags(&args);

    // No arguments -> REPL (TUI by default if feature enabled)
    if args.is_empty() {
        let runner = create_runner(global_flags.gc_log, global_flags.gc_off);

        #[cfg(feature = "tui")]
        if !global_flags.use_notui {
            // TUI is default when feature is enabled
            std::process::exit(run_tui_repl(version(), runner));
        }

        // Use Normal mode if --notui flag is set or TUI feature is disabled
        std::process::exit(run_repl(version(), runner));
    }

    let first = &args[0];

    // Special cases that don't go through the table
    let exit_code = match first.as_str() {
        "-h" | "--help" => {
            print_help();
            0
        }
        "-v" | "--version" => {
            print_version();
            0
        }
        "-c" => {
            if args.len() < 2 {
                eprintln!("error: -c requires a code argument");
                std::process::exit(1);
            }
            reap_prefetch_in_background(&mut prefetch_handle);
            run_code(&args[1], global_flags.gc_log, global_flags.gc_off)
        }

        // Table-driven dispatch for all named commands
        cmd => {
            let ctx = CommandContext {
                args: &args,
                gc_log: global_flags.gc_log,
                gc_off: global_flags.gc_off,
            };

            if let Some(entry) = COMMAND_TABLE.iter().find(|e| e.name == cmd) {
                // Table commands never wait on prefetch; reap the child so it cannot linger as a zombie.
                reap_prefetch_in_background(&mut prefetch_handle);
                dispatch_command(entry, &ctx)
            } else {
                // Default: assume it's a file to run
                handle_file_execution(
                    first,
                    &args,
                    global_flags.gc_log,
                    global_flags.gc_off,
                    prefetch_handle,
                    &mut metrics,
                )
            }
        }
    };

    // Print resolve stats before exit (if SIMPLE_PROFILE is set)
    simple_compiler::interpreter::print_resolve_stats();

    // Flush coverage before exit.
    //
    // `init_coverage_from_env()` above turns COLLECTION on for every command
    // whenever SIMPLE_COVERAGE is set, but until 2026-08-17 the only caller of
    // `save_global_coverage()` was the `test` subcommand. So
    // `SIMPLE_COVERAGE=1 SIMPLE_COVERAGE_OUTPUT=<p> bin/simple run x.spl`
    // collected coverage, wrote NO file to any candidate location, and exited
    // 0 — a silent no-op in a coverage tool, which makes every coverage number
    // it produces unverified. This is the single choke point every command
    // path converges on before exit, so flushing here covers `run` and every
    // other subcommand without duplicating the call per command.
    //
    // Fail-closed per repo convention: if coverage was requested and we cannot
    // produce the artifact, say so on stderr and exit non-zero. Silently
    // exiting 0 with no file is the defect being fixed and must not recur.
    let coverage_exit = flush_coverage_before_exit();
    let exit_code = if coverage_exit != 0 { coverage_exit } else { exit_code };

    // Both arms below call std::process::exit, which does NOT run destructors,
    // so the ExitReport guard installed at the top of real_main would never
    // fire on the dominant CLI path (lint / native-build / run). Emit the
    // census explicitly here; report() is idempotent enough to double-print
    // only on paths that also unwind, and is a no-op unless SIMPLE_MEM_TRACE=1.
    simple_compiler::mem_trace::report("process exit");
    // Same reason for the two profilers: their `atexit` dump never fires on
    // Windows (`process::exit` is `ExitProcess` there). Both are once-guarded
    // and no-ops unless SIMPLE_PERF_COUNTERS=1 / SIMPLE_INTERP_SAMPLE=1.
    simple_compiler::perf_counters::flush_at_process_exit();
    simple_compiler::interpreter::sampler::flush_at_process_exit();

    if metrics_enabled {
        exit_with_metrics(exit_code, &metrics);
    } else {
        std::process::exit(exit_code);
    }
}

/// Resolve the path to a Simple app, checking multiple locations:
/// 1. Relative to CWD (development: running from project root)
/// 2. Relative to the executable's directory (installed/native)
/// 3. SIMPLE_HOME environment variable
pub(crate) fn resolve_app_path(relative_path: &str) -> Option<PathBuf> {
    // 1. Relative to CWD
    let cwd_path = PathBuf::from(relative_path);
    if cwd_path.exists() {
        return Some(cwd_path);
    }

    // 2. Relative to executable directory
    if let Ok(exe) = std::env::current_exe() {
        if let Some(exe_dir) = exe.parent() {
            // Try alongside the binary (installed layout)
            let exe_relative = exe_dir.join(relative_path);
            if exe_relative.exists() {
                return Some(exe_relative);
            }
            // Walk a few ancestors so both `target/debug/simple` and
            // `target/debug/deps/*` test binaries can resolve repo-local apps.
            let mut ancestor = Some(exe_dir);
            let mut depth = 0;
            while let Some(dir) = ancestor {
                let project_relative = dir.join(relative_path);
                if project_relative.exists() {
                    return Some(project_relative);
                }
                ancestor = dir.parent();
                depth += 1;
                if depth >= 6 {
                    break;
                }
            }
        }
    }

    // 3. SIMPLE_HOME env var
    if let Ok(home) = std::env::var("SIMPLE_HOME") {
        let home_path = PathBuf::from(home).join(relative_path);
        if home_path.exists() {
            return Some(home_path);
        }
    }

    None
}

/// Dispatch a command to its Simple app, returning None if app not found
fn dispatch_to_simple_app(app_relative_path: &str, args: &[String], gc_log: bool, gc_off: bool) -> Option<i32> {
    // Keep Simple app dispatch narrow. Most compiler/build commands still rely on
    // Rust handlers, but selected app surfaces need a real Simple entrypoint.
    if app_relative_path != "src/app/ui/cli_entry.spl"
        && app_relative_path != "src/app/cli/theme_sync.spl"
        && app_relative_path != "src/app/cli/lint_entry.spl"
        && app_relative_path != TOOL_HELP_ENTRY
        && app_relative_path != "src/app/ui.tauri/tauri_entry.spl"
        && app_relative_path != "src/app/office/mod.spl"
        && app_relative_path != "src/app/cli/native_build_main.spl"
        && app_relative_path != "src/app/cli/vscode_entry.spl"
        && app_relative_path != "src/app/cli/electron_entry.spl"
        && app_relative_path != "src/app/cli/security_entry.spl"
        && app_relative_path != "src/app/cli/main.spl"
        && app_relative_path != "src/app/os/main.spl"
        && app_relative_path != "src/app/play/main.spl"
        && app_relative_path != "src/app/dashboard/main.spl"
        && app_relative_path != "src/app/lsp/main.spl"
        && app_relative_path != "src/compiler/90.tools/migrate/main.spl"
        && app_relative_path != "src/compiler/90.tools/sffi_gen/main.spl"
        && app_relative_path != "src/app/i18n/main.spl"
        && app_relative_path != "src/app/mcp/main.spl"
        && app_relative_path != "src/app/diff/main.spl"
        && app_relative_path != "src/app/cli/check_entry.spl"
        && app_relative_path != "src/app/cli/examples_check_entry.spl"
        && app_relative_path != "src/app/query/main.spl"
        && app_relative_path != "src/app/info/main.spl"
        && app_relative_path != "src/app/spec_coverage/main.spl"
        && app_relative_path != "src/app/spl_coverage/main.spl"
        && app_relative_path != "src/app/replay/main.spl"
        && app_relative_path != "src/app/gen_lean/main.spl"
        && app_relative_path != "src/app/feature_gen/main.spl"
        && app_relative_path != "src/app/task_gen/main.spl"
        && app_relative_path != "src/app/bug_gen/main.spl"
        && app_relative_path != "src/app/spec_gen/main.spl"
        && app_relative_path != "src/app/todo_scan/main.spl"
        && app_relative_path != "src/app/todo_gen/main.spl"
        && app_relative_path != "src/app/brief/main.spl"
        && app_relative_path != "src/app/plugin/main.spl"
        && app_relative_path != "src/app/wrapper_gen/mod.spl"
        && app_relative_path != "src/app/llm_process_gen/main.spl"
        && app_relative_path != "src/app/context/main.spl"
        && app_relative_path != "src/app/llm_runtime/control_cli.spl"
        && app_relative_path != "src/app/spipe_docgen/main.spl"
        && app_relative_path != "src/app/verify/main.spl"
        && app_relative_path != "src/app/md_diagram_update/main.spl"
        && app_relative_path != "src/app/test_runner_new/main.spl"
        && app_relative_path != "src/app/test_runner_new/test_runner_client.spl"
        && app_relative_path != "src/app/test_runner_new/test_runner_single.spl"
        && app_relative_path != "src/app/test_daemon/main.spl"
        && app_relative_path != "src/app/test_daemon/light_daemon.spl"
        && app_relative_path != "src/app/deps/main.spl"
        // `doc-coverage` had a CommandEntry pointing here but was missing from
        // this allowlist, so dispatch returned None and the driver reported
        // `pure-Simple tool 'doc-coverage' unavailable` even though the app
        // exists. See doc/08_tracking/bug/
        // host_toolchain_seed_pinned_lint_fmt_doccov_unrunnable_2026-07-17.md
        && app_relative_path != "src/app/cli/doc_coverage_command.spl"
        // Same defect, same family: `stats`, `coverage` and `dap` are all
        // `command_is_pure_simple_tool` names whose CommandEntry app_path
        // exists on disk with a top-level `main` but was absent here, so each
        // one failed closed as "unavailable" rather than running.
        && app_relative_path != "src/app/cli/stats_entry.spl"
        && app_relative_path != "src/app/coverage/main.spl"
        && app_relative_path != "src/app/dap/main.spl"
    {
        return None;
    }

    let path = resolve_app_path(app_relative_path)?;
    simple_driver::exec_core::exempt_tool_entry_from_option_eq_precheck(&path);

    // `lint`/`fix`/`fmt`: the loader's advisory diagnostics about the LINTER'S OWN
    // import closure are not about the linted file; keep them off stderr.
    simple_common::tool_closure_quiet::quiet_tool_closure_for_app(app_relative_path);

    if app_relative_path == "src/compiler/90.tools/sffi_gen/main.spl" {
        let previous_force_args = std::env::var("SIMPLE_FORCE_ARGS").ok();
        let forced_args = args.iter().skip(1).cloned().collect::<Vec<_>>().join(" ");
        std::env::set_var("SIMPLE_FORCE_ARGS", forced_args);

        let exit_code = run_file_with_args(&path, gc_log, gc_off, vec![path.to_string_lossy().to_string()]);

        match previous_force_args {
            Some(value) => std::env::set_var("SIMPLE_FORCE_ARGS", value),
            None => std::env::remove_var("SIMPLE_FORCE_ARGS"),
        }

        return Some(exit_code);
    }

    if app_relative_path == "src/app/spipe_docgen/main.spl" {
        let mut full_args = vec![path.to_string_lossy().to_string()];
        full_args.extend(args.iter().skip(1).cloned());
        return Some(run_file_with_args(&path, gc_log, gc_off, full_args));
    }

    if app_relative_path == "src/app/context/main.spl" {
        let mut full_args = vec![path.to_string_lossy().to_string()];
        full_args.extend(args.iter().skip(1).cloned());
        return Some(run_file_with_args(&path, gc_log, gc_off, full_args));
    }

    if test_daemon_app_requires_interpreter(app_relative_path) {
        let mut full_args = vec![path.to_string_lossy().to_string()];
        full_args.extend(args.iter().cloned());
        return Some(run_file_with_interpreter_mode(&path, gc_log, gc_off, full_args));
    }

    if app_receives_user_args_only(app_relative_path) {
        let mut full_args = vec![path.to_string_lossy().to_string()];
        full_args.extend(args.iter().skip(1).cloned());
        return Some(run_file_with_args(&path, gc_log, gc_off, full_args));
    }

    if app_relative_path == "src/app/llm_runtime/control_cli.spl" {
        let mut full_args = vec![path.to_string_lossy().to_string()];
        full_args.extend(args.iter().skip(1).cloned());
        return Some(run_file_with_args(&path, gc_log, gc_off, full_args));
    }

    if app_relative_path == "src/app/play/main.spl" {
        let previous_force_args = std::env::var("SIMPLE_FORCE_ARGS").ok();
        let forced_args = args.iter().skip(1).cloned().collect::<Vec<_>>().join(" ");
        std::env::set_var("SIMPLE_FORCE_ARGS", forced_args);

        let exit_code = run_file_with_args(&path, gc_log, gc_off, vec![path.to_string_lossy().to_string()]);

        match previous_force_args {
            Some(value) => std::env::set_var("SIMPLE_FORCE_ARGS", value),
            None => std::env::remove_var("SIMPLE_FORCE_ARGS"),
        }

        return Some(exit_code);
    }

    // Preserve the original command token in argv so src/app/ui/main.spl can
    // detect `ui` in rt_cli_get_args() and parse the remaining subcommand args.
    let mut full_args = vec![path.to_string_lossy().to_string()];
    full_args.extend(args.iter().cloned());

    Some(run_file_with_args(&path, gc_log, gc_off, full_args))
}

fn test_daemon_app_requires_interpreter(app_relative_path: &str) -> bool {
    matches!(
        app_relative_path,
        "src/app/test_runner_new/test_runner_client.spl"
            | "src/app/test_runner_new/test_runner_single.spl"
            | "src/app/test_daemon/main.spl"
            | "src/app/test_daemon/light_daemon.spl"
    )
}

fn run_file_with_interpreter_mode(path: &Path, gc_log: bool, gc_off: bool, args: Vec<String>) -> i32 {
    let previous = std::env::var("SIMPLE_EXECUTION_MODE").ok();
    std::env::set_var("SIMPLE_EXECUTION_MODE", "interpret");
    let code = run_file_with_args(path, gc_log, gc_off, args);
    match previous {
        Some(value) => std::env::set_var("SIMPLE_EXECUTION_MODE", value),
        None => std::env::remove_var("SIMPLE_EXECUTION_MODE"),
    }
    code
}

fn app_receives_user_args_only(app_relative_path: &str) -> bool {
    matches!(
        app_relative_path,
        "src/compiler/90.tools/migrate/main.spl"
            | "src/app/i18n/main.spl"
            | "src/app/mcp/main.spl"
            | "src/app/diff/main.spl"
            | "src/app/query/main.spl"
            | "src/app/info/main.spl"
            | "src/app/spec_coverage/main.spl"
            | "src/app/spl_coverage/main.spl"
            | "src/app/replay/main.spl"
            | "src/app/gen_lean/main.spl"
            | "src/app/feature_gen/main.spl"
            | "src/app/task_gen/main.spl"
            | "src/app/bug_gen/main.spl"
            | "src/app/spec_gen/main.spl"
            | "src/app/todo_scan/main.spl"
            | "src/app/todo_gen/main.spl"
            | "src/app/brief/main.spl"
            | "src/app/dashboard/main.spl"
            | "src/app/verify/main.spl"
            | "src/app/cli/check_entry.spl"
            | "src/app/cli/examples_check_entry.spl"
            | "src/app/cli/native_build_main.spl"
            | "src/app/cli/vscode_entry.spl"
            | "src/app/cli/electron_entry.spl"
            | "src/app/cli/security_entry.spl"
    )
}

/// Original Rust test runner implementation (fallback)
/// Arm the OOM kill-monitor watchdog (Unix only). Idempotent via its pidfile:
/// no-op when an alive monitor already holds /tmp/kill_simple_monitor.pid. The
/// script is located by walking up from CWD to the repo root and is launched
/// detached (setsid) so a parent hangup doesn't take it down.
#[cfg(unix)]
fn arm_kill_monitor() {
    // The managed process-tree guard owns this session. A detached global
    // monitor would escape its containment and invalidate the test receipt.
    if bootstrap_session::managed_session_active() {
        return;
    }
    use std::path::Path;
    // Already running?
    if let Ok(pid) = std::fs::read_to_string("/tmp/kill_simple_monitor.pid") {
        let pid = pid.trim();
        if !pid.is_empty() && Path::new(&format!("/proc/{}", pid)).exists() {
            return;
        }
    }
    // Locate the script by walking up from CWD (repo-root-relative path).
    let mut dir = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let mut script: Option<PathBuf> = None;
    for _ in 0..8 {
        let cand = dir.join("scripts/resource/kill_simple_monitor.shs");
        if cand.exists() {
            script = Some(cand);
            break;
        }
        if !dir.pop() {
            break;
        }
    }
    let script = match script {
        Some(s) => s,
        None => return,
    };
    // Detach via setsid so the watchdog survives this process exiting; fall back
    // to a plain background sh if setsid is unavailable.
    let spawned = std::process::Command::new("setsid")
        .arg("sh")
        .arg(&script)
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .spawn();
    if spawned.is_err() {
        let _ = std::process::Command::new("sh")
            .arg(&script)
            .stdin(std::process::Stdio::null())
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .spawn();
    }
}

#[cfg(not(unix))]
fn arm_kill_monitor() {}

fn handle_test_rust(args: &[String], gc_log: bool, gc_off: bool) -> i32 {
    // Recursion guard: mark this process as running a test so that any
    // interpreter call to cli_run_tests() / rt_cli_run_tests() sees
    // SIMPLE_TEST_DEPTH >= 1 and refuses to spawn another `simple test`.
    // This prevents runaway process storms (bug: jit_hotspot_verification_process_storm).
    let parent_depth: u32 = std::env::var("SIMPLE_TEST_DEPTH")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(0);
    std::env::set_var("SIMPLE_TEST_DEPTH", (parent_depth + 1).to_string());

    // Parse test options from remaining args
    let test_args: Vec<String> = args[1..].to_vec();
    if test_args.iter().any(|arg| arg == "--help" || arg == "-h") {
        print_test_help();
        return 0;
    }

    let mut options = test_runner::parse_test_args(&test_args);
    options.gc_log = gc_log;
    options.gc_off = gc_off;
    let is_run_management = options.list_runs || options.cleanup_runs || options.prune_runs.is_some();

    // Arm the OOM kill-monitor watchdog before running tests. The seed's native
    // test runner — unlike the pure-Simple runner's ensure_kill_monitor_running()
    // — otherwise never starts it, leaving `simple test` (a known host-OOM
    // trigger) unguarded. Only the top-level test process arms it, and never for
    // run-management subcommands. See scripts/resource/kill_simple_monitor.shs.
    if parent_depth == 0 && !is_run_management {
        arm_kill_monitor();
    }

    // Check if watch mode is enabled
    if options.watch {
        // Watch mode: continuously monitor and re-run tests
        match test_runner::watch_tests(options) {
            Ok(()) => 0,
            Err(code) => code,
        }
    } else {
        // Normal mode: run tests once
        // Only print header for non-JSON output
        if !matches!(options.format, test_runner::OutputFormat::Json) {
            println!("Simple Test Runner v{}", version());
            println!();
        }

        let format = options.format;
        let result = test_runner::run_tests(options);
        if test_runner::generate_spipe_docs_for_results(&result, format, false) != 0 {
            return 3;
        }
        if !is_run_management {
            test_runner::print_summary(&result, format);
        }

        if is_run_management {
            // Run-management subcommands produce no examples by design.
            return if result.total_failed == 0 { 0 } else { 1 };
        }

        // Fail-closed: a run that executed zero examples proves nothing. It
        // exits 2 (ERROR — nothing was checked), never 0. See
        // doc/08_tracking/bug/test_runner_emits_no_result_summary_silent_exit0_2026-08-17.md
        if result.executed_nothing() {
            eprintln!("ERROR — nothing was checked: test run executed 0 examples (exit 2)");
            return 2;
        }

        if result.success() {
            0
        } else {
            1
        }
    }
}

/// Handle check command (impl)
fn handle_check_impl(args: &[String]) -> i32 {
    if args.len() < 2 {
        eprintln!("error: check requires at least one source file");
        eprintln!("Usage: simple check <file.spl> [options]");
        eprintln!();
        eprintln!("Options:");
        eprintln!("  --json     Output JSON format for tooling");
        eprintln!("  --source   Add a source root for module resolution (repeatable)");
        eprintln!("  --target   Target triple/preset; baremetal targets imply --strict-runtime-family");
        eprintln!("  --deny-gc-boundary  Treat runtime-family boundary crossings as errors");
        eprintln!("  --verbose  Show additional details");
        eprintln!("  --quiet    Only show errors, no progress");
        eprintln!();
        eprintln!("Examples:");
        eprintln!("  simple check program.spl");
        eprintln!("  simple check src/*.spl");
        eprintln!("  simple check --json program.spl");
        return 1;
    }

    // Parse options
    let mut json = false;
    let mut verbose = false;
    let mut quiet = false;
    let mut deny_gc_boundary_crossings = false;
    let mut target = None;
    let mut source_roots = Vec::new();
    let mut files = Vec::new();
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--json" => json = true,
            "--verbose" | "-v" => verbose = true,
            "--quiet" | "-q" => quiet = true,
            "--deny-gc-boundary" | "--strict-runtime-family" => deny_gc_boundary_crossings = true,
            "--target" => {
                if i + 1 >= args.len() {
                    eprintln!("error: --target requires a target triple");
                    return 1;
                }
                match Target::parse(&args[i + 1]) {
                    Ok(parsed) => target = Some(parsed),
                    Err(error) => {
                        eprintln!("error: invalid target '{}': {}", args[i + 1], error);
                        return 1;
                    }
                }
                i += 1;
            }
            arg if arg.starts_with("--target=") => {
                let value = arg.strip_prefix("--target=").unwrap_or("");
                match Target::parse(value) {
                    Ok(parsed) => target = Some(parsed),
                    Err(error) => {
                        eprintln!("error: invalid target '{}': {}", value, error);
                        return 1;
                    }
                }
            }
            "--source" => {
                if i + 1 >= args.len() {
                    eprintln!("error: --source requires a directory path");
                    return 1;
                }
                source_roots.push(PathBuf::from(&args[i + 1]));
                i += 1;
            }
            arg if arg.starts_with('-') => {}
            arg => files.push(PathBuf::from(arg)),
        }
        i += 1;
    }

    let options = CheckOptions {
        json,
        verbose,
        quiet,
        source_roots,
        deny_gc_boundary_crossings,
        target,
    };

    if files.is_empty() {
        eprintln!("error: no files specified");
        return 1;
    }

    run_check(&files, options)
}

/// Hand a still-unwaited prefetch child to a reaper thread (no-op if none).
fn reap_prefetch_in_background(handle: &mut Option<simple_driver::PrefetchHandle>) {
    if let Some(h) = handle.take() {
        h.reap_in_background();
    }
}

/// Handle default case: file execution
fn handle_file_execution(
    first: &str,
    args: &[String],
    gc_log: bool,
    gc_off: bool,
    prefetch_handle: Option<simple_driver::PrefetchHandle>,
    metrics: &mut simple_driver::StartupMetrics,
) -> i32 {
    // PHASE 3: Wait for prefetching to complete before using files
    wait_for_prefetch(prefetch_handle, metrics);

    // Assume it's a file to run
    let requested_path = PathBuf::from(first);
    if let Some(path) = resolve_existing_input_path(&requested_path) {
        let (target, program_args, link_libs) = match parse_file_execution_options(args) {
            Ok(parsed) => parsed,
            Err(error) => {
                eprintln!("error: {}", error);
                return 1;
            }
        };
        for lib in &link_libs {
            if let Err(err) = simple_compiler::register_linked_library(lib) {
                eprintln!("error: {}", err);
                return 1;
            }
        }

        // Prepend the file path as argv[0]
        let mut full_args = vec![path.to_string_lossy().to_string()];
        full_args.extend(program_args);

        // Record file execution phase
        let exec_start = std::time::Instant::now();
        let exit_code = with_strict_runtime_family_for_target(target.as_ref(), || {
            run_file_with_args(&path, gc_log, gc_off, full_args)
        });
        metrics.record(simple_driver::StartupPhase::FileExecution, exec_start.elapsed());
        exit_code
    } else {
        eprintln!("error: file not found: {}", requested_path.display());
        eprintln!();
        print_help();
        1
    }
}

fn parse_file_execution_options(args: &[String]) -> Result<(Option<Target>, Vec<String>, Vec<String>), String> {
    let mut target = None;
    let mut program_args = Vec::new();
    let mut link_libs = Vec::new();
    let mut pass_through = false;
    let mut i = 1;

    while i < args.len() {
        let arg = &args[i];
        if !pass_through {
            if arg.starts_with("--gc") {
                i += 1;
                continue;
            }
            if arg == "--" {
                pass_through = true;
                i += 1;
                continue;
            }
            if arg == "--target" {
                if i + 1 >= args.len() {
                    return Err("--target requires a target triple".to_string());
                }
                target = Some(
                    Target::parse(&args[i + 1])
                        .map_err(|error| format!("invalid target '{}': {}", args[i + 1], error))?,
                );
                i += 2;
                continue;
            }
            if let Some(value) = arg.strip_prefix("--target=") {
                target = Some(Target::parse(value).map_err(|error| format!("invalid target '{}': {}", value, error))?);
                i += 1;
                continue;
            }
            if arg == "--link" {
                if i + 1 >= args.len() {
                    return Err("--link requires a shared library path".to_string());
                }
                link_libs.push(args[i + 1].clone());
                i += 2;
                continue;
            }
            if let Some(value) = arg.strip_prefix("--link=") {
                if value.is_empty() {
                    return Err("--link= requires a non-empty shared library path".to_string());
                }
                link_libs.push(value.to_string());
                i += 1;
                continue;
            }
        }

        program_args.push(arg.clone());
        i += 1;
    }

    Ok((target, program_args, link_libs))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cross_target_object_emission_stays_on_simple_path() {
        let executable = ["native-build", "--target=aarch64-unknown-linux-gnu"].map(str::to_string);
        let object = ["native-build", "--target", "riscv64-unknown-linux-gnu", "--emit-object"].map(str::to_string);

        assert!(native_build_wants_cross_target(&executable));
        assert!(!native_build_wants_cross_target(&object));
    }

    #[test]
    fn explicit_native_test_bypasses_interpreter_only_light_client() {
        let native = ["test", "memory_spec.spl", "--mode=native"].map(str::to_string);
        let compile = ["test", "memory_spec.spl", "--compile"].map(str::to_string);
        let interpreter = ["test", "memory_spec.spl", "--mode=interpreter"].map(str::to_string);

        assert!(!test_should_use_light_daemon_client(&native));
        assert!(!test_should_use_light_daemon_client(&compile));
        assert!(test_should_use_light_daemon_client(&interpreter));
    }

    #[test]
    fn native_build_rust_override_requires_exact_one() {
        assert!(native_build_rust_override(Some("1")));
        assert!(!native_build_rust_override(Some("0")));
        assert!(!native_build_rust_override(Some("")));
        assert!(!native_build_rust_override(None));
    }

    #[test]
    fn temporary_rust_test_runner_override_requires_exact_one() {
        assert!(temporary_rust_test_runner_override(Some("1")));
        assert!(!temporary_rust_test_runner_override(Some("0")));
        assert!(!temporary_rust_test_runner_override(Some("true")));
        assert!(!temporary_rust_test_runner_override(Some("")));
        assert!(!temporary_rust_test_runner_override(None));
    }

    #[test]
    fn file_execution_options_extract_target_and_strip_runtime_flags() {
        let args = vec![
            "script.spl".to_string(),
            "--target".to_string(),
            "x86_64-simpleos".to_string(),
            "--gc-log".to_string(),
            "program-arg".to_string(),
        ];

        let (target, program_args, link_libs) = parse_file_execution_options(&args).expect("options");

        assert!(target.as_ref().is_some_and(Target::is_baremetal));
        assert_eq!(program_args, vec!["program-arg"]);
        assert!(link_libs.is_empty());
    }

    #[test]
    fn file_execution_options_leave_target_after_separator_as_program_arg() {
        let args = vec![
            "script.spl".to_string(),
            "--".to_string(),
            "--target".to_string(),
            "x86_64-simpleos".to_string(),
        ];

        let (target, program_args, link_libs) = parse_file_execution_options(&args).expect("options");

        assert!(target.is_none());
        assert_eq!(program_args, vec!["--target", "x86_64-simpleos"]);
        assert!(link_libs.is_empty());
    }

    // -------------------------------------------------------------------
    // Regression tests for 7a4cb1ab3d3: the pure-Rust seed bin has no
    // Simple-generated code in its link, so it must provide its own
    // spl_arg_count/spl_get_arg for the runtime's extern-imported CLI-arg
    // accessors (cli_sffi.rs) -- otherwise every plain
    // `cargo build -p simple-driver --bin simple` fails with undefined
    // symbols. Verify the providers are present, exported, and behave
    // correctly (including the negative/out-of-range null-guard).
    // -------------------------------------------------------------------

    #[test]
    fn spl_arg_count_matches_process_args_len() {
        let expected = std::env::args().count() as i64;
        assert_eq!(spl_arg_count(), expected);
    }

    #[test]
    fn spl_get_arg_returns_first_process_arg() {
        let expected = std::env::args().next().expect("process always has argv[0]");
        let ptr = spl_get_arg(0);
        assert!(!ptr.is_null(), "argv[0] must be provided");
        let got = unsafe { std::ffi::CStr::from_ptr(ptr) }.to_string_lossy().into_owned();
        assert_eq!(got, expected);
    }

    #[test]
    fn spl_get_arg_out_of_range_and_negative_index_returns_null() {
        assert!(
            spl_get_arg(-1).is_null(),
            "negative index must return null, not underflow the `as usize` cast"
        );
        let out_of_range = spl_arg_count() + 1000;
        assert!(
            spl_get_arg(out_of_range).is_null(),
            "out-of-range index must return null, not read OOB"
        );
    }
}
