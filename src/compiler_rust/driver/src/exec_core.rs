//! Common execution core shared between Runner and Interpreter
//!
//! Eliminates duplication of GC setup, compilation, loading, and execution logic.

use std::fs;
use std::path::Path;
use std::sync::Arc;
use tempfile::TempDir;

use simple_common::gc::{GcAllocator, MemoryLimitConfig};
use simple_common::target::Target;
use simple_compiler::{CompilerPipeline, SimdMode as CompilerSimdMode};
use simple_runtime::loader::loader::ModuleLoader as SmfLoader;
use simple_runtime::loader::LoadedModule;
use simple_native_loader::{default_runtime_provider, RuntimeSymbolProvider};
use simple_parser::error_recovery::ErrorHintLevel;
use simple_parser::Parser;
use simple_runtime::gc::GcRuntime;
use simple_runtime::NoGcAllocator;

/// Execution mode for the runtime.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExecutionMode {
    /// JIT compilation with interpreter fallback (default in Stage 2+)
    Jit,
    /// Force interpreter only (--interpret flag)
    Interpret,
    /// Force Cranelift JIT backend
    CraneliftJit,
    /// Force LLVM JIT backend
    LlvmJit,
    /// Compile to `wasm32-wasi` and run under the Wasmer WASI host, enforcing
    /// the module's declared `sandbox` capability policy.
    Wasm,
}

/// What the host is offering a WebAssembly guest for one invocation.
///
/// This exists because WASI capability enforcement can only refuse things it is
/// actually handed. `run_source_wasm` used to build a bare `WasiConfig::new()`
/// -- empty env, empty preopens, empty stdin -- so `validate_capabilities`
/// iterated three empty collections and could not deny anything even when the
/// module carried a correct policy table. The control was wired but starved.
///
/// Grants are *opt-in* rather than "forward the whole host environment".
/// `validate_capabilities` denies by returning an error, it does not silently
/// filter, so forwarding every host variable by default would hard-fail every
/// sandboxed module on the first unlisted variable -- a control that refuses
/// everything is as broken as one that refuses nothing. The operator names what
/// the guest should receive; the module's policy decides whether it may.
#[derive(Debug, Clone, Default)]
pub struct WasmInvocation {
    /// Environment variables offered to the guest, as (key, value).
    pub env: Vec<(String, String)>,
    /// Directories offered to the guest, as (host_path, guest_path).
    pub preopens: Vec<(String, String)>,
    /// Bytes offered to the guest on stdin.
    pub stdin: Vec<u8>,
}

impl WasmInvocation {
    /// Assemble the invocation from the process environment.
    ///
    /// * `SIMPLE_WASM_ENV="A,B"` forwards host variables `A` and `B` (only
    ///   those that are actually set). The single entry `*` forwards the entire
    ///   host environment -- deliberately spellable, deliberately not default.
    /// * `SIMPLE_WASM_PREOPEN="host:guest,host2"` preopens directories. With no
    ///   `:guest` part the guest sees the host path under its own name.
    /// * stdin is forwarded when it is redirected (a pipe or a file). On a
    ///   terminal nothing is read, so an interactive run never blocks.
    pub fn from_process_env() -> Self {
        let mut invocation = Self::default();

        if let Ok(spec) = std::env::var("SIMPLE_WASM_ENV") {
            for name in spec.split(',').map(str::trim).filter(|n| !n.is_empty()) {
                if name == "*" {
                    invocation.env = std::env::vars().collect();
                    break;
                }
                if let Ok(value) = std::env::var(name) {
                    invocation.env.push((name.to_string(), value));
                }
            }
        }

        if let Ok(spec) = std::env::var("SIMPLE_WASM_PREOPEN") {
            for entry in spec.split(',').map(str::trim).filter(|e| !e.is_empty()) {
                let (host, guest) = match entry.split_once(':') {
                    Some((host, guest)) if !guest.is_empty() => (host, guest),
                    _ => (entry, entry),
                };
                invocation.preopens.push((host.to_string(), guest.to_string()));
            }
        }

        {
            use std::io::{IsTerminal, Read};
            if !std::io::stdin().is_terminal() {
                let mut buffer = Vec::new();
                if std::io::stdin().read_to_end(&mut buffer).is_ok() {
                    invocation.stdin = buffer;
                }
            }
        }

        invocation
    }
}

impl ExecutionMode {
    /// Parse from string (CLI flag or env var).
    ///
    /// Note the `_` arm: an unrecognised value is *not* an error, it silently
    /// means JIT. That is why `SIMPLE_EXECUTION_MODE=wasm` used to run the
    /// module through the JIT and exit 0 without touching WebAssembly at all --
    /// the value was accepted and discarded. `wasm` is now a real mode, so the
    /// wasm lane is selectable rather than merely spellable.
    pub fn parse_str(s: &str) -> Self {
        Self::parse_str_checked(s).unwrap_or(ExecutionMode::Jit)
    }

    /// Every accepted spelling of `SIMPLE_EXECUTION_MODE`, in the order shown
    /// to the user when a value is rejected.
    /// Kept deliberately in sync with the pure-Simple CLI's own list in
    /// `src/app/cli/_CliMain/args_and_os_commands.spl` (~:331-345), which
    /// already recognised a LARGER set than this parser did. Rejecting a mode
    /// that the Simple lane accepts and documents would break supported
    /// workflows, so `interpret-optimized` and `vhdl` are accepted here too.
    pub const VALID_MODES: &'static [&'static str] = &[
        "jit",
        "interpret",
        "interpreter",
        "interpret-optimized",
        "cranelift",
        "llvm",
        "vhdl",
        "wasm",
        "wasm32",
        "wasi",
        "wasm32-wasi",
    ];

    /// Parse an execution-mode string, rejecting unknown values.
    ///
    /// Why this is fallible: the old `parse_str` mapped `_ => Jit`, so ANY
    /// unrecognised value silently selected the JIT — the exact opposite of
    /// what someone typing `SIMPLE_EXECUTION_MODE=interp` intends. That defect
    /// produced a measured-and-published "interpreter" number on 2026-08-21
    /// that was really a JIT run (0.86 GB / 15.4s, versus the true interpreter
    /// figure of 0.69 GB / 338s); the only reason it was caught is that the
    /// wall time matched the JIT run too closely to be a coincidence. A silent
    /// fallback on a mode selector cannot be distinguished from a working one
    /// by looking at the output, so it must fail loudly instead.
    ///
    /// Note `"jit"` is now listed explicitly. It previously "worked" only by
    /// falling through the catch-all, so it was indistinguishable from a typo.
    pub fn parse_str_checked(s: &str) -> Result<Self, String> {
        match s {
            "jit" => Ok(ExecutionMode::Jit),
            // `interpret-optimized` is an INTERPRETER mode: the Simple CLI sets
            // force_interpret=true for it and only varies interpreter_mode.
            // This parser used to route it to the JIT via the catch-all, which
            // is the same silent-substitution bug being fixed here, so it is
            // corrected rather than preserved.
            "interpret" | "interpreter" | "interpret-optimized" => Ok(ExecutionMode::Interpret),
            // `vhdl` selects a BACKEND, not an execution lane; the Simple CLI
            // handles it by setting backend="vhdl". There is no Vhdl variant in
            // this enum, so accept the value (rather than hard-failing a
            // supported mode) and keep today's JIT execution lane.
            "vhdl" => Ok(ExecutionMode::Jit),
            "cranelift" => Ok(ExecutionMode::CraneliftJit),
            "llvm" => Ok(ExecutionMode::LlvmJit),
            "wasm" | "wasm32" | "wasi" | "wasm32-wasi" => Ok(ExecutionMode::Wasm),
            other => Err(format!(
                "unknown SIMPLE_EXECUTION_MODE={other:?}; valid values are: {}",
                Self::VALID_MODES.join(", ")
            )),
        }
    }

    /// Check if this mode uses JIT.
    ///
    /// `Wasm` must be excluded explicitly. The old body was
    /// `!matches!(self, Interpret)`, so every new variant defaulted to "is JIT"
    /// and would have been routed straight back into the JIT lane.
    pub fn is_jit(&self) -> bool {
        !matches!(self, ExecutionMode::Interpret | ExecutionMode::Wasm)
    }

    /// Check if this mode compiles to WebAssembly and runs under a WASI host.
    pub fn is_wasm(&self) -> bool {
        matches!(self, ExecutionMode::Wasm)
    }
}

/// Core execution engine for Simple code
/// Handles GC allocation, compilation, loading, and execution
pub struct ExecCore {
    pub loader: SmfLoader,
    pub gc_alloc: Arc<dyn GcAllocator>,
    pub gc_runtime: Option<Arc<GcRuntime>>,
    /// Runtime symbol provider for JIT compilation
    pub symbol_provider: Arc<dyn RuntimeSymbolProvider>,
    /// Execution mode (JIT vs interpreter)
    pub execution_mode: ExecutionMode,
}

impl ExecCore {
    /// Create with a GC runtime and default symbol provider
    pub fn with_gc(gc: GcRuntime) -> Self {
        Self::with_gc_and_provider(gc, default_runtime_provider())
    }

    /// Create with a GC runtime and custom symbol provider
    #[allow(clippy::arc_with_non_send_sync)] // reason: Arc used for single-threaded ref-counting in interpreter context
    pub fn with_gc_and_provider(gc: GcRuntime, provider: Arc<dyn RuntimeSymbolProvider>) -> Self {
        let gc = Arc::new(gc);
        // Check SIMPLE_EXECUTION_MODE env var for default mode
        // Fail closed on a bad mode rather than silently running the JIT: an
        // unrecognised value here is always a typo or a stale script, and
        // silently substituting the default produces results that are labelled
        // as one lane but measured on another. See parse_str_checked.
        let mode = match std::env::var("SIMPLE_EXECUTION_MODE") {
            Ok(s) => match ExecutionMode::parse_str_checked(&s) {
                Ok(m) => m,
                Err(msg) => {
                    eprintln!("error: {msg}");
                    std::process::exit(2);
                }
            },
            Err(_) => ExecutionMode::Jit, // JIT default (Stage 2+)
        };
        Self {
            loader: SmfLoader::new(),
            gc_alloc: gc.clone(),
            gc_runtime: Some(gc),
            symbol_provider: provider,
            execution_mode: mode,
        }
    }

    /// Create with default GC runtime and symbol provider
    pub fn new() -> Self {
        Self::with_gc(GcRuntime::new())
    }

    /// Create with a custom symbol provider (uses default GC runtime)
    pub fn with_provider(provider: Arc<dyn RuntimeSymbolProvider>) -> Self {
        Self::with_gc_and_provider(GcRuntime::new(), provider)
    }

    /// Create without GC (uses NoGcAllocator)
    pub fn new_no_gc() -> Self {
        Self {
            loader: SmfLoader::new(),
            gc_alloc: Arc::new(NoGcAllocator::new()),
            gc_runtime: None,
            symbol_provider: default_runtime_provider(),
            execution_mode: ExecutionMode::Jit,
        }
    }

    /// Set the execution mode.
    pub fn set_execution_mode(&mut self, mode: ExecutionMode) {
        self.execution_mode = mode;
    }

    /// Create with verbose GC logging
    pub fn new_with_gc_logging() -> Self {
        Self::with_gc(GcRuntime::verbose_stdout())
    }

    /// Create with specific memory limit in bytes
    pub fn with_memory_limit(limit_bytes: usize) -> Self {
        Self::with_gc(GcRuntime::with_memory_limit(limit_bytes))
    }

    /// Create with specific memory limit in megabytes
    pub fn with_memory_limit_mb(limit_mb: usize) -> Self {
        Self::with_gc(GcRuntime::with_memory_limit_mb(limit_mb))
    }

    /// Create with specific memory limit in gigabytes
    pub fn with_memory_limit_gb(limit_gb: usize) -> Self {
        Self::with_gc(GcRuntime::with_memory_limit_gb(limit_gb))
    }

    /// Create with custom memory limit configuration
    pub fn with_memory_config(config: MemoryLimitConfig) -> Self {
        Self::with_gc(GcRuntime::with_options(
            simple_runtime::gc::GcOptions::new(),
            None,
            config,
        ))
    }

    /// Create with unlimited memory
    pub fn unlimited_memory() -> Self {
        Self::with_gc(GcRuntime::unlimited())
    }

    /// Create without GC but with memory limit
    pub fn new_no_gc_with_memory_limit(limit_bytes: usize) -> Self {
        Self {
            loader: SmfLoader::new(),
            gc_alloc: Arc::new(NoGcAllocator::with_memory_limit(limit_bytes)),
            gc_runtime: None,
            symbol_provider: default_runtime_provider(),
            execution_mode: ExecutionMode::Jit,
        }
    }

    /// Create without GC and with memory limit configuration
    pub fn new_no_gc_with_memory_config(config: MemoryLimitConfig) -> Self {
        Self {
            loader: SmfLoader::new(),
            gc_alloc: Arc::new(NoGcAllocator::with_memory_config(config)),
            gc_runtime: None,
            symbol_provider: default_runtime_provider(),
            execution_mode: ExecutionMode::Jit,
        }
    }

    /// Get current memory usage in bytes
    pub fn memory_usage(&self) -> usize {
        self.gc_alloc.memory_usage()
    }

    /// Get memory limit in bytes (0 if unlimited)
    pub fn memory_limit(&self) -> usize {
        self.gc_alloc.memory_limit()
    }

    /// Get the runtime symbol provider
    pub fn provider(&self) -> &Arc<dyn RuntimeSymbolProvider> {
        &self.symbol_provider
    }

    /// Trigger post-run GC collection
    pub fn collect_gc(&self) {
        if let Some(gc) = &self.gc_runtime {
            let _ = gc.collect("post-run");
        } else {
            self.gc_alloc.collect();
        }
    }

    /// Display error hints from parser (helpful messages for common mistakes)
    fn display_error_hints(&self, parser: &Parser, source: &str) {
        let hints = parser.error_hints();
        if hints.is_empty() {
            return;
        }
        let suppress_non_errors = std::env::var_os("SIMPLE_NO_DEPRECATED_WARNINGS").is_some();

        // Display hints to stderr
        for hint in hints {
            if suppress_non_errors && !matches!(hint.level, ErrorHintLevel::Error) {
                continue;
            }
            let level_str = match hint.level {
                ErrorHintLevel::Error => "\x1b[31merror\x1b[0m",     // red
                ErrorHintLevel::Warning => "\x1b[33mwarning\x1b[0m", // yellow
                ErrorHintLevel::Info => "\x1b[36minfo\x1b[0m",       // cyan
                ErrorHintLevel::Hint => "\x1b[32mhint\x1b[0m",       // green
            };

            eprintln!("{}: {}", level_str, hint.message);
            eprintln!("  --> line {}:{}", hint.span.line, hint.span.column);

            // Show source line with caret
            if let Some(line) = source.lines().nth(hint.span.line - 1) {
                eprintln!("   |");
                eprintln!("{:3} | {}", hint.span.line, line);
                eprintln!("   | {}^", " ".repeat(hint.span.column - 1));
            }

            if let Some(ref suggestion) = hint.suggestion {
                eprintln!("\nSuggestion: {}", suggestion);
            }

            if let Some(ref help) = hint.help {
                eprintln!("\nHelp:\n{}", help);
            }

            eprintln!(); // blank line between hints
        }
    }

    /// True when a top-level item is a pure DECLARATION — something that
    /// defines a name but executes nothing when the module is run.
    ///
    /// Anything not listed here is treated as executable, so a newly added
    /// `Node` variant can never turn into a spurious "nothing to run" error.
    fn is_pure_declaration(item: &simple_parser::ast::Node) -> bool {
        use simple_parser::ast::Node as N;
        matches!(
            item,
            N::Function(_)
                | N::Struct(_)
                | N::Bitfield(_)
                | N::Class(_)
                | N::Enum(_)
                | N::Trait(_)
                | N::Impl(_)
                | N::InterfaceBinding(_)
                | N::Mixin(_)
                | N::Actor(_)
                | N::TypeAlias(_)
                | N::ClassAlias(_)
                | N::FunctionAlias(_)
                | N::Extern(_)
                | N::ExternClass(_)
                | N::Macro(_)
                | N::Unit(_)
                | N::UnitFamily(_)
                | N::CompoundUnit(_)
                | N::HandlePool(_)
                | N::LiteralFunction(_)
                | N::ModDecl(_)
                | N::UseStmt(_)
                | N::MultiUse(_)
                | N::CommonUseStmt(_)
                | N::ExportUseStmt(_)
                | N::StructuredExportStmt(_)
                | N::AutoImportStmt(_)
                | N::RequiresCapabilities(_)
                | N::FriendDecl(_)
                | N::InternalExportDecl(_)
                | N::LayerDecl(_)
                | N::AopAdvice(_)
                | N::DiBinding(_)
                | N::InjectGraph(_)
                | N::SecurityPolicy(_)
                | N::SecurityGate(_)
                | N::SandboxPolicy(_)
                | N::CapabilityPolicy(_)
                | N::UiPolicy(_)
                | N::ArchitectureRule(_)
                | N::MockDecl(_)
                | N::Newtype(_)
                | N::Extend(_)
                | N::Pass(_)
        )
    }

    /// Count module-level statements the JIT entry path would silently skip.
    ///
    /// The JIT calls `main` and nothing else, while the interpreter (and the
    /// language's module semantics) runs every top-level statement in source
    /// order and then calls `main` once, unless a top-level `main()` call
    /// already did. A file with `print "x"` before or after `main()` therefore
    /// lost those statements under `simple run`. Bindings (`val`/`var`/`const`/
    /// `static`) are module globals the JIT already lowers; a bare top-level
    /// `main()` call is the entry invocation the JIT performs itself.
    /// See doc/08_tracking/bug/seed_interp_module_var_mut_array_param_write_back_lost_2026-11-04.md.
    pub(crate) fn jit_skipped_top_level_statements(items: &[simple_parser::ast::Node]) -> usize {
        use simple_parser::ast::{Expr, Node as N};
        items
            .iter()
            .filter(|item| match item {
                N::Expression(Expr::Call { callee, args, .. }) => {
                    !(args.is_empty() && matches!(callee.as_ref(), Expr::Identifier(name) if name == "main"))
                }
                // A bare string literal is a docstring, not a statement: no side
                // effects, so the JIT skipping it loses nothing.
                N::Expression(Expr::String(_)) => false,
                N::Expression(Expr::FString { parts, .. })
                    if parts.iter().all(|p| matches!(p, simple_parser::ast::FStringPart::Literal(_))) =>
                {
                    false
                }
                N::Expression(_)
                | N::Assignment(_)
                | N::If(_)
                | N::Match(_)
                | N::For(_)
                | N::While(_)
                | N::Loop(_)
                | N::Guard(_)
                | N::Assert(_)
                | N::Defer(_)
                | N::ErrDefer(_)
                | N::Context(_)
                | N::With(_) => true,
                _ => false,
            })
            .count()
    }

    /// Top-level statements of the ENTRY file the JIT entry path would skip.
    ///
    /// `flattened` is the import closure and carries imported modules' own
    /// top-level statements, so the entry file is re-parsed from disk and only
    /// its statements are counted (`flattened` is the fallback when the
    /// re-parse fails).
    ///
    /// The re-parse cannot see spec-entry synthesis: when `spec_entry` is set,
    /// `synthesize_spec_main` has already moved every non-binding,
    /// non-declaration item (a superset of what is counted here) into the
    /// synthesized `main`, so nothing is skipped. Counting the on-disk
    /// `describe` anyway demoted every spec run under SIMPLE_JIT_SPEC_ENTRY=1.
    /// See doc/08_tracking/bug/seed_jit_spec_entry_demoted_by_entry_reparse_2026-11-14.md.
    fn jit_entry_skipped_statements(path: &Path, flattened: &[simple_parser::ast::Node], spec_entry: bool) -> usize {
        if spec_entry {
            return 0;
        }
        match std::fs::read_to_string(path)
            .ok()
            .and_then(|src| simple_parser::Parser::new(&src).parse().ok())
        {
            Some(entry) => Self::jit_skipped_top_level_statements(&entry.items),
            None => Self::jit_skipped_top_level_statements(flattened),
        }
    }

    /// Guard the silent no-op run.
    ///
    /// A module with no `fn main` AND no executable top-level item runs
    /// NOTHING. Historically that path returned `Ok(0)` without printing a
    /// single character, so a mis-parse that re-parented `main` into an
    /// enclosing block was indistinguishable from a successful run — the worst
    /// possible diagnostic shape, and the mechanism behind
    /// doc/08_tracking/bug/
    /// parser_while_continuation_swallows_following_declarations_2026-08-01.md.
    ///
    /// Returns an error describing what the module DID declare so the caller
    /// gets a located, actionable message instead of exit 0.
    fn reject_silent_no_op_module(items: &[simple_parser::ast::Node]) -> Result<(), String> {
        if items.iter().any(|i| !Self::is_pure_declaration(i)) {
            return Ok(());
        }
        if items
            .iter()
            .any(|i| matches!(i, simple_parser::ast::Node::Function(f) if f.name == "main"))
        {
            return Ok(());
        }
        let nested_main = items.iter().any(|i| {
            matches!(i, simple_parser::ast::Node::Function(f) if f.body.statements.iter().any(|s| {
                matches!(s, simple_parser::ast::Node::Function(inner) if inner.name == "main")
            }))
        });
        let mut msg = String::from(
            "no `main` function and no top-level statements: this module declares only \
             names, so running it would execute nothing",
        );
        if nested_main {
            msg.push_str(
                "\n  = note: a `main` was found NESTED inside another function's body. \
                 That is almost always an indentation/line-continuation mis-parse that \
                 re-parented the following declarations — check any multi-line \
                 `while`/`for`/`match` header just above it.",
            );
        }
        msg.push_str("\n  = help: add `fn main():`, or run this file with `simple test` / import it instead of running it directly");
        Err(msg)
    }

    // =========================================================================
    // Compilation methods
    // =========================================================================

    /// Compile source string to SMF file
    pub fn compile_source(&self, source: &str, out: &Path) -> Result<(), String> {
        let smf_bytes = self.compile_to_memory(source)?;
        fs::write(out, smf_bytes).map_err(|e| format!("write smf: {e}"))
    }

    /// Compile source string to SMF file with options (LLM-friendly #885-887)
    pub fn compile_source_with_options(
        &self,
        source: &str,
        out: &Path,
        options: &crate::CompileOptions,
    ) -> Result<(), String> {
        let smf_bytes = self.compile_to_memory_with_options(source, options)?;
        fs::write(out, smf_bytes).map_err(|e| format!("write smf: {e}"))
    }

    /// Compile source string to SMF file for a specific target architecture.
    /// This enables cross-compilation.
    pub fn compile_source_for_target(&self, source: &str, out: &Path, target: Target) -> Result<(), String> {
        let smf_bytes = self.compile_to_memory_for_target(source, target)?;
        fs::write(out, smf_bytes).map_err(|e| format!("write smf: {e}"))
    }

    /// Compile a source file to target-specific bytes with import resolution.
    pub fn compile_file_for_target(&self, source_path: &Path, out: &Path, target: Target) -> Result<(), String> {
        let smf_bytes = self.compile_file_to_memory_for_target(source_path, target)?;
        fs::write(out, smf_bytes).map_err(|e| format!("write smf: {e}"))
    }

    /// Compile source string to SMF bytes in memory (no disk I/O)
    pub fn compile_to_memory(&self, source: &str) -> Result<Vec<u8>, String> {
        let mut compiler = CompilerPipeline::with_gc(self.gc_alloc.clone()).map_err(|e| format!("{e:?}"))?;
        compiler
            .compile_source_to_memory(source)
            .map_err(|e| format!("compile failed: {e}"))
    }

    /// Compile source string to SMF bytes with options (LLM-friendly #885-887)
    pub fn compile_to_memory_with_options(
        &self,
        source: &str,
        options: &crate::CompileOptions,
    ) -> Result<Vec<u8>, String> {
        let mut compiler = CompilerPipeline::with_gc(self.gc_alloc.clone()).map_err(|e| format!("{e:?}"))?;

        // Set emit options
        if let Some(path) = &options.emit_ast {
            compiler.set_emit_ast(path.clone());
        }
        if let Some(path) = &options.emit_hir {
            compiler.set_emit_hir(path.clone());
        }
        if let Some(path) = &options.emit_mir {
            compiler.set_emit_mir(path.clone());
        }

        compiler
            .compile_source_to_memory(source)
            .map_err(|e| format!("compile failed: {e}"))
    }

    /// Compile source string to SMF bytes for a specific target architecture.
    pub fn compile_to_memory_for_target(&self, source: &str, target: Target) -> Result<Vec<u8>, String> {
        let mut compiler = CompilerPipeline::with_gc(self.gc_alloc.clone()).map_err(|e| format!("{e:?}"))?;
        compiler
            .compile_source_to_memory_for_target(source, target)
            .map_err(|e| format!("compile failed: {e}"))
    }

    /// Compile a source file to target-specific bytes with import resolution.
    pub fn compile_file_to_memory_for_target(&self, source_path: &Path, target: Target) -> Result<Vec<u8>, String> {
        let mut compiler = CompilerPipeline::with_gc(self.gc_alloc.clone()).map_err(|e| format!("{e:?}"))?;
        compiler
            .compile_file_to_memory_for_target(source_path, target)
            .map_err(|e| format!("compile failed: {e}"))
    }

    /// Compile source string to SMF bytes using native codegen (HIR → MIR → Cranelift)
    pub fn compile_to_memory_native(&self, source: &str) -> Result<Vec<u8>, String> {
        let mut compiler = CompilerPipeline::with_gc(self.gc_alloc.clone()).map_err(|e| format!("{e:?}"))?;
        compiler
            .compile_source_to_memory_native(source)
            .map_err(|e| format!("compile failed: {e}"))
    }

    /// Compile file to SMF
    pub fn compile_file(&self, path: &Path, out: &Path) -> Result<(), String> {
        // Parse source to collect error hints
        let source = std::fs::read_to_string(path).map_err(|e| format!("failed to read {}: {}", path.display(), e))?;
        // Normalize CRLF → LF
        let source = if source.contains('\r') {
            source.replace('\r', "")
        } else {
            source
        };
        let source = simple_compiler::pipeline::cfg_strip::strip_inactive_cfg_arch_globals(
            &source,
            simple_common::target::TargetArch::host(),
        );
        let mut parser = Parser::new(&source);
        let parse_result = parser.parse();

        // Display error hints (even if parsing failed)
        self.display_error_hints(&parser, &source);

        // Now check if parsing succeeded
        let _ast = parse_result.map_err(|e| format!("parse error: {}", e))?;

        let mut compiler = CompilerPipeline::with_gc(self.gc_alloc.clone()).map_err(|e| format!("{e:?}"))?;
        compiler
            .compile(path, out)
            .map_err(|e| format!("compile failed ({}): {e}", path.display()))
    }

    /// Compile a source file to SMF with compile options (LLM-friendly #885-887)
    pub fn compile_file_with_options(
        &self,
        path: &Path,
        out: &Path,
        options: &crate::CompileOptions,
    ) -> Result<(), String> {
        let mut compiler = CompilerPipeline::with_gc(self.gc_alloc.clone()).map_err(|e| format!("{e:?}"))?;

        // Apply options (flatten nested Option)
        if let Some(emit_ast) = &options.emit_ast {
            compiler.set_emit_ast(emit_ast.clone());
        }
        if let Some(emit_hir) = &options.emit_hir {
            compiler.set_emit_hir(emit_hir.clone());
        }
        if let Some(emit_mir) = &options.emit_mir {
            compiler.set_emit_mir(emit_mir.clone());
        }

        // Enable coverage instrumentation if requested (#674)
        if options.coverage {
            compiler.set_coverage_enabled(true);
        }
        compiler.set_simd_mode(match options.simd_mode {
            crate::compile_options::SimdMode::Off => CompilerSimdMode::Off,
            crate::compile_options::SimdMode::Auto => CompilerSimdMode::Auto,
            crate::compile_options::SimdMode::Report => CompilerSimdMode::Report,
        });

        compiler
            .compile(path, out)
            .map_err(|e| format!("compile failed ({}): {e}", path.display()))
    }

    // =========================================================================
    // Loading methods
    // =========================================================================

    /// Load an SMF module from file
    pub fn load_module(&self, path: &Path) -> Result<LoadedModule, String> {
        self.loader
            .load_with_resolver(path, |name| {
                if std::env::var_os("SIMPLE_RESOLVER_TRACE").is_some() {
                    let _ = std::fs::OpenOptions::new()
                        .create(true)
                        .append(true)
                        .open("/tmp/simple_resolver.log")
                        .and_then(|mut f| {
                            use std::io::Write;
                            writeln!(f, "resolve {}", name)
                        });
                }
                self.symbol_provider.get_symbol(name).map(|ptr| ptr as usize)
            })
            .map_err(|e| format!("load failed: {e}"))
    }

    /// Load an SMF module from memory buffer
    pub fn load_module_from_memory(&self, bytes: &[u8]) -> Result<LoadedModule, String> {
        self.loader
            .load_from_memory_with_resolver(bytes, |name| {
                if std::env::var_os("SIMPLE_RESOLVER_TRACE").is_some() {
                    let _ = std::fs::OpenOptions::new()
                        .create(true)
                        .append(true)
                        .open("/tmp/simple_resolver.log")
                        .and_then(|mut f| {
                            use std::io::Write;
                            writeln!(f, "resolve {}", name)
                        });
                }
                self.symbol_provider.get_symbol(name).map(|ptr| ptr as usize)
            })
            .map_err(|e| format!("load failed: {e}"))
    }

    // =========================================================================
    // Unified execution helper (reduces duplication)
    // =========================================================================

    /// Execute a loaded module and collect GC afterward
    fn execute_and_gc(&self, module: &LoadedModule) -> Result<i32, String> {
        // Engine receipt: the loaded-module lane executes compiled code out of
        // an SMF, so it is neither the tree-walk interpreter nor the JIT and
        // must not be reported as either. Stamped here, immediately before the
        // module's own entry points are called.
        simple_common::engine_receipt::stamp(simple_common::engine_receipt::Engine::Native);
        // An SMF whose hybrid transform routed functions to `rt_interp_call`
        // carries their source in `.interp_snapshot`; seed the interpreter
        // definitions from it BEFORE any compiled code can reach a routed
        // call. Without this the bridge answered `function not found` (NIL).
        // doc/08_tracking/bug/smf_standalone_interp_fallback_functions_unavailable_2026-06-14.md
        let _compiled_struct_guard = simple_compiler::runtime_bridge::CompiledStructLayoutGuard::new();
        if let Some(payload) = module.interp_snapshot.as_deref() {
            simple_compiler::interpreter_sffi::init_interpreter_handlers();
            simple_compiler::pipeline::seed_interpreter_from_smf_snapshot_with_symbols(payload, |sym| {
                module.get_symbol_addr(sym)
            })
                .map_err(|e| format!("cannot run {}: {e}", module.path.display()))?;
        } else {
            simple_compiler::runtime_bridge::clear_compiled_struct_layouts();
        }
        run_module_init(module)?;
        let exit = run_main(module)?;
        self.collect_gc();
        Ok(exit)
    }

    // =========================================================================
    // Run methods (all use execute_and_gc internally)
    // =========================================================================

    /// Compile and run source string, return exit code (uses temp file)
    pub fn run_source(&self, source: &str) -> Result<i32, String> {
        let tmp = TempDir::new().map_err(|e| format!("tempdir: {e}"))?;
        let out = tmp.path().join("module.smf");
        self.compile_source(source, &out)?;
        let module = self.load_module(&out)?;
        self.execute_and_gc(&module)
    }

    /// Compile and run source string in memory (no disk I/O)
    pub fn run_source_in_memory(&self, source: &str) -> Result<i32, String> {
        let smf_bytes = self.compile_to_memory(source)?;
        let module = self.load_module_from_memory(&smf_bytes)?;
        self.execute_and_gc(&module)
    }

    /// Compile using native codegen and run source string (uses temp file)
    ///
    /// Uses JIT compilation for proper symbol resolution of runtime SFFI functions.
    pub fn run_source_native(&self, source: &str) -> Result<i32, String> {
        // Delegate to in-memory version since JIT doesn't need disk I/O
        self.run_source_in_memory_native(source)
    }

    /// Compile using native codegen and run source string in memory (no disk I/O)
    ///
    /// Uses JIT compilation for proper symbol resolution of runtime SFFI functions.
    /// Falls back to interpreter for code without explicit `fn main()`.
    pub fn run_source_in_memory_native(&self, source: &str) -> Result<i32, String> {
        use simple_compiler::codegen::JitCompiler;
        use simple_compiler::hir;
        use simple_compiler::interpreter::evaluate_module;
        use simple_compiler::mir::lower_to_mir_jit_with_coverage as lower_to_mir_jit;
        use simple_parser::Parser;

        // Parse the same cfg-filtered text used for diagnostics and lowering.
        let source = simple_compiler::pipeline::cfg_strip::strip_inactive_cfg_arch_globals(
            source,
            simple_common::target::TargetArch::host(),
        );
        let mut parser = Parser::new(&source);
        let parse_result = parser.parse();

        // Display error hints (even if parsing failed)
        self.display_error_hints(&parser, &source);

        // Now check if parsing succeeded
        let mut ast = parse_result.map_err(|e| format!("parse error: {}", e))?;

        // Drop wrong-arch @cfg(<arch>) fn variants before lowering: JIT/interp
        // execute on the HOST, and without this strip first-wins registration
        // runs whichever variant is declared first (multivariant misdispatch).
        simple_compiler::pipeline::cfg_strip::strip_inactive_cfg_arch_fns_for_host(&mut ast);

        // Auto-import `Set` for in-memory sources that use `s{...}` / `Set` without an explicit import.
        let cwd = std::env::current_dir().unwrap_or_else(|_| std::path::PathBuf::from("."));
        simple_compiler::pipeline::module_loader::flatten_auto_set_import_if_needed(
            &mut ast,
            &cwd,
            simple_common::target::TargetArch::host(),
        )
        .map_err(|e| format!("auto-import error: {}", e))?;

        // Lower to HIR
        let hir_module = hir::lower(&ast).map_err(|e| format!("HIR lowering error: {}", e))?;

        // Lower to MIR
        let coverage_enabled = simple_compiler::is_coverage_enabled();
        let coverage_file = coverage_enabled.then(|| "<memory>".to_string());
        let mut mir_module = lower_to_mir_jit(&hir_module, coverage_enabled, coverage_file)
            .map_err(|e| format!("MIR lowering error: {}", e))?;
        // Body-less `@extern("runtime", "rt_x")` aliases call their target (todo 1138).
        simple_compiler::mir::apply_extern_alias_call_renames(&mut mir_module);

        // Check if we have a proper main function
        let has_main_function = mir_module.functions.iter().any(|f| f.name == "main");

        if !has_main_function {
            // Never exit 0 silently: a module with nothing to run is an error,
            // not a successful no-op run.
            Self::reject_silent_no_op_module(&ast.items)?;
            // Fallback: evaluate via interpreter for module-level `main = ...` syntax
            let exit_code = evaluate_module(&ast.items).map_err(|e| format!("{}", e))?;
            self.collect_gc();
            return Ok(exit_code);
        }

        // JIT compile using the configured symbol provider
        let mut jit =
            JitCompiler::with_provider(self.symbol_provider.clone()).map_err(|e| format!("JIT init error: {}", e))?;

        jit.compile_module(&mir_module)
            .map_err(|e| format!("JIT compile error: {}", e))?;

        // Execute main function
        let exit_code = unsafe {
            jit.call_i64_void("main")
                .map_err(|e| format!("JIT execution error: {}", e))?
        };

        self.collect_gc();
        Ok(exit_code as i32)
    }

    /// Run SMF from memory buffer
    pub fn run_smf_from_memory(&self, bytes: &[u8]) -> Result<i32, String> {
        self.run_smf_from_memory_with_args(bytes, vec![])
    }

    /// Run SMF from memory buffer with arguments
    pub fn run_smf_from_memory_with_args(&self, bytes: &[u8], args: Vec<String>) -> Result<i32, String> {
        // Set arguments in runtime before loading module
        simple_runtime::value::rt_set_args_vec(&args);

        let module = self.load_module_from_memory(bytes)?;
        self.execute_and_gc(&module)
    }

    /// Run a pre-compiled SMF file directly
    pub fn run_smf(&self, path: &Path) -> Result<i32, String> {
        self.run_smf_with_args(path, vec![])
    }

    /// Run a pre-compiled SMF file with arguments
    pub fn run_smf_with_args(&self, path: &Path, args: Vec<String>) -> Result<i32, String> {
        // Set arguments in runtime before loading module
        simple_runtime::value::rt_set_args_vec(&args);

        let module = self.load_module(path)?;
        self.execute_and_gc(&module)
    }

    /// Attach the module's declared sandbox policy to a WASI config.
    ///
    /// The compiler already renders every `sandbox` policy into
    /// `sandbox_manifest.sdn`, and `WasiCapabilityTable` already knows how to
    /// parse it, but nothing connected the two: the runtime's capability table
    /// was only ever populated from tests, so `validate_capabilities` returned
    /// `Ok(())` unconditionally in production. This is that connection.
    ///
    /// A module that declares no sandbox gets no table — there is no policy to
    /// enforce, and inventing an empty (deny-everything) one would reject every
    /// unsandboxed module. A module that declares exactly one sandbox gets that
    /// sandbox's grants. Declaring more than one is rejected rather than guessed
    /// at, because picking arbitrarily would silently enforce the wrong policy.
    #[cfg(feature = "wasm")]
    fn apply_wasm_sandbox_policy(
        &self,
        source: &str,
        config: simple_wasm_runtime::WasiConfig,
    ) -> Result<simple_wasm_runtime::WasiConfig, String> {
        let Some(manifest) = simple_compiler::sandbox_manifest_for_source("<wasm-source>", source) else {
            return Ok(config);
        };
        let names = simple_wasm_runtime::declared_sandbox_names(&manifest);

        match names.as_slice() {
            [] => Ok(config),
            [name] => config
                .with_sandbox_policy(name, &manifest)
                .map_err(|e| format!("wasm sandbox policy: {e}")),
            _ => Err(format!(
                "wasm sandbox policy: module declares {} sandboxes ({}); \
                 WASI enforcement needs exactly one",
                names.len(),
                names.join(", ")
            )),
        }
    }

    /// Compile to WebAssembly and run with Wasmer runtime (WASI environment).
    ///
    /// Offers the guest nothing. Kept for callers that only want to execute a
    /// module; see `run_source_wasm_with` for the lane the CLI uses.
    #[cfg(feature = "wasm")]
    pub fn run_source_wasm(&self, source: &str) -> Result<i32, String> {
        self.run_source_wasm_with(source, &WasmInvocation::default())
    }

    /// Compile to WebAssembly and run it with the capabilities this invocation
    /// offers, subject to the module's declared sandbox policy.
    ///
    /// The `invocation` argument is the point of this function. Enforcement
    /// happens in `validate_capabilities`, which walks the env, stdin and
    /// preopens the host is handing over; with the bare `WasiConfig::new()` this
    /// used to build, all three were empty and no policy could ever deny
    /// anything.
    #[cfg(feature = "wasm")]
    pub fn run_source_wasm_with(&self, source: &str, invocation: &WasmInvocation) -> Result<i32, String> {
        use simple_common::target::{Target, TargetArch, WasmRuntime};
        use simple_wasm_runtime::{WasiConfig, WasmRunner};

        // Compile to wasm32-wasi
        let target = Target::new_wasm(TargetArch::Wasm32, WasmRuntime::Wasi);
        let wasm_bytes = self.compile_to_memory_for_target(source, target)?;

        // Write to temp file (WasmRunner expects a file path)
        let tmp = TempDir::new().map_err(|e| format!("tempdir: {e}"))?;
        let wasm_path = tmp.path().join("module.wasm");
        fs::write(&wasm_path, wasm_bytes).map_err(|e| format!("write wasm: {e}"))?;

        // Offer the guest exactly what this invocation supplies. This has to
        // happen before the policy is attached only in the sense that the
        // config must already carry the capabilities; `validate_capabilities`
        // then compares the two. An empty config here is what made the whole
        // control unobservable.
        let mut config = WasiConfig::new();
        for (key, value) in &invocation.env {
            config = config.with_env(key, value);
        }
        for (host_path, guest_path) in &invocation.preopens {
            config = config.with_preopen_dir(host_path, guest_path);
        }
        if !invocation.stdin.is_empty() {
            config = config.with_stdin(&invocation.stdin);
        }

        // Carry the module's own sandbox policy so `validate_capabilities` has
        // something to enforce. Without this the capability table stays `None`
        // and every grant check short-circuits to "allow".
        let config = self.apply_wasm_sandbox_policy(source, config)?;
        let mut runner = WasmRunner::with_config(config).map_err(|e| format!("create wasm runner: {e}"))?;

        // Run the main function
        let result = runner
            .run_wasm_file(&wasm_path, "main", &[])
            .map_err(|e| format!("wasm execution: {e}"))?;

        // Push WASM captured output to runtime capture buffers
        // This allows rt_capture_stdout_stop() / rt_capture_stderr_stop() to retrieve them
        if let Ok(stdout) = runner.config().get_stdout_string() {
            if !stdout.is_empty() {
                use simple_runtime::value::rt_print_str;
                // Write to capture buffer (rt_print_str checks if capture is active)
                unsafe {
                    rt_print_str(stdout.as_ptr(), stdout.len() as u64);
                }
            }
        }
        if let Ok(stderr) = runner.config().get_stderr_string() {
            if !stderr.is_empty() {
                use simple_runtime::value::rt_eprint_str;
                // Write to capture buffer (rt_eprint_str checks if capture is active)
                unsafe {
                    rt_eprint_str(stderr.as_ptr(), stderr.len() as u64);
                }
            }
        }

        // Convert RuntimeValue to i32 exit code
        let exit_code = if result.is_int() {
            result.as_int() as i32
        } else {
            0 // Default to 0 for non-integer returns
        };

        self.collect_gc();
        Ok(exit_code)
    }

    /// Compile a source file to WebAssembly and run it under the WASI host,
    /// offering the guest whatever this process invocation supplies.
    ///
    /// This is the CLI's entry into the wasm lane. It fails loudly rather than
    /// silently falling back to the JIT: a run that was asked to be sandboxed
    /// must never quietly become an unsandboxed one.
    #[cfg(feature = "wasm")]
    pub fn run_file_wasm(&self, path: &Path) -> Result<i32, String> {
        let source = fs::read_to_string(path).map_err(|e| format!("read {}: {e}", path.display()))?;
        self.run_source_wasm_with(&source, &WasmInvocation::from_process_env())
    }

    /// Without the `wasm` feature the wasm lane cannot run. Refuse explicitly.
    #[cfg(not(feature = "wasm"))]
    pub fn run_file_wasm(&self, _path: &Path) -> Result<i32, String> {
        Err("SIMPLE_EXECUTION_MODE=wasm requires a build with `--features wasm`".to_string())
    }

    /// Run a file, auto-detecting type by extension (.spl or .smf).
    ///
    /// Dispatches to JIT or interpreter based on `execution_mode`.
    /// When in JIT mode, falls back to interpreter on JIT failure.
    pub fn run_file(&self, path: &Path) -> Result<i32, String> {
        self.run_file_with_args(path, vec![])
    }

    /// Run a file with command-line arguments, auto-detecting type by extension.
    ///
    /// Dispatches to JIT or interpreter based on `execution_mode`.
    /// When in JIT mode, falls back to interpreter with args on JIT failure.
    pub fn run_file_with_args(&self, path: &Path, args: Vec<String>) -> Result<i32, String> {
        let _warnings = simple_compiler::pipeline::module_loader::begin_parser_warning_scope(path);
        let extension = path.extension().and_then(|e| e.to_str()).unwrap_or("");

        // JIT and compiled-module execution resolve sys_get_args/rt_get_args
        // through the hosted runtime, rather than the interpreter argument
        // store. Initialize that runtime boundary before choosing a lane so
        // every execution mode observes the same supplied argv.
        // `set_interpreter_args` also fills the interpreter's thread-local
        // store read by `rt_cli_get_args`/`rt_cli_arg_count`/`rt_cli_arg_at`:
        // the JIT lane's no-main arm runs the module on the interpreter, which
        // otherwise saw an empty argv there. See
        // doc/08_tracking/bug/no_main_runtime_error_reruns_on_interpreter_2026-11-13.md.
        simple_compiler::set_interpreter_args(args.clone());

        // The wasm lane is checked before the extension match so that it cannot
        // be reached by only one of the two run entry points. `run_file_with_args`
        // and `run_file_interpreted_with_args` are both public and both are
        // called directly (cli/basic.rs picks between them on `is_jit_mode()`),
        // so a wasm arm added to only one of them would be inert whenever the
        // other is chosen.
        if self.execution_mode.is_wasm() {
            return self.run_file_wasm(path);
        }

        match extension {
            "smf" => self.run_smf_with_args(path, args),
            "spl" | "simple" | "sscript" | "shs" | "" => {
                if self.execution_mode.is_jit()
                    && should_prefer_interpreter_for_source(path, extension, self.jit_runtime_provides_cli_args())
                {
                    return self.run_file_interpreted_with_args(path, args);
                }
                if self.execution_mode.is_jit() {
                    // Try JIT first, fall back to interpreter on failure
                    match guarded_jit_attempt(|| self.run_file_jit_outcome(path)) {
                        Ok(Ok(exit_code)) => Ok(exit_code),
                        // The program already ran (on the interpreter, in the
                        // no-main arm) and failed: that is the program's own
                        // verdict, not a JIT gap. Re-running it would repeat
                        // its output and side effects.
                        // See doc/08_tracking/bug/no_main_runtime_error_reruns_on_interpreter_2026-11-13.md.
                        Ok(Err(JitRunError::AlreadyExecuted(run_err))) => Err(run_err),
                        Ok(Err(JitRunError::Unsupported(jit_err))) => {
                            // SIMPLE_JIT_STRICT fail-open fix: `first_unresolved_import`
                            // in codegen/jit.rs already tags its error message with a
                            // "SIMPLE_JIT_STRICT:" prefix specifically when the strict
                            // env var is set, precisely so an unresolved-symbol NULL-jump
                            // risk becomes a hard failure instead of a silent de-JIT --
                            // but this catch site used to swallow EVERY `jit_err` (strict
                            // or not) into the same unconditional interpreter fallback,
                            // making SIMPLE_JIT_STRICT=1 print a "refusing to fall back"
                            // message and then fall back anyway (exit 0). Honor the tag:
                            // propagate as a real, printed, non-zero-exit error instead of
                            // falling back, for this class of failure only -- every other
                            // JIT failure reason (lambda/closure ABI mismatch, genuine
                            // compiler bugs, etc.) still falls back leniently as before,
                            // unchanged blast radius outside the unresolved-import family.
                            if jit_failure_must_propagate(
                                &jit_err,
                                std::env::var_os("SIMPLE_JIT_STRICT_ALL").is_some_and(|value| value != "0"),
                            ) {
                                return Err(jit_err);
                            }
                            simple_common::engine_receipt::record_demotion("jit-compile-error", &jit_err);
                            jit_coverage_report(path, "jit-compile-error");
                            eprintln!(
                                "[INFO] JIT compilation failed, falling back to interpreter: {}",
                                jit_err
                            );
                            self.run_file_interpreted_with_args(path, args)
                        }
                        // Only a panic raised before the program started gets
                        // here; `guarded_jit_attempt` resumes any later one.
                        Err(payload) => {
                            simple_common::engine_receipt::record_demotion(
                                "jit-panic",
                                &panic_payload_to_string(payload.as_ref()),
                            );
                            jit_coverage_report(path, "jit-panic");
                            eprintln!(
                                "[INFO] JIT panicked, falling back to interpreter: {}",
                                panic_payload_to_string(payload.as_ref())
                            );
                            self.run_file_interpreted_with_args(path, args)
                        }
                    }
                } else {
                    // Interpreter path (current default)
                    let out_path = self.get_build_path_for_source(path)?;
                    self.compile_file(path, &out_path)?;
                    let module = self.load_module(&out_path)?;
                    self.execute_and_gc(&module)
                }
            }
            other => Err(format!(
                "unsupported file extension '.{}': expected '.spl', '.simple', '.sscript', or '.smf'",
                other
            )),
        }
    }

    /// Does THIS build's runtime actually provide the argv accessor the JIT
    /// lane needs?
    ///
    /// A real capability check, not a source-text heuristic: it asks the same
    /// symbol provider `run_file_jit` uses to decide whether an extern can be
    /// linked. If none of the argv entry points resolves, a JIT'd
    /// `get_cli_args()` would link as a null pointer, so such sources still go
    /// to the interpreter -- but on a normal build all of them resolve and the
    /// JIT lane is taken.
    fn jit_runtime_provides_cli_args(&self) -> bool {
        ["rt_get_args", "sys_get_args", "rt_cli_get_args"]
            .iter()
            .any(|name| self.symbol_provider.get_symbol(name).is_some())
    }

    /// Run a .spl file using JIT compilation via ExecutionManager.
    ///
    /// Loads with import resolution → HIR → MIR → JIT compile → execute.
    /// Falls back to interpreter for code without `fn main()`.
    pub fn run_file_jit(&self, path: &Path) -> Result<i32, String> {
        let _warnings = simple_compiler::pipeline::module_loader::begin_parser_warning_scope(path);
        self.run_file_jit_outcome(path).map_err(JitRunError::into_message)
    }

    /// `run_file_jit` with the failure classified: `AlreadyExecuted` when the
    /// program itself ran (no-main interpreter arm) and failed, so the caller
    /// must not run it again; `Unsupported` for every other failure.
    fn run_file_jit_outcome(&self, path: &Path) -> Result<i32, JitRunError> {
        self.run_file_jit_inner(path).map_err(JitRunError::Unsupported)?
    }

    /// Body of `run_file_jit`. The outer `Err(String)` is a JIT-side failure
    /// (nothing of the program ran); the inner result is the outcome of a
    /// program that did run.
    fn run_file_jit_inner(&self, path: &Path) -> Result<Result<i32, JitRunError>, String> {
        use simple_compiler::codegen::{ExecutionManager, LocalExecutionManager, JitBackend};
        use simple_compiler::hir;
        use simple_compiler::interpreter::{evaluate_module, set_current_file};
        use simple_compiler::mir::lower_to_mir_jit_with_coverage as lower_to_mir_jit;
        use simple_compiler::pipeline::module_loader::{
            load_module_with_imports_deferring_unnamed_lazy, load_module_with_imports_reloading_lazy,
            load_module_with_imports_reusing_parses, DeferredLazyKey,
        };
        use std::collections::HashSet;

        let trace = std::env::var("SIMPLE_NATIVE_BUILD_RUST_TRACE").ok().as_deref() == Some("1");
        let mut phase = RunPhaseTrace::from_env();
        if trace {
            eprintln!("[rust-jit] start path={}", path.display());
        }

        // Set current file for module resolution
        set_current_file(Some(path.to_path_buf()));

        // Opt-in until JIT/interpreter spec verdict parity holds (see the
        // spec-entry synthesis below).
        let spec_entry_requested = std::env::var_os("SIMPLE_JIT_SPEC_ENTRY").is_some_and(|v| v != "0");

        // The JIT links only what was flattened, so an unbraced symbol import
        // into a package aggregator (`use std.spec.step`) must flatten like
        // `use std.spec.{step}` or the call is an unresolved external. Scoped
        // to opted-in spec entry only: widening it to every `fn main` program
        // would change the JIT closure of programs that already JIT, with no
        // parity evidence (an ordinary program still de-JITs on such an
        // import, as before). A mainless non-spec module is handed to the
        // interpreter below, which resolves the symbol lazily.
        // See doc/08_tracking/bug/seed_jit_spec_entry_demoted_by_entry_reparse_2026-11-14.md.
        let spec_entry_candidate = spec_entry_requested
            && std::fs::read_to_string(path)
                .ok()
                .and_then(|src| simple_parser::Parser::new(&src).parse().ok())
                .is_some_and(|entry| {
                    !entry
                        .items
                        .iter()
                        .any(|i| matches!(i, simple_parser::ast::Node::Function(f) if f.name == "main"))
                        && simple_parser::test_analyzer::extract_file_test_meta(&entry.items, None).total_tests > 0
                });
        // Load with import resolution (handles `use` statements).
        let package_symbol_scope = || {
            spec_entry_candidate.then(simple_compiler::pipeline::module_loader::FlattenPackageSymbolImportsScope::enter)
        };
        let load_error = |e| format!("module load error: {}", e);
        // A `use lazy` whose importer names a name it brings in (alias or
        // source name) is loaded in place, exactly as the eager load does. One
        // its importer never names is left unloaded. The closure is reloaded
        // eagerly, reusing the first parses, when the unloaded part of its tree
        // holds an item with an effect no name shows (a root function, a
        // foreign `impl` the guard cannot follow, ...), when some other kept
        // item names one of its names after all (checked by the AST prune
        // below), or when nothing is scoped to `main` (no `main`, prune off:
        // then the tree is not even scanned).
        // See doc/08_tracking/bug/seed_use_lazy_loads_eagerly_2026-11-29.md.
        let reload_eagerly = |parsed| {
            let _scope = package_symbol_scope();
            load_module_with_imports_reusing_parses(path, &mut HashSet::new(), parsed).map_err(load_error)
        };
        let reload_selective = |parsed, force_eager: &HashSet<DeferredLazyKey>| {
            let _scope = package_symbol_scope();
            load_module_with_imports_reloading_lazy(path, &mut HashSet::new(), parsed, force_eager).map_err(load_error)
        };
        let prune_enabled = std::env::var("SIMPLE_JIT_AST_PRUNE").map_or(true, |v| v != "0");
        let scope = package_symbol_scope();
        let first = load_module_with_imports_deferring_unnamed_lazy(path, &mut HashSet::new()).map_err(load_error)?;
        drop(scope);
        phase.mark("load_module_with_imports");
        let has_main = first
            .module
            .items
            .iter()
            .any(|i| matches!(i, simple_parser::ast::Node::Function(f) if f.name == "main"));

        let mut forced_eager: HashSet<DeferredLazyKey> = HashSet::new();
        let resolve_scan_eager = |mut load: simple_compiler::pipeline::module_loader::DeferredLazyLoad,
                                  forced: &mut HashSet<DeferredLazyKey>|
         -> (
            simple_parser::ast::Module,
            HashSet<std::path::PathBuf>,
            HashSet<String>,
            Vec<(DeferredLazyKey, HashSet<String>)>,
        ) {
            loop {
                if !load.defers_any() {
                    return (load.module, load.parsed, HashSet::new(), Vec::new());
                }
                let scan = load.scan_deferred_imports();
                if scan.eager_keys.is_empty() {
                    return (load.module, load.parsed, scan.deferred_names, scan.tree_names_by_import);
                }
                let mut next_forced = forced.clone();
                next_forced.extend(scan.eager_keys.iter().cloned());
                match reload_selective(std::mem::take(&mut load.parsed), &next_forced) {
                    Ok(next) => {
                        *forced = next_forced;
                        load = next;
                    }
                    Err(err) => {
                        let lost: Vec<&str> = scan
                            .causes
                            .iter()
                            .filter(|(file, _)| !err.contains(file.as_str()))
                            .map(|(_, at)| at.as_str())
                            .collect();
                        if !lost.is_empty() {
                            eprintln!(
                                "warning: use lazy: {} need(s) a lazy module loaded at startup, but the eager reload \
                                 failed ({err}); every unused `use lazy` stays deferred and those load-time effects do \
                                 not run",
                                lost.join(", ")
                            );
                        } else if trace {
                            eprintln!("[rust-jit] use lazy eager reload failed, deferral kept: {err}");
                        }
                        return (load.module, load.parsed, scan.all_names, scan.tree_names_by_import);
                    }
                }
            }
        };

        let defers = first.defers_any();
        let (mut ast, mut current_parses, mut deferred_lazy_names, mut tree_names_by_import) =
            if defers && prune_enabled && has_main {
                resolve_scan_eager(first, &mut forced_eager)
            } else if defers {
                (reload_eagerly(first.parsed)?, HashSet::new(), HashSet::new(), Vec::new())
            } else {
                (first.module, first.parsed, HashSet::new(), Vec::new())
            };
        phase.mark("use_lazy_tree_scan");

        let comprehension_error = |ast: &simple_parser::ast::Module| {
            simple_compiler::compilability::analyze_module(
                &ast.items,
                simple_compiler::compilability::CompilabilityMode::HybridJit,
            )
            .into_iter()
            .find(|(_, status)| {
                status
                    .reasons()
                    .contains(&simple_compiler::compilability::FallbackReason::Comprehension)
            })
            .map(|(name, _)| {
                jit_strict_fallback_error_for(
                    "list/dict comprehension has no JIT lowering",
                    &format!("function `{name}`"),
                    Some(path),
                )
            })
        };

        let prepare_ast = |ast: &mut simple_parser::ast::Module| -> Result<(bool, bool), String> {
            // Drop wrong-arch @cfg(<arch>) fn variants: the JIT executes on the
            // HOST, and codegen's declare_functions is first-wins by source order,
            // so an unstripped wrong-arch variant declared first would be the one
            // that runs (bug x64_freestanding_cfg_multivariant_misdispatch).
            simple_compiler::pipeline::cfg_strip::strip_inactive_cfg_arch_fns_for_host(ast);

            // Spec files declare their examples at module level and have no `main`.
            // Synthesize the spec entry (module statements in order, then the
            // std.spec exit code) so the JIT executes the spec instead of bailing
            // with `jit-bail:no-main-fn` to the interpreter.
            // See doc/08_tracking/bug/seed_jit_spec_files_never_jit_2026-11-04.md.
            // Opt-in until JIT/interpreter spec verdict parity holds: measured
            // 2026-11-04, 4 of 6 sampled specs that pass on the interpreter fail on
            // the compiled rt_bdd lane (value-encoding mismatches in
            // rt_bdd_expect_eq_rv). Default-on would turn those green runs red
            // for reasons unrelated to the code under test.
            let spec_entry = spec_entry_requested && synthesize_spec_main(&mut ast.items);
            if spec_entry {
                if trace || std::env::var_os("SIMPLE_JIT_TRACE_SPEC_ENTRY").is_some() {
                    eprintln!("[jit-spec-entry] synthesized main for {}", path.display());
                }
            }

            // A mainless SCRIPT (module-level statements, no BDD examples) can get
            // the same treatment: without it every such program runs whole on the
            // tree-walk interpreter (fib(28): 3.07 s there vs 0.19 s here).
            // Default-on (owner decision 2026-12-04): `SIMPLE_JIT_SCRIPT_ENTRY=0`
            // (or `false`/`off`) opts out and runs the script on the interpreter.
            // The JIT error-path divergences that blocked this are fixed; see
            // doc/08_tracking/bug/jit_error_paths_diverge_from_interpreter_2026-12-03.md
            // and doc/03_plan/compiler/jit/script_entry_jit_admission_2026-12-03.md.
            // A JIT compile error below still falls back to the interpreter,
            // which reloads the module from disk.
            let script_entry = !spec_entry
                && script_entry_enabled(std::env::var_os("SIMPLE_JIT_SCRIPT_ENTRY").as_deref())
                && synthesize_script_main(&mut ast.items);
            if script_entry && trace {
                eprintln!("[jit-script-entry] synthesized main for {}", path.display());
            }

            // HIR lowering has no list/dict comprehension form: under the lenient
            // lowering used below it becomes `nil` (`[x*2 for x in xs].len()` prints
            // -1). Only the interpreter evaluates comprehensions, so drop the whole
            // module to it rather than miscompile.
            // See doc/08_tracking/bug/seed_run_comprehension_empty_hybrid_splice_2026-11-04.md.
            if let Some(err) = comprehension_error(ast) {
                return Err(err);
            }
            Ok((spec_entry, script_entry))
        };

        let (mut spec_entry, mut script_entry) = prepare_ast(&mut ast)?;
        phase.mark("compilability");

        // Drop imported functions nothing reachable can name BEFORE HIR/MIR
        // lowering (wrapper: 1,283 lowered vs 174 reachable). Runs after the
        // comprehension check so which modules de-JIT is unchanged. Soundness:
        // mir/ast_reachability.rs. HIR/MIR lowering must never synthesise a
        // by-convention call to an imported FREE function: such a callee has no
        // name in the AST and would be pruned here (`__module_init*`
        // are safe). Methods are pruned by bare name (see mir/ast_reachability.rs). HIR/MIR errors in pruned dead code no longer force the
        // interpreter fallback.
        if prune_enabled {
            loop {
                if deferred_lazy_names.is_empty() {
                    if let (Some((before, after)), true) = (
                        simple_compiler::mir::retain_reachable_ast_functions(&mut ast.items, path),
                        trace,
                    ) {
                        let tag = if forced_eager.is_empty() {
                            ""
                        } else {
                            " (use lazy reloaded)"
                        };
                        eprintln!("[rust-jit] ast-reachability items={before} kept={after}{tag}");
                    }
                    break;
                }
                let Some(((before, after), matched)) = simple_compiler::mir::retain_reachable_ast_functions_matching(
                    &mut ast.items,
                    path,
                    &deferred_lazy_names,
                ) else {
                    break;
                };
                if matched.is_empty() {
                    // No kept item names any remaining deferred `use lazy`: drop
                    // the entry's bare statements so HIR pass 0.5b does not parse
                    // their targets.
                    ast.items
                        .retain(|item| !matches!(item, simple_parser::ast::Node::UseStmt(u) if u.is_lazy));
                    if trace {
                        eprintln!("[rust-jit] ast-reachability items={before} kept={after} (use lazy deferred)");
                    }
                    break;
                }
                let needed_keys: Vec<DeferredLazyKey> = tree_names_by_import
                    .iter()
                    .filter(|(_, names)| matched.iter().any(|name| names.contains(name)))
                    .map(|(key, _)| key.clone())
                    .collect();
                let mut added_any = false;
                for key in needed_keys {
                    if forced_eager.insert(key) {
                        added_any = true;
                    }
                }
                if !added_any {
                    ast = reload_eagerly(std::mem::take(&mut current_parses))?;
                    (spec_entry, script_entry) = prepare_ast(&mut ast)?;
                    deferred_lazy_names.clear();
                    tree_names_by_import.clear();
                    continue;
                }
                let reloaded = reload_selective(std::mem::take(&mut current_parses), &forced_eager)?;
                let (next_ast, next_parses, next_names, next_by_import) =
                    resolve_scan_eager(reloaded, &mut forced_eager);
                ast = next_ast;
                current_parses = next_parses;
                deferred_lazy_names = next_names;
                tree_names_by_import = next_by_import;
                (spec_entry, script_entry) = prepare_ast(&mut ast)?;
            }
        }
        // Block-local enums (with or without static methods) are lexical to
        // their block in the interpreter (`BLOCK_ENUMS`), while HIR hoists at
        // most one flat enum to module scope and drops shadowing ones. Demote
        // to the interpreter so block-local enum statics never hit the module
        // enum silently (`jit_lane_ignores_block_local_enum_statics_2026-12-04`).
        if let Some(fn_name) = simple_compiler::compilability::first_block_local_enum_fn(&ast.items) {
            return Err(jit_strict_fallback_error_for(
                "block-local enum has no JIT block-scoping",
                &format!("function `{fn_name}`"),
                Some(path),
            ));
        }
        phase.mark("ast_prune");

        // Lower to HIR with context so imported types (enums, classes) are resolved.
        // Lenient variant: aligns this lane's `Lowerer::with_module_resolver`
        // memory-safety strictness with the canonical native-build/compile lane
        // (native_project/compiler.rs sets `set_strict_mode(false)` +
        // `set_lenient_types(true)` on the identical constructor immediately
        // after construction). Without this, `run_file_jit` was the only lane
        // that escalated W1006 (mutation without `mut` capability) to a hard
        // abort instead of a warning — every other lane (interpreter,
        // native-build, compile, tests) already tolerates this pattern
        // silently. See
        // doc/08_tracking/bug/jit_drawirrendertarget_moduleresolver_gap_2026-07-30.md.
        let project_hint = simple_compiler::pipeline::native_single_file_project_hint(path);
        // Collect duplicate struct layouts from the flattened AST so the
        // lowerer's duplicate-variant consensus fallback has data on this lane
        // (the run/JIT lane has no native_project import pass; without this,
        // same-named structs from different modules fail field resolution and
        // the whole module silently de-JITs — the GlyphBitmap gbm_width class).
        // GATED behind SIMPLE_JIT_DUP_STRUCT_FEED: feeding the map lets more
        // modules JIT, but on widget-heavy graphs the JIT'd output diverged
        // from the interpreter (2026-08-11: ui_showcase 2D render missing
        // widgets + lost clip groups). Default OFF keeps the safe de-JIT.
        //
        // 2026-08-18 — DO NOT UN-GATE. The 2026-08-11 divergence was not a
        // graphics quirk; it is the general behaviour, reduced to 16 lines of
        // fixture. The consensus fallback guesses a field OFFSET from agreement
        // across layout variants instead of from the receiver's actual type, so
        // it silently reads a wrong slot whenever the receiver is a variant that
        // lacks the field. With the feed forced on, three of five minimal
        // fixtures MISCOMPILE with no diagnostic (interpreter -> jit):
        // `length=5` -> `length=130433` (uninitialised garbage),
        // `b=2 d=5` -> `b=0 d=0`, `g=11` -> `g=10`.
        // The whole-module de-JIT this gate preserves is therefore CORRECT
        // fail-closed behaviour, not a missed optimisation. Fenced by
        // `scripts/check/check-dup-struct-name-jit-soundness.shs` (fixtures in
        // `test/01_unit/compiler/dup_struct_name/`), which is green while the
        // gate is off and red the moment it is defaulted on.
        //
        // 2026-10-19 — the real fix landed: module-qualified struct identity.
        // The flattener tags every struct/class with its owner, and HIR
        // lowering gives each colliding same-named declaration an owner-exact
        // type, resolved per function owner and import binding
        // (`hir/lower/module_lowering/flatten_struct_owner.rs`), so
        // attributable same-named structs no longer need the consensus
        // fallback. The gate stays OFF: the fallback itself is unsound, and
        // glob-imported names still resolve by bare name.
        // See doc/08_tracking/bug/lint_dejits_whole_program_span_struct_collision_2026-08-18.md.
        let duplicate_structs = if std::env::var_os("SIMPLE_JIT_DUP_STRUCT_FEED").is_some() {
            simple_compiler::pipeline::module_loader::collect_duplicate_struct_defs(&ast)
        } else {
            std::collections::HashMap::new()
        };
        let _ = hir::take_dropped_unsupported_exprs();
        // Script mode is the file kind (owner decision 2026-11-27): `.shs` and
        // `.sscript` entries are scripts, `.spl` (specs included) is compiled.
        // A script's own functions keep dynamically typed value joins.
        // A file-header source-mode attribute, `--source-mode` and `simple.sdn [source_mode]` are
        // not read here yet (plan lanes S4-A / S4-B).
        let entry_is_script = matches!(
            path.extension().and_then(|e| e.to_str()),
            Some("shs" | "sscript")
        );
        hir::set_entry_script_mode(entry_is_script);
        let lowered = hir::lower_with_context_lenient_project_hint_and_duplicate_structs(
            &ast,
            path,
            project_hint.as_deref(),
            duplicate_structs,
        );
        hir::set_entry_script_mode(false);
        // References to a private fn of another directory found in the
        // lowered unit; judged below, once it is known the JIT will run it.
        let private_refs = hir::take_private_ref_violations();
        phase.mark("hir_lower");
        let hir_module = match lowered {
            Ok(m) => m,
            Err(e) => return Err(jit_strict_fallback_error_for("HIR lowering error", &e, Some(path))),
        };
        // The lenient lowering turns expressions HIR cannot lower (list/dict
        // comprehensions) into `nil`; running that would silently compute the
        // wrong value (`[for x in xs: x]` -> `[]`). Fall back to the interpreter.
        let dropped = hir::take_dropped_unsupported_exprs();
        if !dropped.is_empty() {
            return Err(format!(
                "HIR has no lowering for {}; falling back to interpreter",
                dropped.join(",")
            ));
        }

        // Extract lightweight AST-derived checks and release the flattened AST
        // plus loader/parser caches before MIR lowering & JIT codegen so large
        // closures (native_build_main / native_build_worker) do not retain
        // ~1.5-2.0 GB of dead AST/source caches across subsequent phases.
        let ast_has_main = ast
            .items
            .iter()
            .any(|i| matches!(i, simple_parser::ast::Node::Function(f) if f.name == "main"));
        let mut ast_opt: Option<simple_parser::ast::Module> = None;
        let precheck_meta = if ast_has_main {
            let boxed_returns = simple_compiler::compilability::boxed_return_functions(&ast.items);
            let module_level_examples =
                simple_parser::test_analyzer::extract_file_test_meta(&ast.items, None).total_tests;
            let skipped_statements =
                Self::jit_entry_skipped_statements(path, &ast.items, spec_entry || script_entry);
            drop(ast);
            drop(current_parses);
            drop(deferred_lazy_names);
            drop(tree_names_by_import);
            simple_compiler::interpreter::clear_parsed_source_cache();
            simple_compiler::pipeline::module_loader::clear_module_source_text_cache();
            simple_compiler::pipeline::module_loader::clear_pipeline_dir_listing_cache();
            simple_compiler::module_resolver::clear_numbered_dir_cache();
            simple_compiler::mem_trace::release_thread_heap();
            phase.mark("drop_ast_and_caches");
            Some((boxed_returns, module_level_examples, skipped_statements))
        } else {
            drop(current_parses);
            drop(deferred_lazy_names);
            drop(tree_names_by_import);
            ast_opt = Some(ast);
            None
        };

        // Lower to MIR
        let coverage_enabled = simple_compiler::is_coverage_enabled();
        let coverage_file = coverage_enabled.then(|| path.display().to_string());
        let mir_lowered = lower_to_mir_jit(&hir_module, coverage_enabled, coverage_file);
        drop(hir_module);
        hir::clear_hir_thread_arena();
        simple_compiler::mem_trace::release_thread_heap();
        let mut mir_module = match mir_lowered {
            Ok(m) => m,
            Err(e) => return Err(jit_strict_fallback_error_for("MIR lowering error", &e, Some(path))),
        };
        // Body-less `@extern("runtime", "rt_x")` aliases call their target, as in
        // native-build (todo 1138). Before reachability and the unresolvable-
        // extern splice below, which must see the target, not the alias.
        simple_compiler::mir::apply_extern_alias_call_renames(&mut mir_module);
        phase.mark("mir_lower");
        if trace {
            eprintln!(
                "[rust-jit] lowered functions={} externs={}",
                mir_module.functions.len(),
                mir_module.extern_fn_names.len()
            );
        }

        // The module holds every imported `src/lib` body, reachable or not
        // (caret `--help`: 9,639 lowered functions). Drop the ones no root
        // reaches before anything below inspects the MIR, so an extern called
        // only from dead code neither forces the interpreter splice nor costs
        // codegen. Reachability is conservative (see mir/reachability.rs): a
        // missed edge would leave a call to a dropped function, so every name
        // spelling codegen can bind is kept. SIMPLE_JIT_NO_REACH_PRUNE=1
        // disables the pruning for A/B comparison.
        // A private-fn reference counts when the JIT can execute it: module
        // level code, or a function `main` reaches. One held by a function
        // the lowering emitted under no known name is kept (fail closed).
        let live_private_refs: Vec<String> = if private_refs.is_empty() {
            Vec::new()
        } else {
            let reachable = simple_compiler::mir::reachable_function_names(&mir_module);
            private_refs
                .into_iter()
                .filter(|found| match &found.function {
                    None => true,
                    Some(name) => reachable.contains(name) || !mir_module.functions.iter().any(|f| &f.name == name),
                })
                .map(|found| found.message)
                .collect()
        };
        if std::env::var_os("SIMPLE_JIT_NO_REACH_PRUNE").map_or(true, |v| v == "0") {
            let (before, after) = simple_compiler::mir::retain_reachable_functions(&mut mir_module);
            if trace {
                eprintln!("[rust-jit] reachability functions={before} reachable={after}");
            }
        }

        // Extern declarations the JIT cannot resolve (e.g. rt_torch_* in a
        // torch-less build) would link as null pointers and SIGSEGV at call
        // time. Route them through the interpreter bridge, whose extern
        // dispatch has graceful unavailable-backend handlers.
        //
        // Only externs the MIR actually references count: src/lib declares
        // platform-foreign externs unconditionally, and a declaration nothing
        // calls or loads never reaches a NULL slot. The hybrid transform only
        // rewrites exact `Call` targets, every one of which is in `referenced`,
        // so filtering here leaves the transformed MIR unchanged; it only stops
        // unused declarations from forcing (and being named in) the splice.
        let referenced = simple_compiler::mir::referenced_function_names(&mir_module);
        // A bodied function of the same name (a local fn shadowing a
        // glob-imported extern) is a definition, not an unresolved import:
        // splicing it sent the call to the interpreter bridge, which found no
        // such function (todo 1138; native-build already lets the body win).
        let bodied: HashSet<&str> = mir_module
            .functions
            .iter()
            .filter(|f| !f.blocks.is_empty())
            .map(|f| f.name.as_str())
            .collect();
        let unresolvable_externs: HashSet<String> = mir_module
            .extern_fn_names
            .iter()
            .filter(|name| referenced.contains(name.as_str()))
            .filter(|name| !bodied.contains(name.as_str()))
            .filter(|name| !simple_compiler::codegen::jit::jit_import_resolves(self.symbol_provider.as_ref(), name.as_str()))
            // Byte/word accessors are lowered inline by codegen; they never
            // need a runtime symbol, so they must not be spliced through the
            // interpreter bridge.
            .filter(|name| !simple_compiler::codegen::instr::calls::is_inline_lowered_byte_accessor(name.as_str()))
            .cloned()
            .collect();
        if std::env::var("SIMPLE_DEBUG_EXTERNS").is_ok() {
            eprintln!(
                "[run_file_jit] extern_fn_names={:?} unresolvable={:?}",
                mir_module.extern_fn_names, unresolvable_externs
            );
        }
        if !unresolvable_externs.is_empty() {
            // Externs whose declared return type is a heap/composite value (tuple,
            // text) must keep their boxed RuntimeValue across the interpreter
            // bridge instead of being unboxed to a raw i64 — see
            // compile_interp_call in codegen/instr/core.rs.
            let owned_boxed_returns;
            let boxed_returns = if let Some((ref precomputed, _, _)) = precheck_meta {
                precomputed
            } else if let Some(ref ast) = ast_opt {
                owned_boxed_returns = simple_compiler::compilability::boxed_return_functions(&ast.items);
                &owned_boxed_returns
            } else {
                unreachable!()
            };
            // A PARTIAL demotion: these calls are spliced back into the
            // interpreter while the rest of the module stays JIT'd. It is not a
            // whole-module drop, so the engine field still reads `cranelift-jit`
            // — but a receipt claiming an unqualified JIT run would overstate
            // what executed, so the splice is named.
            simple_common::engine_receipt::record_demotion(
                "hybrid-interp-splice",
                &unresolvable_externs.iter().cloned().collect::<Vec<_>>().join(","),
            );
            simple_compiler::mir::apply_hybrid_transform(&mut mir_module, &unresolvable_externs, boxed_returns);
        }

        // Check for main function
        let has_main = mir_module.functions.iter().any(|f| f.name == "main");
        phase.mark("reach_and_externs");

        if !has_main {
            // A demotion too: the JIT entry point calls `main`, so with no
            // `main` the entire module is handed to the tree-walk interpreter
            // right here, without ever reaching the caller's fallback arm.
            // Recorded so the receipt cannot report `cranelift-jit` for a run
            // in which no machine code was executed.
            simple_common::engine_receipt::record_demotion("jit-bail:no-main-fn", &path.display().to_string());
            let Some(ast) = ast_opt else {
                return Err(format!(
                    "jit-bail:no-main-fn: {} has no `main` after MIR lowering; falling back to interpreter",
                    path.display()
                ));
            };
            // Never exit 0 silently — see `reject_silent_no_op_module`.
            Self::reject_silent_no_op_module(&ast.items)?;
            // The fallback must be VISIBLE, and fatal under strict mode.
            if std::env::var_os("SIMPLE_JIT_STRICT").is_some_and(|v| v != "0") {
                return Err(format!(
                    "SIMPLE_JIT_STRICT: jit-bail:no-main-fn: {} has no `main` (spec entry synthesis is \
                     opt-in: SIMPLE_JIT_SPEC_ENTRY=1); refusing to fall back to the interpreter",
                    path.display()
                ));
            }
            eprintln!(
                "[jit-fallback] jit-bail:no-main-fn: {} has no `main`; running on the interpreter \
                 (set SIMPLE_JIT_SPEC_ENTRY=1 to run a spec's module-level examples on the JIT, \
                 this script ran here because SIMPLE_JIT_SCRIPT_ENTRY is 0/false/off, or the \
                 JIT refused it)",
                path.display()
            );
            reject_static_type_errors_in_interpreted_code(&ast.items, path)?;
            // From here on the program itself runs: a failure is its verdict,
            // never a reason to fall back and run it again.
            mark_program_started();
            let outcome = evaluate_module(&ast.items).map_err(|e| JitRunError::AlreadyExecuted(format!("{}", e)));
            phase.mark("interpret_no_main");
            set_current_file(None);
            self.collect_gc();
            return Ok(outcome);
        }

        // Module-level BDD example blocks are not reachable from the JIT entry
        // path.  With a `main` present the JIT calls `main` and nothing else, so
        // every module-level `describe`/`it` statement is dropped: the file
        // prints whatever `main` prints, reports ZERO examples, and exits 0 — a
        // deliberately-failing example is invisible.  Measured on
        // test/01_unit/compiler/native/baremetal_syntax_spec.spl (22 blocks, 0
        // executed) and reproduced on a two-example fixture: the same file runs
        // both examples and exits 1 the moment its `fn main` is removed, or
        // under SIMPLE_EXECUTION_MODE=interpreter.  See
        // doc/08_tracking/bug/bare_assert_statement_vacuity_2026-08-02.md OPEN 3.
        //
        // Bail out to the interpreter (which executes module-level statements)
        // exactly like the generator gap below, so such a file genuinely runs
        // instead of silently reporting success for nothing.  A file whose
        // examples live INSIDE `main` is unaffected: extract_file_test_meta does
        // not descend into function bodies, so total_tests counts module-level
        // examples only.
        let (module_level_examples, skipped_statements) = if let Some((_, examples, skipped)) = precheck_meta {
            (examples, skipped)
        } else if let Some(ref ast) = ast_opt {
            (
                simple_parser::test_analyzer::extract_file_test_meta(&ast.items, None).total_tests,
                Self::jit_entry_skipped_statements(path, &ast.items, spec_entry || script_entry),
            )
        } else {
            (0, 0)
        };
        drop(ast_opt);
        if skipped_statements > 0 {
            return Err(format!(
                "module has {skipped_statements} top-level statement(s) that the JIT entry path \
                 would silently skip (it calls `main` only); falling back to interpreter"
            ));
        }
        if module_level_examples > 0 {
            return Err(format!(
                "module declares {module_level_examples} top-level BDD example(s) that the JIT \
                 entry path would silently skip (it calls `main` only); falling back to interpreter"
            ));
        }

        // B3 for-in gap: generator functions (containing Yield instructions) are not
        // supported by the Cranelift JIT state-machine lowering when called as top-level
        // `gen fn` declarations (generator_state_map is None for these).  The JIT would
        // compile them to a safe NIL return, but `for x in gen()` then passes that NIL
        // pointer to rt_for_iterable / rt_array_len and segfaults.
        // Detect any Yield in the MIR and bail out so the caller's fallback to the
        // interpreter (which handles generators correctly) takes over.
        let has_generator = mir_module.functions.iter().any(|f| {
            f.blocks.iter().any(|b| {
                b.instructions
                    .iter()
                    .any(|i| matches!(i, simple_compiler::mir::MirInst::Yield { .. }))
            })
        });
        if has_generator {
            return Err("JIT does not support generator functions (for-in over gen fn); \
                 falling back to interpreter"
                .to_string());
        }

        // Select JIT backend based on execution mode
        let jit_backend = match self.execution_mode {
            ExecutionMode::CraneliftJit => JitBackend::Cranelift,
            ExecutionMode::LlvmJit => JitBackend::Llvm,
            _ => JitBackend::Auto,
        };

        // Create execution manager and compile
        let mut em = LocalExecutionManager::with_provider(jit_backend, self.symbol_provider.clone())?;

        if trace {
            eprintln!("[rust-jit] compile start");
        }
        em.compile_module_consuming(mir_module)?;
        simple_compiler::mir::clear_mir_thread_arena();
        simple_compiler::mem_trace::release_thread_heap();
        phase.mark("jit_compile");
        // The JIT is about to run this program (every demotion to the
        // interpreter, which applies the same rule per call, is behind us).
        // Product code reaching a private fn of another directory is rejected
        // here as there; the error is never demoted (see
        // `is_private_fn_visibility_error`).
        if !live_private_refs.is_empty() {
            let mut distinct = live_private_refs;
            distinct.sort();
            distinct.dedup();
            return Err(distinct.join("\n"));
        }
        if trace {
            eprintln!("[rust-jit] execute main start");
        }

        // Clear both runtime and interpreter BDD counters before executing
        // `main` so a spec with its own `fn main` (as well as a synthesized
        // `spec_entry`) starts from a clean slate and cannot inherit counts
        // from an earlier run in the same process.
        simple_runtime::value::rt_bdd_clear_state();
        simple_compiler::interpreter::clear_bdd_state();

        // Mark the process as running seed-JIT code for the duration of main:
        // JIT'd code binds rt_* symbols in-process, so stdlib gates like
        // simd_kernels' write_span routing can detect this lane via
        // rt_is_jit_runtime(). Cleared afterwards so a later interpreter
        // fallback in the same process does not misreport.
        simple_runtime::rt_set_jit_runtime(true);
        // Module init and `main` run from here: a panic is final (see
        // `guarded_jit_attempt`). An `Err` is still returned only before
        // `main` is entered, so it stays a fallback.
        mark_program_started();
        let exit_code = em.execute("main", &[]);
        simple_runtime::rt_set_jit_runtime(false);
        phase.mark("execute_main");
        let mut exit_code = match exit_code {
            Ok(code) => code,
            Err(err) => {
                let _ = record_jit_bdd_results();
                set_current_file(None);
                self.collect_gc();
                return Err(err);
            }
        };
        if trace {
            eprintln!("[rust-jit] execute main done exit={}", exit_code);
        }
        if spec_entry {
            // Compiled specs report through the rt_bdd_* runtime (HIR lowers
            // describe/it/expect to it), not std.spec's counters: derive the
            // exit code and the harness evidence file from that state.
            exit_code = finish_jit_spec_entry(path) as i64;
        } else {
            // A spec file that defines its own `fn main` (or a script entry
            // that runs BDD examples) also reports through `rt_bdd_*`. Forward
            // any recorded results into the shared BDD table so the CLI verdict
            // and exit code fail closed on failing examples, while leaving
            // ordinary non-BDD programs and explicit non-zero exit codes
            // untouched.
            exit_code = finish_jit_bdd_if_ran(exit_code);
        }
        set_current_file(None);
        self.collect_gc();
        Ok(Ok(exit_code as i32))
    }

    /// Get the build path for a compiled SMF file
    ///
    /// Instead of polluting the source directory with .smf files, this creates
    /// a .simple/build directory next to the source file.
    ///
    /// Example:
    ///   simple/std_lib/test/features/arrays_spec.spl
    ///   -> simple/std_lib/test/features/.simple/build/arrays_spec.smf
    fn get_build_path_for_source(&self, source_path: &Path) -> Result<std::path::PathBuf, String> {
        let parent = source_path
            .parent()
            .ok_or_else(|| format!("source file has no parent directory: {}", source_path.display()))?;

        let file_stem = source_path
            .file_stem()
            .ok_or_else(|| format!("source file has no name: {}", source_path.display()))?;

        // Create .simple/build directory
        let build_dir = parent.join(".simple").join("build");
        fs::create_dir_all(&build_dir)
            .map_err(|e| format!("failed to create build directory {}: {}", build_dir.display(), e))?;

        // Return path: .simple/build/{filename}.smf
        Ok(build_dir.join(file_stem).with_extension("smf"))
    }

    /// Run a .spl file using the interpreter (not native compilation).
    ///
    /// This method loads the file with proper import resolution and runs it
    /// through the interpreter, which supports all language features including
    /// associated function calls like `Type::method()`.
    pub fn run_file_interpreted(&self, path: &Path) -> Result<i32, String> {
        self.run_file_interpreted_with_args(path, vec![])
    }

    /// Run a .spl file using the interpreter with command-line arguments.
    ///
    /// The args are made available to the Simple program via `sys_get_args()`.
    pub fn run_file_interpreted_with_args(&self, path: &Path, args: Vec<String>) -> Result<i32, String> {
        let _warnings = simple_compiler::pipeline::module_loader::begin_parser_warning_scope(path);
        use simple_compiler::interpreter::{evaluate_module_owned, set_current_file};
        use simple_compiler::pipeline::module_loader::load_module_with_imports_deferring_lazy;
        use simple_compiler::set_interpreter_args;
        use std::collections::HashSet;

        // See the matching guard in `run_file_with_args`: both entry points must
        // honour the wasm mode, otherwise which lane enforces the sandbox policy
        // depends on which of the two the caller happened to pick.
        if self.execution_mode.is_wasm() {
            return self.run_file_wasm(path);
        }

        // Set interpreter arguments
        set_interpreter_args(args);

        // Set current file for module resolution
        set_current_file(Some(path.to_path_buf()));

        let mut module =
            load_module_with_imports_deferring_lazy(path, &mut HashSet::new()).map_err(|e| format!("compile failed: {}", e))?;

        // Drop wrong-arch @cfg(<arch>) fn variants before interpretation (the
        // interpreter's registration is also first-wins by source order).
        simple_compiler::pipeline::cfg_strip::strip_inactive_cfg_arch_fns_for_host(&mut module);

        // Never exit 0 silently — see `reject_silent_no_op_module`. This is the
        // LAST fallback in the run chain, so a miss here is what actually
        // reaches the user as "no output, exit 0".
        Self::reject_silent_no_op_module(&module.items)?;
        reject_static_type_errors_in_interpreted_code(&module.items, path)?;

        // Owned: the flattened entry module is freed once registration is
        // done instead of staying alive for the whole of `main`.
        let exit_code = evaluate_module_owned(module.items).map_err(|e| format!("{}", e))?;

        // Clear current file after evaluation
        set_current_file(None);

        self.collect_gc();
        Ok(exit_code)
    }
}

/// Whether a JIT compile error must be returned instead of interpreted.
///
/// `SIMPLE_JIT_STRICT` deliberately stays limited to errors explicitly tagged
/// by the lowering/codegen paths. `SIMPLE_JIT_STRICT_ALL=1` is a separate,
/// opt-in diagnostic switch for callers that need the raw first JIT failure;
/// it never changes the default fallback behavior.
static OPTION_EQ_PRECHECK_EXEMPT_TOOL: std::sync::OnceLock<std::path::PathBuf> = std::sync::OnceLock::new();

/// The compiler's own bundled tool app (`simple test`'s runner, lint, ...) is
/// not user code: lowering its entry again on every invocation cost ~0.1 s
/// per spec file. The src census and the compiled lanes cover it.
pub fn exempt_tool_entry_from_option_eq_precheck(path: &Path) {
    let _ = OPTION_EQ_PRECHECK_EXEMPT_TOOL.set(path.canonicalize().unwrap_or_else(|_| path.to_path_buf()));
}

/// `T? == T` is a compile-time type error (E1003, owner decision 2026-12-09).
/// HIR lowering enforces it, but code that only the interpreter runs is never
/// lowered: a spec's module-level examples, a script's top-level statements,
/// and every module under `SIMPLE_EXECUTION_MODE=interpret`. Type-check that
/// code the way `simple run` would, by lowering a copy with the entry
/// synthesized, so every lane refuses the same comparisons. Literal range errors use
/// the same lowering pass: an interpreter coercion would lose the offending
/// value. Concrete callable result contracts also use the HIR proof here.
/// Only this file's own bodies are lowered; its imports give types through the
/// module resolver, so a violation inside an imported helper file is not seen
/// here (lowering the flattened import closure cost ~+0.1 s per spec).
fn reject_static_type_errors_in_interpreted_code(items: &[simple_parser::ast::Node], path: &Path) -> Result<(), String> {
    if OPTION_EQ_PRECHECK_EXEMPT_TOOL
        .get()
        .is_some_and(|tool| *tool == path.canonicalize().unwrap_or_else(|_| path.to_path_buf()))
    {
        return Ok(());
    }
    let own_items = entry_items_for_precheck(path);
    let mut probe = simple_parser::ast::Module { name: None, items: own_items.unwrap_or_else(|| items.to_vec()) };
    if !synthesize_spec_main(&mut probe.items) {
        synthesize_script_main(&mut probe.items);
    }
    let project_hint = simple_compiler::pipeline::native_single_file_project_hint(path);
    let lowered = simple_compiler::hir::lower_with_context_lenient_project_hint_and_duplicate_structs(
        &probe,
        path,
        project_hint.as_deref(),
        std::collections::HashMap::new(),
    );
    // The probe's side tables must not leak into the real lowering.
    let _ = simple_compiler::hir::take_dropped_unsupported_exprs();
    let _ = simple_compiler::hir::take_private_ref_violations();
    match lowered {
        Err(e) => {
            let message = e.to_string();
            if matches!(e, simple_compiler::hir::LowerError::CallableResultMismatch(_))
                || message.contains(simple_compiler::hir::OPTION_VS_BARE_EQ_MARKER)
                || message.contains(simple_compiler::hir::NAMED_ARG_FUNCTION_VALUE_MARKER)
                || (message.contains(simple_compiler::hir::LOWERING_TYPE_ERROR_TAG)
                    && ((message.contains("literal") && message.contains("out of range for"))
                        || message.contains("E-OPTION-UNGUARDED-ASSIGN")
                        || message.contains(simple_compiler::hir::SCALAR_FOR_STRUCT_SLOT_MARKER)))
            {
                Err(format!("HIR lowering error: {message} [in {}]", path.display()))
            } else {
                Ok(())
            }
        }
        _ => Ok(()),
    }
}

/// Wrap module-level executable statements of a `main`-less spec module into a
/// synthesized `fn main() -> i64`. Only fires when the module declares
/// module-level BDD examples. Global bindings (`val`/`var`/`const`/`static`)
/// stay at module level so functions and closures keep seeing them as
/// globals. The exit code is derived afterwards by [`finish_jit_spec_entry`].
/// Returns true if a `main` was synthesized.
pub(crate) fn synthesize_spec_main(items: &mut Vec<simple_parser::ast::Node>) -> bool {
    use simple_parser::ast::Node as N;
    if items.iter().any(|i| matches!(i, N::Function(f) if f.name == "main")) {
        return false;
    }
    if simple_parser::test_analyzer::extract_file_test_meta(items, None).total_tests == 0 {
        return false;
    }
    wrap_module_statements_into_main(items)
}

/// `SIMPLE_JIT_SCRIPT_ENTRY`: unset or any value but `0`/`false`/`off` is on.
fn script_entry_enabled(v: Option<&std::ffi::OsStr>) -> bool {
    match v.and_then(|v| v.to_str()) {
        Some(v) => !matches!(v.trim().to_ascii_lowercase().as_str(), "0" | "false" | "off"),
        None => true,
    }
}

/// Wrap the module-level executable statements of a `main`-less script into a
/// synthesized `fn main() -> i64`, so `simple run script.spl` executes on the
/// JIT instead of bailing with `jit-bail:no-main-fn` to the tree-walk
/// interpreter (measured 7x-16x slower on loop- and call-heavy scripts).
/// The caller gates this behind `script_entry_enabled` (default on).
///
/// Fires only when all of these hold; otherwise the module keeps the
/// interpreter path unchanged:
/// - no `main`, and no module-level BDD examples (specs stay with
///   [`synthesize_spec_main`] and its opt-in gate);
/// - at least one executable statement;
/// - no global binding after the first executable statement. The JIT runs
///   every global initializer, in source order, before `main`; a statement
///   moved into `main` therefore runs after ALL of them. `var s = 1` /
///   `s = s + 1` / `val t = s * 2` would compute `t` from the un-incremented
///   `s`, so that shape is refused.
///
/// Returns true if a `main` was synthesized.
/// See doc/03_plan/compiler/jit/script_entry_jit_admission_2026-12-03.md.
pub(crate) fn synthesize_script_main(items: &mut Vec<simple_parser::ast::Node>) -> bool {
    use simple_parser::ast::Node as N;
    if items.iter().any(|i| matches!(i, N::Function(f) if f.name == "main")) {
        return false;
    }
    if simple_parser::test_analyzer::extract_file_test_meta(items, None).total_tests != 0 {
        return false;
    }
    let mut seen_statement = false;
    for item in items.iter() {
        // Statement-owner markers are lowering metadata attached directly before
        // an imported top-level statement; they are not runtime global bindings
        // and move into `main` alongside their statement in `wrap_module_statements_into_main`.
        if simple_compiler::interpreter::flatten_statement_owner_marker(item).is_some() {
            continue;
        }
        if matches!(item, N::Let(_) | N::Const(_) | N::Static(_)) {
            if seen_statement {
                return false;
            }
        } else if !ExecCore::is_pure_declaration(item) {
            seen_statement = true;
        }
    }
    seen_statement && wrap_module_statements_into_main(items)
}

/// True if `node` can exit or defer in the enclosing function (`return`, `?`,
/// `or_return:`, `defer`/`errdefer`, `guard`), ignoring nested `fn`/lambda
/// bodies whose control flow belongs to that inner callable.
fn stmt_escapes_enclosing_fn(node: &simple_parser::ast::Node) -> bool {
    use simple_parser::ast::Node as N;
    match node {
        N::Return(_) | N::Defer(_) | N::ErrDefer(_) | N::Guard(_) => true,
        N::Let(s) => s.value.as_ref().is_some_and(expr_escapes_enclosing_fn),
        N::Const(s) => expr_escapes_enclosing_fn(&s.value),
        N::Static(s) => expr_escapes_enclosing_fn(&s.value),
        N::Assignment(s) => expr_escapes_enclosing_fn(&s.target) || expr_escapes_enclosing_fn(&s.value),
        N::If(s) => {
            expr_escapes_enclosing_fn(&s.condition)
                || s.then_block.statements.iter().any(stmt_escapes_enclosing_fn)
                || s.elif_branches.iter().any(|(_, cond, body)| {
                    expr_escapes_enclosing_fn(cond) || body.statements.iter().any(stmt_escapes_enclosing_fn)
                })
                || s.else_block
                    .as_ref()
                    .is_some_and(|b| b.statements.iter().any(stmt_escapes_enclosing_fn))
        }
        N::Match(s) => {
            expr_escapes_enclosing_fn(&s.subject)
                || s.arms.iter().any(|arm| {
                    arm.guard.as_ref().is_some_and(expr_escapes_enclosing_fn)
                        || arm.body.statements.iter().any(stmt_escapes_enclosing_fn)
                })
        }
        N::For(s) => {
            expr_escapes_enclosing_fn(&s.iterable) || s.body.statements.iter().any(stmt_escapes_enclosing_fn)
        }
        N::While(s) => {
            expr_escapes_enclosing_fn(&s.condition) || s.body.statements.iter().any(stmt_escapes_enclosing_fn)
        }
        N::Loop(s) => s.body.statements.iter().any(stmt_escapes_enclosing_fn),
        N::Context(s) => {
            expr_escapes_enclosing_fn(&s.context) || s.body.statements.iter().any(stmt_escapes_enclosing_fn)
        }
        N::With(s) => {
            expr_escapes_enclosing_fn(&s.resource) || s.body.statements.iter().any(stmt_escapes_enclosing_fn)
        }
        N::Assert(s) => expr_escapes_enclosing_fn(&s.condition),
        N::Assume(s) => expr_escapes_enclosing_fn(&s.condition),
        N::Admit(s) => expr_escapes_enclosing_fn(&s.condition),
        N::Calc(s) => s.steps.iter().any(|step| expr_escapes_enclosing_fn(&step.expr)),
        N::Expression(e) => expr_escapes_enclosing_fn(e),
        _ => false,
    }
}

fn expr_escapes_enclosing_fn(expr: &simple_parser::ast::Expr) -> bool {
    use simple_parser::ast::{Expr as E, FStringPart, TensorMode, TensorSliceContent};
    match expr {
        E::Try(_) | E::UnwrapOrReturn { .. } | E::CastOrReturn { .. } => true,
        // Nested callables / thread bodies own their own return/`?` scope.
        E::Lambda { .. } | E::Go { .. } | E::Spawn(_) => false,
        E::GenericInst { expr, .. }
        | E::Unary { operand: expr, .. }
        | E::Await(expr)
        | E::New { expr, .. }
        | E::Cast { expr, .. }
        | E::ForceUnwrap(expr)
        | E::ExistsCheck(expr)
        | E::OptionalChain { expr, .. }
        | E::ContractOld(expr)
        | E::Spread(expr)
        | E::DictSpread(expr)
        | E::StructSpread(expr)
        | E::FieldAccess { receiver: expr, .. }
        | E::TupleIndex { receiver: expr, .. } => expr_escapes_enclosing_fn(expr),
        E::Yield(opt) => opt.as_deref().is_some_and(expr_escapes_enclosing_fn),
        E::Binary { left, right, .. }
        | E::ArrayRepeat { value: left, count: right }
        | E::UnwrapOr { expr: left, default: right }
        | E::UnwrapElse { expr: left, fallback_fn: right }
        | E::CastOr { expr: left, default: right, .. }
        | E::CastElse { expr: left, fallback_fn: right, .. }
        | E::Coalesce { expr: left, default: right } => {
            expr_escapes_enclosing_fn(left) || expr_escapes_enclosing_fn(right)
        }
        E::Call { callee, args } => {
            expr_escapes_enclosing_fn(callee) || args.iter().any(|a| expr_escapes_enclosing_fn(&a.value))
        }
        E::KernelLaunch {
            kernel,
            grid,
            block,
            stream,
            shared,
            args,
        } => {
            expr_escapes_enclosing_fn(kernel)
                || expr_escapes_enclosing_fn(grid)
                || expr_escapes_enclosing_fn(block)
                || stream.as_deref().is_some_and(expr_escapes_enclosing_fn)
                || shared.as_deref().is_some_and(expr_escapes_enclosing_fn)
                || args.iter().any(|a| expr_escapes_enclosing_fn(&a.value))
        }
        E::MethodCall { receiver, args, .. } | E::OptionalMethodCall { receiver, args, .. } => {
            expr_escapes_enclosing_fn(receiver) || args.iter().any(|a| expr_escapes_enclosing_fn(&a.value))
        }
        E::FunctionalUpdate { target, args, .. } => {
            expr_escapes_enclosing_fn(target) || args.iter().any(|a| expr_escapes_enclosing_fn(&a.value))
        }
        E::Index { receiver, index } => expr_escapes_enclosing_fn(receiver) || expr_escapes_enclosing_fn(index),
        E::If { condition, then_branch, else_branch, .. } => {
            expr_escapes_enclosing_fn(condition)
                || expr_escapes_enclosing_fn(then_branch)
                || else_branch.as_deref().is_some_and(expr_escapes_enclosing_fn)
        }
        E::Match { subject, arms } => {
            expr_escapes_enclosing_fn(subject)
                || arms.iter().any(|arm| {
                    arm.guard.as_ref().is_some_and(expr_escapes_enclosing_fn)
                        || arm.body.statements.iter().any(stmt_escapes_enclosing_fn)
                })
        }
        E::Tuple(items) | E::Array(items) | E::VecLiteral(items) => items.iter().any(expr_escapes_enclosing_fn),
        E::LabeledTuple(fields) => fields.iter().any(|f| expr_escapes_enclosing_fn(&f.value)),
        E::Dict(pairs) => pairs
            .iter()
            .any(|(k, v)| expr_escapes_enclosing_fn(k) || expr_escapes_enclosing_fn(v)),
        E::StructInit { fields, spread, .. } => {
            fields.iter().any(|(_, v)| expr_escapes_enclosing_fn(v))
                || spread.as_deref().is_some_and(expr_escapes_enclosing_fn)
        }
        E::Slice { receiver, start, end, step } => {
            expr_escapes_enclosing_fn(receiver)
                || start.as_deref().is_some_and(expr_escapes_enclosing_fn)
                || end.as_deref().is_some_and(expr_escapes_enclosing_fn)
                || step.as_deref().is_some_and(expr_escapes_enclosing_fn)
        }
        E::Range { start, end, .. } => {
            start.as_deref().is_some_and(expr_escapes_enclosing_fn)
                || end.as_deref().is_some_and(expr_escapes_enclosing_fn)
        }
        E::FString { parts, .. } => parts.iter().any(|p| match p {
            FStringPart::Literal(_) => false,
            FStringPart::Expr(e) | FStringPart::DebugExpr(e) => expr_escapes_enclosing_fn(e),
        }),
        E::I18nTemplate { parts, args, .. } => {
            parts.iter().any(|p| match p {
                FStringPart::Literal(_) => false,
                FStringPart::Expr(e) | FStringPart::DebugExpr(e) => expr_escapes_enclosing_fn(e),
            }) || args.iter().any(|(_, e)| expr_escapes_enclosing_fn(e))
        }
        E::DoBlock(stmts) | E::UnsafeBlock(stmts, _) => stmts.iter().any(stmt_escapes_enclosing_fn),
        E::ListComprehension { expr, iterable, condition, .. } => {
            expr_escapes_enclosing_fn(expr)
                || expr_escapes_enclosing_fn(iterable)
                || condition.as_deref().is_some_and(expr_escapes_enclosing_fn)
        }
        E::DictComprehension { key, value, iterable, condition, .. } => {
            expr_escapes_enclosing_fn(key)
                || expr_escapes_enclosing_fn(value)
                || expr_escapes_enclosing_fn(iterable)
                || condition.as_deref().is_some_and(expr_escapes_enclosing_fn)
        }
        E::Forall { range, predicate, .. } | E::Exists { range, predicate, .. } => {
            expr_escapes_enclosing_fn(range) || expr_escapes_enclosing_fn(predicate)
        }
        E::VolatileAccess { address, .. } => expr_escapes_enclosing_fn(address),
        E::GridLiteral { rows, .. } => rows.iter().any(|r| r.iter().any(|e| expr_escapes_enclosing_fn(e))),
        E::TensorLiteral { mode, .. } => match mode.as_ref() {
            TensorMode::Slice(slices) => {
                fn slice_escapes(s: &simple_parser::ast::TensorSlice) -> bool {
                    match &s.content {
                        TensorSliceContent::NestedSlices(ns) => ns.iter().any(slice_escapes),
                        TensorSliceContent::GridRows(rows) => {
                            rows.iter().any(|r| r.iter().any(|e| expr_escapes_enclosing_fn(e)))
                        }
                    }
                }
                slices.iter().any(slice_escapes)
            }
            TensorMode::Flat { default, values } => {
                default.as_deref().is_some_and(expr_escapes_enclosing_fn)
                    || values.iter().any(|r| r.iter().any(|e| expr_escapes_enclosing_fn(e)))
            }
        },
        _ => false,
    }
}

/// Move every module-level item that is neither a global binding
/// (`val`/`var`/`const`/`static`) nor a pure declaration into a new
/// `fn main() -> i64` (source order kept, `0` tail), appended to `items`.
///
/// `items` is the flattened import closure, so it also carries IMPORTED
/// modules' top-level statements, each preceded by a statement-owner marker
/// const. Packing every module's statements into one giant `main` makes
/// lowering/JIT compilation superlinear in the number of imported statements
/// (`jit_synthesized_main_superlinear_in_imported_toplevel_statements_2026-12-17`).
/// Each contiguous run of one imported owner's statements is therefore moved into
/// an owner-tagged, collision-free helper function (`tag_flattened_statement_carrier`)
/// that `main` calls in place, so HIR lowers it with `current_function_owner`
/// set to that owner (while keeping `main` linear in the number of runs).
/// Statements that can exit or defer in the enclosing function (`return`, `?`,
/// `or_return:`, `defer`/`errdefer`, `guard`, at any depth outside nested
/// `fn`/lambda bodies) stay in `main` directly behind their owner marker so
/// early exits and error propagation still terminate the program.
/// jit_imported_toplevel_statement_reads_entry_import_binding_2026-12-16.
fn wrap_module_statements_into_main(items: &mut Vec<simple_parser::ast::Node>) -> bool {
    use simple_compiler::interpreter::{flatten_statement_owner_marker, tag_flattened_statement_carrier};
    use simple_parser::ast::{Expr, Node as N};
    let mut parser = simple_parser::Parser::new("fn main() -> i64:\n    0\n");
    let Ok(stub) = parser.parse() else { return false };
    let Some(N::Function(mut main_fn)) = stub.items.into_iter().next() else {
        return false;
    };
    let stub_fn = main_fn.clone();
    let mut kept = Vec::with_capacity(items.len());
    let mut body = Vec::new();
    let mut carriers: Vec<simple_parser::ast::FunctionDef> = Vec::new();
    // Marker directly before the current item, if any.
    let mut pending_marker: Option<N> = None;
    // Owner whose carrier is the last statement of `body`.
    let mut open_carrier: Option<String> = None;
    for item in std::mem::take(items) {
        let marker = pending_marker.take();
        if flatten_statement_owner_marker(&item).is_some() {
            pending_marker = Some(item.clone());
            kept.push(item);
            continue;
        }
        let is_global_binding = matches!(item, N::Let(_) | N::Const(_) | N::Static(_));
        if is_global_binding || ExecCore::is_pure_declaration(&item) {
            kept.push(item);
            continue;
        }
        let owner = marker
            .as_ref()
            .and_then(flatten_statement_owner_marker)
            .map(str::to_string);
        let Some(owner) = owner.filter(|_| !stmt_escapes_enclosing_fn(&item)) else {
            open_carrier = None;
            body.extend(marker);
            body.push(item);
            continue;
        };
        if open_carrier.as_deref() != Some(owner.as_str()) {
            let mut carrier = stub_fn.clone();
            tag_flattened_statement_carrier(&mut carrier, &owner, carriers.len());
            body.push(N::Expression(Expr::Call {
                callee: Box::new(Expr::Identifier(carrier.name.clone())),
                args: Vec::new(),
            }));
            carriers.push(carrier);
            open_carrier = Some(owner);
        }
        let statements = &mut carriers.last_mut().expect("open carrier").body.statements;
        statements.insert(statements.len() - 1, item);
    }
    body.append(&mut main_fn.body.statements);
    main_fn.body.statements = body;
    kept.extend(carriers.into_iter().map(N::Function));
    kept.push(N::Function(main_fn));
    *items = kept;
    true
}

/// Drain `rt_bdd_*` counts produced by a JIT execution into the shared
/// interpreter BDD result table (`get_test_results`), returning
/// `(passed, failed, skipped)`.
///
/// Ordinary non-BDD programs leave all three counts at zero and record nothing.
fn record_jit_bdd_results() -> (usize, usize, usize) {
    // The process totals, which no describe block resets (as the C runtime
    // counts): they also hold an example outside every describe block.
    let total = simple_runtime::value::rt_bdd_executed_total().max(0) as usize;
    let failed = simple_runtime::value::rt_bdd_failed_total().max(0) as usize;
    let passed = total.saturating_sub(failed);
    // Feed the shared result table: it drives the `SPEC FILE VERDICT` drop
    // check and writes the `simple-bdd-v1` evidence the test harness reads.
    // rt_bdd keeps counts only, so examples are recorded by ordinal.
    for i in 0..total {
        simple_compiler::interpreter::record_external_test_result(
            "jit".to_string(),
            format!("example #{}", i + 1),
            i < passed,
            false,
        );
    }
    let skipped = simple_runtime::value::rt_bdd_skipped_count();
    for i in 0..skipped {
        simple_compiler::interpreter::record_external_test_result(
            "jit".to_string(),
            format!("skipped #{}", i + 1),
            false,
            true,
        );
    }
    (passed, failed, skipped)
}

/// Summarise a JIT-executed spec from the rt_bdd_* runtime state: record each
/// example in the shared BDD result table (verdict + evidence file), print the
/// summary line, and return the exit code (1 when any example failed).
fn finish_jit_spec_entry(path: &Path) -> i32 {
    let (passed, failed, skipped) = record_jit_bdd_results();
    eprintln!(
        "[jit-spec-entry] {} executed on cranelift-jit: {passed} passed, {failed} failed, {skipped} skipped",
        path.display()
    );
    if failed > 0 {
        1
    } else {
        0
    }
}

/// Forward `rt_bdd_*` counts from a JIT run with its own `fn main` into the
/// shared BDD result table.
///
/// Fail-closed rules matching `cli/basic.rs::bdd_failure_exit_code`:
/// * No BDD examples ran (`passed + failed == 0 && skipped == 0`) -> record
///   nothing and return `exit_code` untouched (ordinary programs keep their own
///   exit status and print no verdict line).
/// * At least one example failed and `main` returned 0 -> print `spec failure:`
///   and return exit code 1.
/// * Any non-zero exit code returned by `main` is preserved.
fn finish_jit_bdd_if_ran(exit_code: i64) -> i64 {
    let (passed, failed, _skipped) = record_jit_bdd_results();
    let total = passed + failed;
    if failed > 0 && exit_code == 0 {
        eprintln!("spec failure: {} of {} example(s) failed (exit 1)", failed, total);
        return 1;
    }
    exit_code
}

/// Why the JIT lane of `run_file_with_args` did not finish with an exit code.
#[derive(Debug)]
enum JitRunError {
    /// The JIT could not compile or run the program; none of it ran, so the
    /// interpreter fallback is safe.
    Unsupported(String),
    /// The program already ran (the no-main arm hands the module to the
    /// interpreter) and failed. Must propagate: a fallback would run it twice.
    AlreadyExecuted(String),
}

impl JitRunError {
    fn into_message(self) -> String {
        match self {
            JitRunError::Unsupported(msg) | JitRunError::AlreadyExecuted(msg) => msg,
        }
    }
}

fn jit_failure_must_propagate(jit_err: &str, strict_all: bool) -> bool {
    // error[SPL-PAT-001] (Option pattern shape) is a TYPE error, not a JIT capability gap:
    // demoting it to the interpreter would run the ill-typed program silently.
    // Same for a lowering type error (declared return type, float->int slot):
    // the interpreter would run the ill-typed program and exit 0 (owner
    // decision 2026-11-26, optional_return_into_scalar_fn_accepted_2026-11-26).
    strict_all
        || jit_err.contains("SIMPLE_JIT_STRICT:")
        || jit_err.contains("error[SPL-PAT-001]")
        || jit_err.contains("E-MATCH-LITERAL-KIND")
        || jit_err.contains(simple_compiler::hir::LOWERING_TYPE_ERROR_TAG)
        || jit_err.contains(simple_compiler::hir::NAMED_ARG_FUNCTION_VALUE_MARKER)
        || jit_err.contains(simple_compiler::interpreter::UNLISTED_SELECTIVE_IMPORT_TAG)
        || jit_err.contains(simple_compiler::interpreter::AMBIGUOUS_PRIVATE_GLOBAL_MARKER)
        || is_private_fn_visibility_error(jit_err)
}

/// A private-fn visibility rejection (import rule or call rule) is a
/// compile-time verdict, not a JIT capability gap: re-running the program on
/// the interpreter would execute code the language rejects. It used to do
/// exactly that -- the retry reused the leaked "loading" mark, took the
/// circular-import path, skipped the check, and exited 0.
/// See doc/08_tracking/bug/visibility_error_jit_fallback_fail_open_2026-11-13.md.
fn is_private_fn_visibility_error(jit_err: &str) -> bool {
    jit_err.contains("is not visible to")
        && ((jit_err.contains("private fn `")
            && jit_err.contains(simple_compiler::interpreter::PRIVATE_FN_VISIBILITY_HINT))
            || (jit_err.contains("friend-scoped symbol `")
                && jit_err.contains(simple_compiler::interpreter::FRIEND_SYMBOL_VISIBILITY_HINT)))
}

/// Shared helper for the JIT-compile failure paths that represent a genuine
/// "this module cannot be JIT-compiled" outcome -- currently HIR and MIR
/// lowering errors (`LowerError::UnknownVariable` and friends). This is
/// deliberately narrower than every JIT failure reason: known, documented
/// JIT limitations (lambda/closure ABI mismatch in codegen/jit.rs, the
/// generator/Yield bail-out above, genuine Cranelift codegen bugs) are NOT
/// routed through this helper and stay silently lenient by design, matching
/// the pre-existing scoping discipline recorded at the `SIMPLE_JIT_STRICT
/// fail-open fix` comment in `run_file_with_args` above.
///
/// Mirrors codegen/jit.rs's `first_unresolved_import` convention exactly:
/// always print a loud, greppable `[jit-fallback]` marker naming the
/// failure (a whole-module de-JIT is a proven ~100-1000x-cost defect class
/// here, see the comment on `first_unresolved_import`), then either tag the
/// returned message so `run_file_with_args`'s existing
/// `jit_err.contains("SIMPLE_JIT_STRICT:")` check turns it into a hard,
/// non-zero-exit error, or return the same plain, untagged message as
/// before so the caller falls back to the interpreter unchanged. Off by
/// default: SIMPLE_JIT_STRICT unset or "0" is byte-for-byte the pre-existing
/// lenient behavior (only the message text gained a shared prefix).
///
/// What this can NEVER catch: a silent miscompile that links and *runs* to
/// completion produces no `Err` at all, so there is nothing here to tag.
/// See doc/08_tracking/bug/jit_strict_coverage_gap_2026-07-30.md.
/// Builtin containers whose paren-less accessors are the de-JIT defect class.
///
/// See `PARENLESS_ACCESSOR_FIELDS`. Kept as the exact `struct '<name>'` text
/// that `hir/lower/expr/access.rs:400` (the SOLE producer of the
/// "cannot infer field type while lowering" message -- verified by a
/// whole-tree grep) interpolates, so an `ANY` receiver never matches: the
/// `struct 'ANY'` drops are a DIFFERENT, wider cause that CAN occur in code
/// that compiles, and must stay leniently lenient.
const PARENLESS_ACCESSOR_STRUCTS: [&str; 3] = ["struct 'Array'", "struct 'String'", "struct 'Dict'"];

/// Accessor names that are methods on a builtin container and are NEVER a
/// legitimate field on one. `xs.length` parses as a field access, has no HIR
/// lowering, and de-JITs the whole enclosing module (~100-1000x) while still
/// printing the right answer -- `.length` in particular is the only member the
/// interpreter also evaluates correctly, which is why it accumulated the most
/// sites. Genuine user structs with a `length` field are unaffected: they
/// resolve, so they never reach the error this matches on.
const PARENLESS_ACCESSOR_FIELDS: [&str; 8] = ["length", "len", "size", "empty", "chars", "first", "last", "capacity"];

/// True when a HIR lowering error is the paren-less-container-accessor class.
///
/// This class is escalated to a hard error UNCONDITIONALLY (not merely under
/// `SIMPLE_JIT_STRICT=1`), because it is never present in a working build:
/// every file containing one already fails `bin/simple compile` with this same
/// diagnostic. Making `run` agree with `compile` therefore cannot regress a
/// build that works today -- it only removes the silent ~100-1000x degradation
/// that made the class invisible. See
/// doc/08_tracking/bug/paren_less_accessor_whole_module_de_jit_2026-08-08.md.
fn is_parenless_container_accessor(msg: &str) -> bool {
    if !msg.contains("cannot infer field type while lowering") {
        return false;
    }
    if !PARENLESS_ACCESSOR_STRUCTS.iter().any(|s| msg.contains(s)) {
        return false;
    }
    PARENLESS_ACCESSOR_FIELDS
        .iter()
        .any(|f| msg.contains(&format!("field '{f}'")))
}

/// `jit_strict_fallback_error` with the offending source path, when known.
///
/// The de-JIT message historically named the struct and field but NOT the
/// file, so a drop in a deep import could not be attributed without compiling
/// one file at a time (Finding 2 of the bug doc above). `path` is appended
/// whenever the caller knows it.
fn jit_strict_fallback_error_for(kind: &str, err: &impl std::fmt::Display, path: Option<&Path>) -> String {
    let where_ = match path {
        Some(p) => format!(" [in {}]", p.display()),
        None => String::new(),
    };
    let msg = format!("{err}");

    if msg.contains(simple_compiler::interpreter::UNLISTED_SELECTIVE_IMPORT_TAG)
        || msg.contains(simple_compiler::interpreter::AMBIGUOUS_PRIVATE_GLOBAL_MARKER)
    {
        return format!("{kind}: {msg}{where_}");
    }

    // An import naming a module that does not exist can never be satisfied by
    // any later stage, so de-JITing to the interpreter does not "recover" it --
    // it just moves the failure to the first CALL, where it surfaces as
    // `semantic: function <name> not found` with no mention of the import that
    // caused it. That is exactly how six stdlib files shipped
    // `use string.{char_from_code}` (a module path that never existed in this
    // tree), silently breaking DNS label/TXT decoding and SMTP base64. Escalate
    // unconditionally, on the same reasoning as the paren-less accessor class
    // above: a file with an unresolvable import already fails `simple compile`,
    // so making `run` agree cannot regress a build that works today.
    if msg.contains("cannot resolve import") {
        eprintln!(
            "[jit-fallback] {kind}: {msg}{where_}: the import names a module that does not exist. \
             This is a hard error in every lane -- falling back to the interpreter would only defer \
             the failure to the first call site, reported as an unrelated 'function not found'. \
             Set SIMPLE_ALLOW_UNRESOLVED_IMPORTS=1 to restore the old warn-and-continue behaviour."
        );
        return format!(
            "SIMPLE_JIT_STRICT: {kind}: {msg}{where_}: unresolved import; refusing to fall back to the interpreter"
        );
    }

    if is_parenless_container_accessor(&msg) {
        eprintln!(
            "[jit-fallback] {kind}: {msg}{where_}: paren-less accessor on a builtin container. \
             Use the method form (e.g. `.len()`) instead. This is a hard error in every lane: \
             it already fails `simple compile`, and silently de-JITing the whole module here \
             (~100-1000x slowdown, correct output, no diagnostic) is what made it invisible."
        );
        return format!(
            "SIMPLE_JIT_STRICT: {kind}: {msg}{where_}: paren-less accessor on a builtin \
             container -- use the method form (e.g. `.len()`); refusing to fall back to the interpreter"
        );
    }

    // A lowering TYPE error is the program's verdict, not a JIT gap: the
    // interpreter would run it and exit 0 (owner decision 2026-11-26).
    if msg.contains(simple_compiler::hir::LOWERING_TYPE_ERROR_TAG) {
        return format!("{kind}: {msg}{where_}");
    }

    eprintln!(
        "[jit-fallback] {kind}: {msg}{where_}: whole module dropped to the interpreter \
         (expect ~100-1000x slowdown). Set SIMPLE_JIT_STRICT=1 to turn this into a hard error."
    );
    if std::env::var_os("SIMPLE_JIT_STRICT").is_some_and(|v| v != "0") {
        format!("SIMPLE_JIT_STRICT: {kind}: {msg}{where_}; refusing to fall back to the interpreter")
    } else {
        format!("{kind}: {msg}{where_}")
    }
}

fn should_force_interpreter_for_source(path: &Path) -> bool {
    let normalized = path.to_string_lossy().replace('\\', "/");
    normalized.ends_with("src/app/simpleos_nvme_serial_check/main.spl")
}

fn source_is_lint_entry(path: &Path) -> bool {
    let normalized = path.to_string_lossy().replace('\\', "/");
    normalized.ends_with("src/app/cli/lint_entry.spl")
}

fn should_prefer_interpreter_for_source(path: &Path, extension: &str, cli_args_backed: bool) -> bool {
    match interpreter_preference_reason(path, extension, cli_args_backed) {
        Some(reason) => {
            jit_coverage_report(path, reason);
            true
        }
        None => false,
    }
}

/// Why this source is diverted to the interpreter before the JIT is ever
/// attempted, or `None` if the JIT lane is taken.
///
/// Split out of `should_prefer_interpreter_for_source` so the decision can be
/// *reported* as well as taken. This gate is a whole-module, whole-program
/// switch: when it fires, `run_file_jit` is never called, `compilability.rs`
/// never runs, and NOTHING in the program is JIT-compiled -- there is no
/// per-function JIT/interpreter split on this path. Because it fired silently,
/// the cost it imposes on the self-hosted compiler sat unmeasured; see
/// doc/08_tracking/bug/seed_jit_coverage_self_hosted_compiler_2026-08-21.md.
fn interpreter_preference_reason(path: &Path, extension: &str, cli_args_backed: bool) -> Option<&'static str> {
    if should_force_interpreter_for_source(path) {
        return Some("forced-source-allowlist");
    }
    if extension == "shs" {
        return Some("shs-extension");
    }
    if std::env::var_os("SIMPLE_EXECUTION_MODE").is_some() {
        return None;
    }
    // `lint` / `fix` / `fmt` (all `src/app/cli/lint_entry.spl`) stay on the
    // interpreter unless a lane is requested explicitly above. Their JIT lane
    // has no parity proof and is measurably WRONG, not merely slower: on a
    // fixture with two positional duplicate-typed calls the interpreter reports
    // 2 `unnamed_duplicate_typed_args` warnings and the JIT reports
    // `Lint passed: all files clean` (`_collect_indexed_call_replacements`
    // returns 0 rows when JIT-compiled). A lint that answers "clean" for a
    // dirty file is worse than one that crashes. Until 2026-10-09 this entry
    // only ever ran interpreted, by accident (a HIR lowering error made every
    // JIT attempt fall back); once that error was fixed the JIT lane went live
    // and SEGV'd, then exited 70 on `Array.sort_by`, then went falsely green.
    // On small files the interpreter is also the faster lane (7-14s vs 29s, the
    // JIT lane's fixed compile cost); large files were not compared.
    // See doc/08_tracking/bug/lint_jit_segv_text_as_string_array_2026-10-10.md.
    if source_is_lint_entry(path) {
        return Some("lint-jit-parity-unproven");
    }
    // Was an unconditional SUBSTRING gate ("cli-args-substring"): any entry file
    // merely MENTIONING `std.cli` / `get_cli_args` / `sys_get_args` was diverted
    // to the interpreter before the JIT was ever attempted. That swept in every
    // pure-Simple CLI app -- lint, fmt, test, the whole self-hosted compiler
    // surface -- and cost `lint` 2.7x (29.7s interpreted vs 11.0s JIT, measured
    // 2026-08-21 on src/compiler/80.driver/driver_types.spl).
    //
    // The gate existed because the JIT lane had no argv hook. It does now:
    // `run_file_with_args` calls `simple_compiler::set_interpreter_args(args)`
    // (which also calls `rt_set_args_vec`) for EVERY lane before choosing one,
    // so the hosted runtime's argv store is populated identically for JIT and
    // interpreter. `cli_args_backed` is the
    // real capability check -- the caller asks the symbol provider whether that
    // store's accessor is actually linked into THIS build -- so the gate now
    // fires only when the capability is genuinely absent, instead of whenever a
    // string appears in a file. See
    // doc/08_tracking/bug/seed_jit_coverage_self_hosted_compiler_2026-08-21.md.
    if !cli_args_backed && source_uses_cli_args(path) {
        return Some("cli-args-unbacked-runtime");
    }
    if source_uses_jit_unsafe_graphics_runtime(path) {
        return Some("jit-unsafe-graphics");
    }
    None
}

/// Level-gated de-JIT census (`SIMPLE_JIT_COVERAGE=1`, default off).
///
/// Prints one greppable `[jit-coverage]` line per whole-module de-JIT decision.
/// Deliberately cheap and side-effect-free so it can be left compiled in: the
/// env var is read once per decision and the common case is a single
/// `var_os` miss.
pub(crate) fn jit_coverage_report(path: &Path, reason: &str) {
    // The engine receipt is recorded BEFORE the `SIMPLE_JIT_COVERAGE` gate, and
    // deliberately outside it. The census below is a debugging convenience and
    // may stay off; the demotion RECORD may not, because a demotion nobody can
    // see is the defect this exists to fix. See
    // `simple_common::engine_receipt::record_demotion`.
    simple_common::engine_receipt::record_demotion(reason, &path.display().to_string());
    if std::env::var_os("SIMPLE_JIT_COVERAGE").is_none() {
        return;
    }
    eprintln!(
        "[jit-coverage] de-jit whole-module reason={} path={}",
        reason,
        path.display()
    );
}

fn source_uses_cli_args(path: &Path) -> bool {
    let normalized = path.to_string_lossy().replace('\\', "/");
    if normalized.ends_with("src/app/cli/main.spl") {
        return true;
    }

    let Ok(source) = std::fs::read_to_string(path) else {
        return false;
    };
    source.contains("get_cli_args")
        || source.contains("rt_cli_get_args")
        || source.contains("sys_get_args")
        || source.contains("rt_get_args")
        || source.contains("std.cli")
}

fn source_uses_jit_unsafe_graphics_runtime(path: &Path) -> bool {
    let Ok(source) = std::fs::read_to_string(path) else {
        return false;
    };
    // gpu.engine2d sources JIT by default since the cross-module private-symbol
    // collision fix (cranelift_f32_trig_wrapper_codegen_2026-07-02 Residual).
    // Escape hatch: SIMPLE_EXECUTION_MODE=interpreter.
    //
    // The gate keys on what the program IMPORTS, not on text it happens to
    // contain: the old `source.contains("window_winit")` divert sent any file
    // that merely mentioned the token in a comment or string literal to the
    // interpreter, so lane choice depended on comment text and 2D startup
    // timings were lane timings in disguise. Parse the entry file and divert
    // only when a `use`-family declaration names `window_winit` as an exact
    // module path segment or import target. A parse failure keeps the old
    // conservative substring divert: a winit program must not reach the JIT
    // lane through a gate-time parse hiccup. See
    // doc/08_tracking/bug/seed_window_winit_substring_lane_gate_2026-11-26.md.
    let Ok(ast) = Parser::new(&source).parse() else {
        return source.contains("window_winit");
    };
    ast.items.iter().any(item_imports_window_winit)
}

/// A top-level item triggers the graphics gate when it is a `use`-family
/// declaration naming `window_winit` as a module path segment or import
/// target. Segment-exact, never substring: `std.io.window_winit` matches,
/// `my_window_winit_utils` does not.
fn item_imports_window_winit(item: &simple_parser::ast::Node) -> bool {
    use simple_parser::ast::Node as N;
    match item {
        N::UseStmt(stmt) => import_names_window_winit(&stmt.path.segments, &stmt.target),
        N::MultiUse(multi) => multi
            .imports
            .iter()
            .any(|(path, target)| import_names_window_winit(&path.segments, target)),
        N::ExportUseStmt(stmt) => import_names_window_winit(&stmt.path.segments, &stmt.target),
        N::CommonUseStmt(stmt) => import_names_window_winit(&stmt.path.segments, &stmt.target),
        _ => false,
    }
}

fn import_names_window_winit(segments: &[String], target: &simple_parser::ast::ImportTarget) -> bool {
    use simple_parser::ast::ImportTarget as T;
    if segments.iter().any(|segment| segment == "window_winit") {
        return true;
    }
    match target {
        // `use std.io.window_winit` binds the module itself: the final segment
        // lands in the single/aliased target instead of the path.
        T::Single(name) => name == "window_winit",
        T::Aliased { name, .. } => name == "window_winit",
        T::Group(items) => items.iter().any(import_target_names_window_winit),
        T::Glob => false,
    }
}

fn import_target_names_window_winit(target: &simple_parser::ast::ImportTarget) -> bool {
    use simple_parser::ast::ImportTarget as T;
    match target {
        T::Single(name) => name == "window_winit",
        T::Aliased { name, .. } => name == "window_winit",
        T::Group(items) => items.iter().any(import_target_names_window_winit),
        T::Glob => false,
    }
}

thread_local! {
    /// Set once the user's program begins executing inside a JIT-lane attempt.
    static PROGRAM_STARTED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Record that the program itself is about to run. From here on a failure,
/// including a panic, is final: nothing may run the program a second time.
fn mark_program_started() {
    PROGRAM_STARTED.with(|started| started.set(true));
}

/// Run a JIT-lane attempt and return its panic payload for the interpreter
/// fallback, but only while none of the program has run. A panic raised after
/// [`mark_program_started`] is resumed, because falling back would repeat the
/// output and side effects the program already produced.
fn guarded_jit_attempt<T>(attempt: impl FnOnce() -> T) -> Result<T, Box<dyn std::any::Any + Send>> {
    let outer = PROGRAM_STARTED.with(|started| started.replace(false));
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(attempt));
    let started = PROGRAM_STARTED.with(|started| started.replace(outer));
    match result {
        Err(payload) if started => std::panic::resume_unwind(payload),
        other => other,
    }
}

fn panic_payload_to_string(payload: &(dyn std::any::Any + Send)) -> String {
    if let Some(message) = payload.downcast_ref::<&str>() {
        return (*message).to_string();
    }
    if let Some(message) = payload.downcast_ref::<String>() {
        return message.clone();
    }
    "non-string panic payload".to_string()
}

#[cfg(test)]
mod tests {
    use super::{
        script_entry_enabled, interpreter_preference_reason, panic_payload_to_string, should_force_interpreter_for_source,
        should_prefer_interpreter_for_source, source_uses_cli_args, source_uses_jit_unsafe_graphics_runtime,
    };

    #[test]
    fn script_entry_is_default_on_and_opt_out() {
        use std::ffi::OsStr;
        assert!(script_entry_enabled(None));
        assert!(script_entry_enabled(Some(OsStr::new("1"))));
        assert!(script_entry_enabled(Some(OsStr::new(""))));
        for off in ["0", "false", "off", "OFF", "False"] {
            assert!(!script_entry_enabled(Some(OsStr::new(off))), "{off}");
        }
    }

    /// The de-JIT census must NAME the gate that fired, not just return a bool.
    ///
    /// Measured 2026-08-21: every pure-Simple CLI app -- `lint`, `fmt`, `test`,
    /// the whole self-hosted compiler surface -- is diverted here by a plain
    /// SUBSTRING test for `std.cli` / `get_cli_args` on the ENTRY FILE, so the
    /// JIT is never attempted and `compilability.rs` (the per-function
    /// `FallbackReason` classifier) never runs on that lane at all. This test
    /// pins the reason strings the census emits; without them the divert is
    /// silent, which is exactly why the cost went unmeasured.
    #[test]
    fn interpreter_preference_reason_names_the_unbacked_cli_args_gate() {
        let dir = tempdir().expect("tempdir");
        let path = dir.path().join("entry.spl");
        fs::write(
            &path,
            "use std.cli.cli_util (get_cli_args)\n\nfn main():\n    print \"hi\"\n",
        )
        .expect("write fixture");
        // Guard against a stray ambient override in the test environment.
        std::env::remove_var("SIMPLE_EXECUTION_MODE");
        // Capability ABSENT: the divert still happens, and is still named.
        assert_eq!(
            interpreter_preference_reason(&path, "spl", false),
            Some("cli-args-unbacked-runtime"),
            "with no argv accessor linked, a std.cli source must be de-JIT'd, reason named"
        );
        assert!(should_prefer_interpreter_for_source(&path, "spl", false));

        // Capability PRESENT (the normal build): the same source must now take
        // the JIT lane and report NO reason. This is the regression that the old
        // substring gate made impossible -- see
        // doc/08_tracking/bug/seed_jit_coverage_self_hosted_compiler_2026-08-21.md.
        assert_eq!(
            interpreter_preference_reason(&path, "spl", true),
            None,
            "a std.cli source must NOT be de-JIT'd when the runtime provides argv"
        );
        assert!(!should_prefer_interpreter_for_source(&path, "spl", true));
    }

    /// The complement: a source with no gate trigger must take the JIT lane and
    /// report NO reason. A census that fired for everything would be as useless
    /// as one that fired for nothing.
    #[test]
    fn interpreter_preference_reason_is_none_for_an_ordinary_source() {
        let dir = tempdir().expect("tempdir");
        let path = dir.path().join("plain.spl");
        fs::write(&path, "fn main():\n    print \"hi\"\n").expect("write fixture");
        std::env::remove_var("SIMPLE_EXECUTION_MODE");
        assert_eq!(interpreter_preference_reason(&path, "spl", true), None);
        assert!(!should_prefer_interpreter_for_source(&path, "spl", true));
    }

    /// The lint entry is pinned to the interpreter by default (its JIT lane
    /// reports dirty files as clean), under either path separator, and an
    /// explicit `SIMPLE_EXECUTION_MODE` still reaches the JIT for parity work.
    /// A sibling CLI entry must not be swept in.
    #[test]
    fn interpreter_preference_reason_pins_the_lint_entry() {
        std::env::remove_var("SIMPLE_EXECUTION_MODE");
        for lint in ["repo/src/app/cli/lint_entry.spl", r"C:\repo\src\app\cli\lint_entry.spl"] {
            assert_eq!(
                interpreter_preference_reason(Path::new(lint), "spl", true),
                Some("lint-jit-parity-unproven")
            );
        }
        assert_eq!(
            interpreter_preference_reason(Path::new("repo/src/app/cli/check_entry.spl"), "spl", true),
            None
        );
    }

    /// `.shs` and the forced allowlist are separate gates and must not be
    /// collapsed into the cli-args reason -- they have different fixes.
    #[test]
    fn interpreter_preference_reason_distinguishes_the_shs_gate() {
        let dir = tempdir().expect("tempdir");
        let path = dir.path().join("script.shs");
        fs::write(&path, "fn main():\n    print \"hi\"\n").expect("write fixture");
        assert_eq!(interpreter_preference_reason(&path, "shs", true), Some("shs-extension"));
    }
    use std::fs;
    use std::path::Path;
    use tempfile::tempdir;

    /// Guards the invariant `run_file_jit` relies on to refuse a JIT run that
    /// would silently skip module-level BDD examples: `extract_file_test_meta`
    /// counts examples declared at MODULE level and does NOT descend into
    /// function bodies. If it ever started descending, the bail-out would fire
    /// for ordinary programs that merely call a test helper from `main`.
    fn module_level_example_count(source: &str) -> usize {
        let mut parser = simple_parser::Parser::new(source);
        let ast = parser.parse().expect("fixture must parse");
        simple_parser::test_analyzer::extract_file_test_meta(&ast.items, None).total_tests
    }

    #[test]
    fn synthesizes_spec_entry_main_for_mainless_spec_module() {
        use simple_parser::ast::Node as N;
        let source = "val k = 1\n\nfn helper() -> i64:\n    k\n\ndescribe \"g\":\n    it \"a\":\n        expect(helper()).to_equal(1)\n";
        let mut ast = simple_parser::Parser::new(source).parse().expect("fixture must parse");
        assert!(super::synthesize_spec_main(&mut ast.items));
        let main = ast
            .items
            .iter()
            .find_map(|i| match i {
                N::Function(f) if f.name == "main" => Some(f),
                _ => None,
            })
            .expect("main synthesized");
        // describe moved into main (+ the `0` tail); the global and fn stay put.
        assert_eq!(main.body.statements.len(), 2);
        assert!(ast.items.iter().any(|i| matches!(i, N::Let(_))));
        assert!(ast.items.iter().any(|i| matches!(i, N::Function(f) if f.name == "helper")));
        assert_eq!(module_level_example_count_items(&ast.items), 0);
        // Idempotent / never fires for a module that already has main or no examples.
        assert!(!super::synthesize_spec_main(&mut ast.items));
        let mut plain = simple_parser::Parser::new("print \"hi\"\n").parse().unwrap();
        assert!(!super::synthesize_spec_main(&mut plain.items));
    }

    fn script_main_len(source: &str) -> Option<usize> {
        use simple_parser::ast::Node as N;
        let mut ast = simple_parser::Parser::new(source).parse().expect("fixture must parse");
        if !super::synthesize_script_main(&mut ast.items) {
            return None;
        }
        ast.items.iter().find_map(|i| match i {
            N::Function(f) if f.name == "main" => Some(f.body.statements.len()),
            _ => None,
        })
    }

    /// A mainless script (module-level statements, no BDD examples) gets a
    /// synthesized `main` so it runs on the JIT instead of bailing with
    /// `jit-bail:no-main-fn`. Globals and declarations stay at module level.
    #[test]
    fn synthesizes_script_main_for_mainless_script() {
        use simple_parser::ast::Node as N;
        let source = "var s = 1\n\nfn twice(n: i64) -> i64:\n    n * 2\n\nwhile s < 10:\n    s = twice(s)\nprint \"s={s}\"\n";
        let mut ast = simple_parser::Parser::new(source).parse().expect("fixture must parse");
        assert!(super::synthesize_script_main(&mut ast.items));
        let main = ast
            .items
            .iter()
            .find_map(|i| match i {
                N::Function(f) if f.name == "main" => Some(f),
                _ => None,
            })
            .expect("main synthesized");
        // while + print moved into main (+ the `0` tail), in source order.
        assert_eq!(main.body.statements.len(), 3);
        assert!(matches!(main.body.statements[0], N::While(_)));
        assert!(ast.items.iter().any(|i| matches!(i, N::Let(_))));
        assert!(ast.items.iter().any(|i| matches!(i, N::Function(f) if f.name == "twice")));
        // Nothing is left for the entry path to skip, and it is idempotent.
        assert_eq!(super::ExecCore::jit_skipped_top_level_statements(&ast.items), 0);
        assert!(!super::synthesize_script_main(&mut ast.items));
    }

    /// Moving a statement into `main` runs it AFTER every global initializer.
    /// A binding that follows a statement would therefore be initialized
    /// before that statement instead of after it: refuse, keep the interpreter.
    #[test]
    fn script_main_refuses_a_binding_after_a_statement() {
        assert_eq!(script_main_len("var s = 1\ns = s + 1\nval t = s * 2\nprint \"t={t}\"\n"), None);
        // Same statements with every binding first are admitted.
        assert_eq!(script_main_len("var s = 1\nvar t = 0\ns = s + 1\nt = s * 2\nprint \"t={t}\"\n"), Some(4));
    }

    #[test]
    fn script_main_never_fires_for_main_spec_or_declaration_only_modules() {
        assert_eq!(script_main_len("print \"a\"\nfn main():\n    print \"b\"\n"), None);
        assert_eq!(script_main_len("describe \"g\":\n    it \"a\":\n        expect(1).to_equal(1)\n"), None);
        assert_eq!(script_main_len("val k = 1\n\nfn helper() -> i64:\n    k\n"), None);
    }

    /// Regression: the skipped-statement demotion guard re-parses the entry
    /// file from disk, so it never saw that `synthesize_spec_main` had already
    /// moved the spec's `describe` into the synthesized `main`. Every spec run
    /// under SIMPLE_JIT_SPEC_ENTRY=1 was demoted with "module has 1 top-level
    /// statement(s) that the JIT entry path would silently skip".
    /// See doc/08_tracking/bug/seed_jit_spec_entry_demoted_by_entry_reparse_2026-11-14.md.
    #[test]
    fn spec_entry_synthesis_leaves_no_skipped_entry_statements() {
        let dir = tempdir().expect("tempdir");
        let path = dir.path().join("cap_spec.spl");
        let source = "val k = 1\n\nfn helper() -> i64:\n    k\n\ndescribe \"g\":\n    it \"a\":\n        expect(helper()).to_equal(1)\n";
        fs::write(&path, source).expect("write fixture");
        let mut ast = simple_parser::Parser::new(source).parse().expect("fixture must parse");
        assert!(super::synthesize_spec_main(&mut ast.items));
        assert_eq!(
            super::ExecCore::jit_entry_skipped_statements(&path, &ast.items, true),
            0,
            "a synthesized spec main runs the entry's describe; nothing is skipped"
        );
        // Without synthesis the same describe IS skipped by a main-only entry.
        assert_eq!(super::ExecCore::jit_entry_skipped_statements(&path, &ast.items, false), 1);
        // The guard still fires for an ordinary program with a stray statement.
        let prog = dir.path().join("prog.spl");
        fs::write(&prog, "print \"x\"\n\nfn main():\n    print \"hi\"\n").expect("write fixture");
        let prog_ast = simple_parser::Parser::new("fn main():\n    print \"hi\"\n").parse().unwrap();
        assert_eq!(super::ExecCore::jit_entry_skipped_statements(&prog, &prog_ast.items, false), 1);
    }

    fn module_level_example_count_items(items: &[simple_parser::ast::Node]) -> usize {
        simple_parser::test_analyzer::extract_file_test_meta(items, None).total_tests
    }

    #[test]
    fn counts_module_level_bdd_examples_that_the_jit_entry_path_would_skip() {
        let source = "describe \"g\":\n    it \"a\":\n        expect(1).to_equal(1)\n\n    it \"b\":\n        expect(2).to_equal(2)\n\nfn main():\n    print \"hi\"\n";
        assert_eq!(module_level_example_count(source), 2);
    }

    #[test]
    fn ignores_examples_nested_inside_a_function_body() {
        let source = "fn main():\n    describe \"g\":\n        it \"a\":\n            expect(1).to_equal(1)\n";
        assert_eq!(module_level_example_count(source), 0);
    }

    #[test]
    fn counts_zero_for_a_plain_program_with_no_examples() {
        let source = "fn main():\n    print \"hi\"\n";
        assert_eq!(module_level_example_count(source), 0);
    }

    #[test]
    fn forces_interpreter_for_physical_nvme_serial_checker() {
        assert!(should_force_interpreter_for_source(Path::new(
            "src/app/simpleos_nvme_serial_check/main.spl"
        )));
        assert!(should_force_interpreter_for_source(Path::new(
            "/repo/src/app/simpleos_nvme_serial_check/main.spl"
        )));
    }

    #[test]
    fn keeps_other_sources_on_normal_execution_path() {
        assert!(!should_force_interpreter_for_source(Path::new("src/app/os/main.spl")));
        assert!(!should_force_interpreter_for_source(Path::new(
            "src/app/simpleos_nvme_serial_check/helper.spl"
        )));
    }

    #[test]
    fn detects_cli_arg_scripts_for_interpreter_fast_path() {
        let dir = tempdir().unwrap();
        let script = dir.path().join("cli_args.spl");
        fs::write(
            &script,
            "use std.cli.cli_util (get_cli_args)\nfn main():\n    val args = get_cli_args()\n",
        )
        .unwrap();

        assert!(source_uses_cli_args(&script));
        assert!(should_prefer_interpreter_for_source(&script, "spl", false));
        // ...but not once the runtime actually backs argv.
        assert!(!should_prefer_interpreter_for_source(&script, "spl", true));
    }

    #[test]
    fn detects_direct_sys_get_args_for_argument_preserving_path() {
        let dir = tempdir().unwrap();
        let script = dir.path().join("sys_args.spl");
        fs::write(
            &script,
            "extern fn sys_get_args() -> [text]\nfn main():\n    val args = sys_get_args()\n",
        )
        .unwrap();

        assert!(source_uses_cli_args(&script));
        assert!(should_prefer_interpreter_for_source(&script, "spl", false));
        // ...but not once the runtime actually backs argv.
        assert!(!should_prefer_interpreter_for_source(&script, "spl", true));
    }

    #[test]
    fn full_cli_entry_uses_interpreter_fast_path_for_dispatch_args() {
        assert!(source_uses_cli_args(Path::new("src/app/cli/main.spl")));
        assert!(source_uses_cli_args(Path::new("/repo/src/app/cli/main.spl")));
        assert!(should_prefer_interpreter_for_source(
            Path::new("src/app/cli/main.spl"),
            "spl",
            false
        ));
    }

    #[test]
    fn keeps_plain_sources_on_jit_path() {
        let dir = tempdir().unwrap();
        let script = dir.path().join("plain.spl");
        fs::write(&script, "fn main():\n    print \"ok\"\n").unwrap();

        assert!(!source_uses_cli_args(&script));
        assert!(!should_prefer_interpreter_for_source(&script, "spl", true));
    }

    #[test]
    fn shell_scripts_use_interpreter_path() {
        assert!(should_prefer_interpreter_for_source(
            Path::new("scripts/check.shs"),
            "shs",
            true
        ));
    }

    #[test]
    fn graphics_runtime_sources_use_interpreter_fast_path() {
        let dir = tempdir().unwrap();
        let script = dir.path().join("gui.spl");
        fs::write(
            &script,
            "use std.io.window_winit.{create_window}\nuse std.gc_async_mut.gpu.engine2d.engine.{Engine2D}\nfn main():\n    print \"gui\"\n",
        )
        .unwrap();

        assert!(source_uses_jit_unsafe_graphics_runtime(&script));
        assert!(should_prefer_interpreter_for_source(&script, "spl", true));
    }

    #[test]
    fn engine2d_sources_stay_on_jit_path() {
        let dir = tempdir().unwrap();
        let script = dir.path().join("game2d.spl");
        fs::write(
            &script,
            "use std.gc_async_mut.gpu.engine2d.engine.{Engine2D}\nfn main():\n    print \"game\"\n",
        )
        .unwrap();

        assert!(!source_uses_jit_unsafe_graphics_runtime(&script));
        assert!(!should_prefer_interpreter_for_source(&script, "spl", true));
    }

    /// Regression for
    /// doc/08_tracking/bug/seed_window_winit_substring_lane_gate_2026-11-26.md:
    /// the gate used to be `source.contains("window_winit")`, so a COMMENT
    /// mentioning the token diverted the whole program to the interpreter
    /// (measured: ~4x faster "startup" that was just the cheaper lane). Only
    /// an actual import may divert.
    #[test]
    fn comment_mention_of_window_winit_stays_on_jit_path() {
        let dir = tempdir().unwrap();
        let script = dir.path().join("commented.spl");
        fs::write(
            &script,
            "# window_winit\nuse std.gc_async_mut.gpu.engine2d.engine.{Engine2D}\nfn main():\n    print \"ok\"\n",
        )
        .unwrap();

        assert!(!source_uses_jit_unsafe_graphics_runtime(&script));
        assert!(!should_prefer_interpreter_for_source(&script, "spl", true));
    }

    /// The string-literal twin of the comment case (the exact shape of
    /// test/fixtures/engine_receipt/demote_graphics_text.spl): a program that
    /// stores "window_winit" in a text value imports nothing and must keep
    /// the JIT lane.
    #[test]
    fn string_literal_mention_of_window_winit_stays_on_jit_path() {
        let dir = tempdir().unwrap();
        let script = dir.path().join("literal.spl");
        fs::write(
            &script,
            "fn main():\n    val backend = \"window_winit\"\n    print \"backend={backend}\"\n",
        )
        .unwrap();

        assert!(!source_uses_jit_unsafe_graphics_runtime(&script));
        assert!(!should_prefer_interpreter_for_source(&script, "spl", true));
    }

    /// The single-item form `use std.io.window_winit` binds the module itself:
    /// the final path segment lands in the import target, not the path, and
    /// must still divert.
    #[test]
    fn single_item_window_winit_import_uses_interpreter_fast_path() {
        let dir = tempdir().unwrap();
        let script = dir.path().join("single.spl");
        fs::write(&script, "use std.io.window_winit\nfn main():\n    print \"gui\"\n").unwrap();

        assert!(source_uses_jit_unsafe_graphics_runtime(&script));
        assert!(should_prefer_interpreter_for_source(&script, "spl", true));
    }

    #[test]
    fn panic_payload_formatter_keeps_jit_fallback_message_readable() {
        let payload = std::panic::catch_unwind(|| panic!("rt_winit_event_loop_new")).unwrap_err();
        assert_eq!(panic_payload_to_string(payload.as_ref()), "rt_winit_event_loop_new");
    }

    /// B3 for-in regression: the generator-detection helper correctly identifies
    /// a MIR module that contains a Yield instruction so run_file_jit can bail
    /// out early and let the interpreter fallback handle it.
    #[test]
    fn generator_yield_detected_in_mir_module() {
        use simple_compiler::mir::{MirBlock, MirFunction, MirInst, MirModule, VReg};
        use simple_parser::ast::Visibility;
        use simple_compiler::hir::TypeId;

        // Build a minimal MIR module with one function that has a Yield instruction.
        let mut func = MirFunction::new("gen".to_string(), TypeId::ANY, Visibility::Public);
        let block = func.blocks.first_mut().expect("entry block exists");
        block.instructions.push(MirInst::Yield { value: VReg(0) });

        let has_generator = func
            .blocks
            .iter()
            .any(|b| b.instructions.iter().any(|i| matches!(i, MirInst::Yield { .. })));
        assert!(has_generator, "function with Yield should be detected as a generator");

        // A plain function (no Yield) must NOT trigger the fallback.
        let plain = MirFunction::new("main".to_string(), TypeId::ANY, Visibility::Public);
        let plain_has_generator = plain
            .blocks
            .iter()
            .any(|b| b.instructions.iter().any(|i| matches!(i, MirInst::Yield { .. })));
        assert!(
            !plain_has_generator,
            "plain function without Yield should not be flagged as a generator"
        );
    }
}

impl Default for ExecCore {
    fn default() -> Self {
        Self::new()
    }
}

/// Run the main function from a loaded module
pub fn run_main(module: &LoadedModule) -> Result<i32, String> {
    // Fail closed on a genuinely empty code section: this is the "no user
    // code compiled at all" signature of a stub/no-op SMF (bug
    // seed_compile_smf_stub_fail_open_2026-07-17). Bounded, obvious guard
    // only -- a real (even trivial) compiled `main` always emits at least a
    // `ret`-equivalent instruction, so this never rejects legitimate output.
    if module.code_mem.size() == 0 {
        return Err(format!(
            "cannot run {}: module has an empty code section (no compiled user code) -- refusing to silently exit 0",
            module.path.display()
        ));
    }
    type MainFn = extern "C" fn() -> i32;
    let main: MainFn = module.entry_point().ok_or("no main entry found")?;
    Ok(main())
}

fn run_module_init(module: &LoadedModule) -> Result<(), String> {
    type InitFn = extern "C" fn();
    let Some(init) = module.get_function::<InitFn>("__module_init") else {
        return Ok(());
    };
    init();
    Ok(())
}

#[cfg(test)]
mod execution_mode_validation_tests {
    use super::{jit_failure_must_propagate, ExecutionMode};

    #[test]
    fn strict_all_propagates_raw_jit_errors_without_widening_default_strict() {
        let raw_codegen_error = "Cranelift JIT compile: Module error codegen 4 bodies failed";
        assert!(!jit_failure_must_propagate(raw_codegen_error, false));
        assert!(jit_failure_must_propagate(
            "SIMPLE_JIT_STRICT: unresolved import",
            false
        ));
        assert!(jit_failure_must_propagate(raw_codegen_error, true));
    }

    /// visibility_error_jit_fallback_fail_open_2026-11-13: both producers of a
    /// private-fn visibility rejection (import rule, call rule) must stop the
    /// JIT -> interpreter fallback; an unrelated semantic error must not.
    #[test]
    fn private_fn_visibility_errors_never_fall_back() {
        let import_rule = "semantic: private fn `secret_helper` of module `app.sub.lib_mod` (/r/app/sub/lib_mod.spl) \
                           is not visible to /r/app/main.spl; mark it `pub` or `export` it";
        let call_rule = "semantic: private fn `secret_helper` of module `/r/a/m.spl` is not visible to /r/b/c.spl; \
                         mark it `pub` or `export` it";
        let friend_rule = "semantic: friend-scoped symbol `secret_helper` of module `/r/a/m.spl` is not visible to /r/b/c.spl \
                           (only same package or declared `friend` packages may access `pub(friend)` / `internal_export` symbols)";
        assert!(jit_failure_must_propagate(import_rule, false));
        assert!(jit_failure_must_propagate(call_rule, false));
        assert!(jit_failure_must_propagate(friend_rule, false));
        assert!(!jit_failure_must_propagate("semantic: function secret_helper not found", false));
    }

    /// optional_return_into_scalar_fn_accepted_2026-11-26: lowering type
    /// errors (Option -> scalar return, float -> int slot, primitive return
    /// mismatch) stop the fallback; a plain lowering gap still falls back.
    #[test]
    fn lowering_type_errors_never_fall_back() {
        let option_return = "HIR lowering error: Unsupported feature: error[E1003] type mismatch: `value` is declared \
                             to return `i64` but returns `i64?`";
        let float_slot = "HIR lowering error: Unsupported feature: error[E1003] type mismatch: argument 1 of `f` is \
                          declared as `i64` but receives `f64`";
        let float_return = "HIR lowering error: Unsupported feature: error[E1003] type mismatch: `f` is declared \
                            to return `i64` but returns `f64`";
        // Other primitive return mismatches stay untagged and keep the fallback.
        let return_pair = "HIR lowering error: Type mismatch: expected TypeId(5), found TypeId(12)";
        assert!(jit_failure_must_propagate(option_return, false));
        assert!(jit_failure_must_propagate(float_slot, false));
        assert!(jit_failure_must_propagate(float_return, false));
        assert!(!jit_failure_must_propagate(return_pair, false));
        assert!(!jit_failure_must_propagate("HIR lowering error: Unknown variable: x", false));
    }

    /// End to end on the default (JIT) lane: a main-less product file that
    /// imports a private fn from another directory must be rejected, not run on
    /// the interpreter fallback. Red before the fix: Ok(0) after printing 42.
    #[test]
    fn private_import_from_other_dir_fails_closed_on_jit_lane() {
        let dir = tempfile::tempdir().expect("tempdir");
        let sub = dir.path().join("app").join("sub");
        std::fs::create_dir_all(&sub).unwrap();
        std::fs::write(
            sub.join("lib_mod.spl"),
            "fn secret_helper() -> i64:\n    42\npub fn open_api() -> i64:\n    secret_helper()\n",
        )
        .unwrap();
        let entry = dir.path().join("app").join("main.spl");
        std::fs::write(&entry, "use app.sub.lib_mod.{secret_helper}\nprint secret_helper()\n").unwrap();
        let core = super::ExecCore::new();
        if !core.execution_mode.is_jit() {
            return; // SIMPLE_EXECUTION_MODE overrides the lane under test
        }
        let _env = jit_env_lock();
        let result = core.run_file_with_args(&entry, vec![]);
        let err = result.expect_err("private import must be rejected, not executed by the interpreter fallback");
        assert!(err.contains("is not visible to"), "unexpected error: {err}");
        // The loader half of the fix: a rejected import must not leave the
        // module marked "loading", or any later in-process load of it takes
        // the circular-import path, skips the check, and runs. Red before the
        // fix: the second interpreted run returned Ok(0).
        for attempt in 0..2 {
            let again = core.run_file_interpreted(&entry);
            assert!(
                again.as_ref().is_err_and(|e| e.contains("is not visible to")),
                "interpreted retry #{attempt} must still reject: {again:?}"
            );
        }
    }

    /// no_main_runtime_error_reruns_on_interpreter_2026-11-13: a main-less
    /// script already runs on the interpreter inside `run_file_jit`; when it
    /// fails at runtime the driver must propagate, not run it a second time.
    /// Red before the fix: the side-effect file held two lines.
    #[test]
    fn no_main_runtime_error_runs_once_on_jit_lane() {
        let dir = tempfile::tempdir().expect("tempdir");
        let side = dir.path().join("side.txt");
        let entry = dir.path().join("noman.spl");
        std::fs::write(
            &entry,
            format!(
                "extern fn rt_file_append_text(path: text, content: text) -> bool\n\
                 val ok = rt_file_append_text(\"{}\", \"A\\n\")\n\
                 print \"A\"\n\
                 val xs = [1]\n\
                 print xs[5]\n",
                side.display()
            ),
        )
        .unwrap();
        let core = super::ExecCore::new();
        if !core.execution_mode.is_jit() {
            return; // SIMPLE_EXECUTION_MODE overrides the lane under test
        }
        let _env = jit_env_lock();
        let result = core.run_file_with_args(&entry, vec![]);
        let err = result.expect_err("a runtime error must fail the run");
        assert!(err.contains("index out of bounds"), "unexpected error: {err}");
        let written = std::fs::read_to_string(&side).expect("side-effect file");
        assert_eq!(written.lines().count(), 1, "program ran more than once: {written:?}");
    }

    /// jit_imported_toplevel_statement_reads_entry_import_binding_2026-12-16:
    /// `a` and `b` both declare `X`; the entry imports `a`'s. `b`'s top-level
    /// statement was moved into the synthesized, owner-less `main`, where `X`
    /// resolved through the entry's import (1000) instead of `b`'s own 2000.
    #[test]
    fn imported_top_level_statement_reads_its_own_module_global_on_jit_lane() {
        let dir = tempfile::tempdir().expect("tempdir");
        let side = dir.path().join("side.txt").display().to_string().replace('\\', "/");
        let ext = "extern fn rt_file_append_text(path: text, content: text) -> bool\n";
        std::fs::write(dir.path().join("a.spl"), "val X: i64 = 1000\n").unwrap();
        std::fs::write(
            dir.path().join("b.spl"),
            format!(
                "{ext}val X: i64 = 2000\nvar seen: i64 = 0\n\
                 if X > 0:\n    seen = seen + X\n    \
                 rt_file_append_text(\"{side}\", \"B {{X}} {{seen}}\\n\")\n\
                 fn b_value() -> i64:\n    X\n"
            ),
        )
        .unwrap();
        let entry = dir.path().join("main.spl");
        std::fs::write(
            &entry,
            format!(
                "use a.{{X}}\nuse b.{{b_value}}\n{ext}\
                 rt_file_append_text(\"{side}\", \"E {{X}} {{b_value()}}\\n\")\n"
            ),
        )
        .unwrap();
        let core = super::ExecCore::new();
        if !core.execution_mode.is_jit() {
            return; // SIMPLE_EXECUTION_MODE overrides the lane under test
        }
        let _env = jit_env_lock();
        std::env::set_var("SIMPLE_JIT_STRICT", "1");
        let result = core.run_file_with_args(&entry, vec![]);
        std::env::remove_var("SIMPLE_JIT_STRICT");
        assert_eq!(result, Ok(0), "strict JIT run must not bail");
        let written = std::fs::read_to_string(dir.path().join("side.txt")).expect("side-effect file");
        assert_eq!(written, "B 2000 2000\nE 1000 2000\n");
    }

    /// Entry synthesis splits each contiguous run of one imported owner's
    /// statements into an owner-tagged, collision-free carrier helper called
    /// from `main` in source order; entry statements and statements that can
    /// exit or defer in the enclosing function (`return` at any depth, `?`,
    /// `or_return:`, `defer`/`errdefer`, `guard`) stay in `main` behind their
    /// statement-owner marker so early exits and error propagation keep ending
    /// the program.
    #[test]
    fn entry_synthesis_moves_imported_statements_into_owner_carriers_and_keeps_escapes_in_main() {
        use simple_parser::ast::{ConstStmt, Expr, Node as N, Visibility};
        let marker = |owner: &str| {
            N::Const(ConstStmt {
                span: simple_parser::token::Span::new(0, 0, 0, 0),
                name: format!("__simple_flatten_statement_owner__={owner}"),
                ty: None,
                value: Expr::Nil,
                visibility: Visibility::Private,
                attributes: vec![],
            })
        };
        let parsed = simple_parser::Parser::new(
            "print 1\nprint 2\nval g = 3\nprint 3\nprint 4\nprint 5\nif true:\n    return 6\nmk()?\nprint 7\n",
        )
        .parse()
        .expect("parse");
        let mut source = parsed.items.into_iter();
        let mut items = Vec::new();
        for owner in [
            Some("/m/b.spl"),
            Some("/m/b.spl"),
            None,
            None,
            Some("/m/c.spl"),
            Some("/m/b.spl"),
            Some("/m/b.spl"),
            Some("/m/b.spl"),
            Some("/m/b.spl"),
        ] {
            if let Some(owner) = owner {
                items.push(marker(owner));
            }
            items.push(source.next().expect("statement"));
        }
        assert!(super::wrap_module_statements_into_main(&mut items));
        let functions: Vec<_> = items
            .iter()
            .filter_map(|item| match item {
                N::Function(f) => Some(f),
                _ => None,
            })
            .collect();
        let owner_of = |f: &simple_parser::ast::FunctionDef| {
            f.attributes
                .iter()
                .find_map(|a| a.name.strip_prefix("__simple_flatten_module_owner__=").map(str::to_string))
        };
        // b: `print 1; print 2` (global between them keeps the run),
        // c: `print 4`, b: `print 5`, then two escaping statements (`if .. return 6`,
        // `mk()?`) stay in main, then b: `print 7`; then `main`.
        let shape: Vec<_> = functions.iter().map(|f| (owner_of(f), f.body.statements.len())).collect();
        assert_eq!(
            shape,
            vec![
                (Some("/m/b.spl".to_string()), 3),
                (Some("/m/c.spl".to_string()), 2),
                (Some("/m/b.spl".to_string()), 2),
                (Some("/m/b.spl".to_string()), 2),
                (None, 10),
            ]
        );
        for carrier in &functions[..functions.len() - 1] {
            assert!(
                carrier.name.ends_with('$'),
                "carrier `{}` must use a non-user-declarable suffix",
                carrier.name
            );
            assert_eq!(carrier.visibility, Visibility::Public);
        }
        let main = functions.last().expect("main");
        assert_eq!(main.name, "main");
        let main_shape: Vec<_> = main
            .body
            .statements
            .iter()
            .map(|stmt| match simple_compiler::interpreter::flatten_statement_owner_marker(stmt) {
                Some(owner) => format!("@{owner}"),
                None => match stmt {
                    N::Expression(Expr::Call { callee, args }) if args.is_empty() => match callee.as_ref() {
                        Expr::Identifier(name) => name.clone(),
                        _ => "<stmt>".to_string(),
                    },
                    N::If(_) => "<if-return>".to_string(),
                    _ => "<stmt>".to_string(),
                },
            })
            .collect();
        assert_eq!(
            main_shape,
            vec![
                functions[0].name.clone(),
                "<stmt>".to_string(),
                functions[1].name.clone(),
                functions[2].name.clone(),
                "@/m/b.spl".to_string(),
                "<if-return>".to_string(),
                "@/m/b.spl".to_string(),
                "<stmt>".to_string(),
                functions[3].name.clone(),
                "<stmt>".to_string(),
            ]
        );
        assert_ne!(functions[0].name, functions[2].name);
        assert_ne!(functions[2].name, functions[3].name);
    }

    /// jit_script_entry_refused_by_statement_owner_marker_2026-12-16:
    /// a statement-owner marker (`__simple_flatten_statement_owner__=<owner>`)
    /// is lowering metadata for the statement that follows, not a global
    /// binding. Counting it in `synthesize_script_main`'s `seen_statement`
    /// loop refused every main-less script whose closure held two or more
    /// imported top-level statements. Real global bindings after a statement
    /// still refuse.
    #[test]
    fn script_main_admits_multiple_imported_statements_with_owner_markers() {
        use simple_parser::ast::{ConstStmt, Expr, Node as N, Visibility};
        let marker = |owner: &str| {
            N::Const(ConstStmt {
                span: simple_parser::token::Span::new(0, 0, 0, 0),
                name: format!("__simple_flatten_statement_owner__={owner}"),
                ty: None,
                value: Expr::Nil,
                visibility: Visibility::Private,
                attributes: vec![],
            })
        };
        let parsed = simple_parser::Parser::new("val g = 1\nprint 1\nprint 2\nprint 3\nprint 4\n")
            .parse()
            .expect("parse");
        let mut source = parsed.items.into_iter();
        let mut items = Vec::new();
        // Global first, then three imported statements from two owners, then an entry statement.
        items.push(source.next().expect("global"));
        for owner in [Some("/m/b.spl"), Some("/m/b.spl"), Some("/m/c.spl"), None] {
            if let Some(owner) = owner {
                items.push(marker(owner));
            }
            items.push(source.next().expect("statement"));
        }
        assert!(
            super::synthesize_script_main(&mut items),
            "statement-owner markers must not trip seen_statement global-binding refusal"
        );
        let functions: Vec<_> = items
            .iter()
            .filter_map(|item| match item {
                N::Function(f) => Some(f),
                _ => None,
            })
            .collect();
        assert_eq!(functions.len(), 3, "two owner carriers + main");
        let main = functions.last().expect("main");
        assert_eq!(main.name, "main");
        // call(b_carrier), call(c_carrier), entry `print 4`, `0` tail
        assert_eq!(main.body.statements.len(), 4);
        assert_eq!(functions[0].body.statements.len(), 3); // 2 statements + `0` tail
        assert_eq!(functions[1].body.statements.len(), 2); // 1 statement + `0` tail

        // A real global binding after an imported statement must still refuse.
        let parsed_bad = simple_parser::Parser::new("print 1\nval late = 2\nprint 2\n")
            .parse()
            .expect("parse");
        let mut bad_source = parsed_bad.items.into_iter();
        let mut bad_items = vec![
            marker("/m/b.spl"),
            bad_source.next().expect("stmt1"),
            bad_source.next().expect("late global"),
            bad_source.next().expect("stmt2"),
        ];
        assert!(
            !super::synthesize_script_main(&mut bad_items),
            "a real binding after a statement must still refuse script main synthesis"
        );
    }

    #[test]
    fn script_main_runs_multi_statement_imported_module_on_strict_jit_lane() {
        let dir = tempfile::tempdir().expect("tempdir");
        let side = dir.path().join("side.txt").display().to_string().replace('\\', "/");
        let ext = "extern fn rt_file_append_text(path: text, content: text) -> bool\n";
        std::fs::write(dir.path().join("a.spl"), "val X: i64 = 1000\n").unwrap();
        std::fs::write(
            dir.path().join("b.spl"),
            format!(
                "{ext}val X: i64 = 2000\nvar seen: i64 = 0\n\
                 rt_file_append_text(\"{side}\", \"B1 {{X}}\\n\")\n\
                 seen = seen + X\n\
                 if seen == X:\n    rt_file_append_text(\"{side}\", \"B2 {{X}} {{seen}}\\n\")\n\
                 fn b_value() -> i64:\n    X\n"
            ),
        )
        .unwrap();
        let entry = dir.path().join("main.spl");
        std::fs::write(
            &entry,
            format!(
                "use a.{{X}}\nuse b.{{b_value}}\n{ext}\
                 rt_file_append_text(\"{side}\", \"E {{X}} {{b_value()}}\\n\")\n"
            ),
        )
        .unwrap();
        let core = super::ExecCore::new();
        if !core.execution_mode.is_jit() {
            return; // SIMPLE_EXECUTION_MODE overrides the lane under test
        }
        let _env = jit_env_lock();
        let _strict = ScopedEnvVar::set("SIMPLE_JIT_STRICT", "1");
        let result = core.run_file_with_args(&entry, vec![]);
        assert_eq!(result, Ok(0), "strict JIT run must admit multi-statement imported module");
        let written = std::fs::read_to_string(dir.path().join("side.txt")).expect("side-effect file");
        assert_eq!(written, "B1 2000\nB2 2000 2000\nE 1000 2000\n");
    }

    #[test]
    fn carrier_split_preserves_collision_free_names_return_and_try_on_strict_jit() {
        let core = super::ExecCore::new();
        if !core.execution_mode.is_jit() {
            return;
        }
        let _env = jit_env_lock();
        let _strict = ScopedEnvVar::set("SIMPLE_JIT_STRICT", "1");
        let ext = "extern fn rt_file_append_text(path: text, content: text) -> bool\n";

        // 1. User function named `toplevel_statements_0` in multiple modules must not collide.
        {
            let dir = tempfile::tempdir().expect("tempdir");
            let side = dir.path().join("coll.txt").display().to_string().replace('\\', "/");
            std::fs::write(
                dir.path().join("b.spl"),
                format!(
                    "{ext}val X: i64 = 2000\n\
                     rt_file_append_text(\"{side}\", \"B {{X}}\\n\")\n\
                     fn toplevel_statements_0() -> i64:\n    rt_file_append_text(\"{side}\", \"USERFN\\n\")\n    77\n\
                     fn b_t() -> i64:\n    toplevel_statements_0()\n"
                ),
            )
            .unwrap();
            std::fs::write(
                dir.path().join("d.spl"),
                "fn toplevel_statements_0() -> i64:\n    88\nfn d_t() -> i64:\n    toplevel_statements_0()\n",
            )
            .unwrap();
            let entry = dir.path().join("main.spl");
            std::fs::write(
                &entry,
                format!("use b.{{b_t}}\nuse d.{{d_t}}\n{ext}rt_file_append_text(\"{side}\", \"E {{b_t()}} {{d_t()}}\\n\")\n"),
            )
            .unwrap();
            assert_eq!(core.run_file_with_args(&entry, vec![]), Ok(0));
            let written = std::fs::read_to_string(dir.path().join("coll.txt")).unwrap();
            assert_eq!(written, "B 2000\nUSERFN\nE 77 88\n");
        }

        // 2. Nested `return` inside an imported top-level `if` or loop exits `main` with that code.
        {
            let dir = tempfile::tempdir().expect("tempdir");
            let side = dir.path().join("ret.txt").display().to_string().replace('\\', "/");
            std::fs::write(dir.path().join("a.spl"), "val X: i64 = 1000\n").unwrap();
            std::fs::write(
                dir.path().join("b.spl"),
                format!(
                    "{ext}val X: i64 = 2000\n\
                     if X > 1:\n    rt_file_append_text(\"{side}\", \"B if {{X}}\\n\")\n    return 7\n\
                     fn b_x() -> i64:\n    X\n"
                ),
            )
            .unwrap();
            let entry = dir.path().join("main.spl");
            std::fs::write(
                &entry,
                format!("use a.{{X}}\nuse b.{{b_x}}\n{ext}rt_file_append_text(\"{side}\", \"E {{X}} {{b_x()}}\\n\")\n"),
            )
            .unwrap();
            assert_eq!(core.run_file_with_args(&entry, vec![]), Ok(7));
            let written = std::fs::read_to_string(dir.path().join("ret.txt")).unwrap();
            assert_eq!(written, "B if 2000\n");
        }
        {
            let dir = tempfile::tempdir().expect("tempdir");
            let side = dir.path().join("retloop.txt").display().to_string().replace('\\', "/");
            std::fs::write(dir.path().join("a.spl"), "val X: i64 = 1000\n").unwrap();
            std::fs::write(
                dir.path().join("b.spl"),
                format!(
                    "{ext}val X: i64 = 2000\n\
                     for i in 0..3:\n    while i == 1:\n        rt_file_append_text(\"{side}\", \"B {{i}} {{X}}\\n\")\n        return 9\n\
                     fn b_x() -> i64:\n    X\n"
                ),
            )
            .unwrap();
            let entry = dir.path().join("main.spl");
            std::fs::write(
                &entry,
                format!("use a.{{X}}\nuse b.{{b_x}}\n{ext}rt_file_append_text(\"{side}\", \"E {{X}} {{b_x()}}\\n\")\n"),
            )
            .unwrap();
            assert_eq!(core.run_file_with_args(&entry, vec![]), Ok(9));
            let written = std::fs::read_to_string(dir.path().join("retloop.txt")).unwrap();
            assert_eq!(written, "B 1 2000\n");
        }

        // 3. Top-level `?` in an imported module aborts before the entry runs.
        {
            let dir = tempfile::tempdir().expect("tempdir");
            let side = dir.path().join("qerr.txt").display().to_string().replace('\\', "/");
            std::fs::write(dir.path().join("a.spl"), "val X: i64 = 1000\n").unwrap();
            std::fs::write(
                dir.path().join("b.spl"),
                "val X: i64 = 2000\nfn mk() -> Result<i64, text>:\n    Err(\"bad\")\nmk()?\nfn b_x() -> i64:\n    X\n",
            )
            .unwrap();
            let entry = dir.path().join("main.spl");
            std::fs::write(
                &entry,
                format!("use a.{{X}}\nuse b.{{b_x}}\n{ext}rt_file_append_text(\"{side}\", \"E {{X}} {{b_x()}}\\n\")\n"),
            )
            .unwrap();
            let rc = core.run_file_with_args(&entry, vec![]);
            assert_ne!(rc, Ok(0), "imported top-level `?` error must abort main");
            assert!(!dir.path().join("qerr.txt").exists(), "entry must not run after `?` error");
        }

        // 4. Imported top-level `if` body constructs module structs, calls module fns,
        // and captures module globals in a lambda without leaking entry bindings.
        {
            let dir = tempfile::tempdir().expect("tempdir");
            let side = dir.path().join("fnlam.txt").display().to_string().replace('\\', "/");
            std::fs::write(
                dir.path().join("a.spl"),
                "val X: i64 = 1000\nstruct P:\n    v: i64\nfn f() -> i64:\n    1\nfn a_p() -> i64:\n    P(v: 10).v\n",
            )
            .unwrap();
            std::fs::write(
                dir.path().join("b.spl"),
                "val X: i64 = 2000\nstruct P:\n    v: i64\nfn f() -> i64:\n    2\n\
                 var got: text = \"\"\n\
                 if X > 1:\n    val p = P(v: 20)\n    val g = \\k: k + X\n    got = \"f={f()} p={p.v} g={g(1)} X={X}\"\n\
                 fn b_got() -> text:\n    got\n",
            )
            .unwrap();
            let entry = dir.path().join("main.spl");
            std::fs::write(
                &entry,
                format!(
                    "use a.{{X, f, P, a_p}}\nuse b.{{b_got}}\n{ext}\
                     rt_file_append_text(\"{side}\", \"B {{b_got()}}\\n\")\n\
                     rt_file_append_text(\"{side}\", \"E X={{X}} f={{f()}} a_p={{a_p()}} p={{P(v: 3).v}}\\n\")\n"
                ),
            )
            .unwrap();
            assert_eq!(core.run_file_with_args(&entry, vec![]), Ok(0));
            let jit_written = std::fs::read_to_string(dir.path().join("fnlam.txt")).unwrap();
            std::fs::remove_file(dir.path().join("fnlam.txt")).unwrap();
            assert_eq!(core.run_file_interpreted_with_args(&entry, vec![]), Ok(0));
            let interp_written = std::fs::read_to_string(dir.path().join("fnlam.txt")).unwrap();
            assert_eq!(jit_written, interp_written);
            assert_eq!(
                jit_written,
                "B f=2 p=20 g=2001 X=2000\nE X=1000 f=1 a_p=10 p=3\n"
            );
        }
    }

    #[test]
    fn multi_module_imported_statements_split_into_linear_helpers_and_execute_in_order() {
        use simple_parser::ast::{ConstStmt, Expr, Node as N, Visibility};
        const N_MODS: usize = 40;
        const STMTS_PER_MOD: usize = 8;

        // 1. AST synthesis check: N imported modules x 8 statements -> N helpers + linear main.
        let mut items = Vec::new();
        let mut expected_owners = Vec::new();
        for m in 0..N_MODS {
            let owner = format!("/pkg/m{m}.spl");
            expected_owners.push(owner.clone());
            let body_src = (0..STMTS_PER_MOD)
                .map(|s| format!("print {s}"))
                .collect::<Vec<_>>()
                .join("\n");
            let parsed = simple_parser::Parser::new(&body_src).parse().expect("parse");
            for stmt in parsed.items {
                items.push(N::Const(ConstStmt {
                    span: simple_parser::token::Span::new(0, 0, 0, 0),
                    name: format!("__simple_flatten_statement_owner__={owner}"),
                    ty: None,
                    value: Expr::Nil,
                    visibility: Visibility::Private,
                    attributes: vec![],
                }));
                items.push(stmt);
            }
        }
        items.push(
            simple_parser::Parser::new("print 999\n")
                .parse()
                .unwrap()
                .items
                .into_iter()
                .next()
                .unwrap(),
        );
        assert!(super::synthesize_script_main(&mut items));
        let functions: Vec<_> = items
            .iter()
            .filter_map(|item| match item {
                N::Function(f) => Some(f),
                _ => None,
            })
            .collect();
        assert_eq!(functions.len(), N_MODS + 1);
        let main = functions.last().expect("main");
        assert_eq!(main.name, "main");
        // N helper calls + 1 entry statement + `0` tail (not N * STMTS_PER_MOD).
        assert_eq!(main.body.statements.len(), N_MODS + 2);
        for (m, carrier) in functions[..N_MODS].iter().enumerate() {
            assert_eq!(carrier.body.statements.len(), STMTS_PER_MOD + 1);
            let owner = carrier
                .attributes
                .iter()
                .find_map(|a| a.name.strip_prefix("__simple_flatten_module_owner__="));
            assert_eq!(owner, Some(expected_owners[m].as_str()));
        }

        // 2. End-to-end strict JIT execution across 40 modules x 8 top-level statements
        //    on both the spec-entry lane (per-module val/var + 8 statements) and script-entry lane.
        let core = super::ExecCore::new();
        if !core.execution_mode.is_jit() {
            return;
        }
        let _env = jit_env_lock();
        let _strict = ScopedEnvVar::set("SIMPLE_JIT_STRICT", "1");
        {
            let _spec_entry = ScopedEnvVar::set("SIMPLE_JIT_SPEC_ENTRY", "1");
            let dir = tempfile::tempdir().expect("tempdir");
            let side = dir.path().join("spec_order.txt").display().to_string().replace('\\', "/");
            let ext = "extern fn rt_file_append_text(path: text, content: text) -> bool\n";
            let mut uses = String::new();
            let mut expected_log = String::new();
            for m in 0..N_MODS {
                let val_x = 1000 + m;
                let mut mod_src = format!("{ext}val X: i64 = {val_x}\nvar acc_{m}: i64 = 0\n");
                for s in 0..STMTS_PER_MOD {
                    if s % 2 == 0 {
                        mod_src.push_str(&format!("acc_{m} = acc_{m} + 1\n"));
                    } else {
                        mod_src.push_str(&format!("rt_file_append_text(\"{side}\", \"M{m}:{{X}}:{{acc_{m}}}\\n\")\n"));
                        expected_log.push_str(&format!("M{m}:{val_x}:{}\n", (s + 1) / 2));
                    }
                }
                mod_src.push_str(&format!("fn get_{m}() -> i64:\n    acc_{m}\n"));
                std::fs::write(dir.path().join(format!("m{m}.spl")), mod_src).unwrap();
                uses.push_str(&format!("use m{m}.{{get_{m}}}\n"));
            }
            let entry = dir.path().join("spec_main.spl");
            std::fs::write(
                &entry,
                format!(
                    "{uses}{ext}val X: i64 = 42\n\
                     fn describe(name: text, body: fn()):\n    body()\n\
                     fn it(name: text, body: fn()):\n    body()\n\
                     describe \"suite\":\n    it \"runs\":\n        rt_file_append_text(\"{side}\", \"SPEC:{{X}}:{{get_0()}}:{{get_39()}}\\n\")\n"
                ),
            )
            .unwrap();
            expected_log.push_str("SPEC:42:4:4\n");
            assert_eq!(core.run_file_with_args(&entry, vec![]), Ok(0));
            let written = std::fs::read_to_string(dir.path().join("spec_order.txt")).expect("spec_order.txt");
            assert_eq!(written, expected_log);
        }
        {
            let dir = tempfile::tempdir().expect("tempdir");
            let side = dir.path().join("script_order.txt").display().to_string().replace('\\', "/");
            let ext = "extern fn rt_file_append_text(path: text, content: text) -> bool\n";
            let mut uses = String::new();
            let mut expected_log = String::new();
            for m in 0..N_MODS {
                let mut mod_src = ext.to_string();
                mod_src.push_str(&format!("fn id_{m}() -> i64:\n    {m}\n"));
                for s in 0..STMTS_PER_MOD {
                    mod_src.push_str(&format!("rt_file_append_text(\"{side}\", \"S{m}:{s}:{{id_{m}()}}\\n\")\n"));
                    expected_log.push_str(&format!("S{m}:{s}:{m}\n"));
                }
                std::fs::write(dir.path().join(format!("s{m}.spl")), mod_src).unwrap();
                uses.push_str(&format!("use s{m}.{{id_{m}}}\n"));
            }
            let entry = dir.path().join("script_main.spl");
            std::fs::write(
                &entry,
                format!("{uses}{ext}rt_file_append_text(\"{side}\", \"ENTRY:{{id_0()}}:{{id_39()}}\\n\")\n"),
            )
            .unwrap();
            expected_log.push_str("ENTRY:0:39\n");
            assert_eq!(core.run_file_with_args(&entry, vec![]), Ok(0));
            let written = std::fs::read_to_string(dir.path().join("script_order.txt")).expect("script_order.txt");
            assert_eq!(written, expected_log);
        }
    }

    /// jit_error_paths_diverge_from_interpreter_2026-12-03, side observation:
    /// a main-less script with a failed module-level `assert` ran twice and
    /// exited 101. The module-level `assert` raised a Rust panic instead of an
    /// error, and the JIT lane's panic arm re-ran the already started program
    /// on the interpreter. Red before the fix: the second run's panic escaped
    /// `run_file_with_args` and the side-effect file held two lines.
    #[test]
    fn no_main_failed_assert_runs_once_and_is_an_error() {
        let dir = tempfile::tempdir().expect("tempdir");
        let side = dir.path().join("side.txt");
        let entry = dir.path().join("noman_assert.spl");
        std::fs::write(
            &entry,
            format!(
                "extern fn rt_file_append_text(path: text, content: text) -> bool\n\
                 val ok = rt_file_append_text(\"{}\", \"A\\n\")\n\
                 print \"start\"\n\
                 assert 1 == 2\n\
                 print \"end\"\n",
                side.display().to_string().replace('\\', "/")
            ),
        )
        .unwrap();
        let core = super::ExecCore::new();
        let _env = jit_env_lock();
        // Pin this in-process test to the `jit-bail:no-main-fn` interpreter arm:
        // under default-on script entry, the JIT contract check terminates the
        // process via `std::process::exit(1)` (covered out-of-process by
        // `driver/tests/jit_script_entry_default.rs`).
        let _script_entry = ScopedEnvVar::set("SIMPLE_JIT_SCRIPT_ENTRY", "0");
        for lane in ["default", "interpreted"] {
            if lane == "default" && !core.execution_mode.is_jit() {
                continue; // SIMPLE_EXECUTION_MODE overrides the lane under test
            }
            let result = if lane == "default" {
                core.run_file_with_args(&entry, vec![])
            } else {
                core.run_file_interpreted_with_args(&entry, vec![])
            };
            let err = result.expect_err("a failed assert must fail the run");
            assert!(
                err.contains("assertion failed: condition evaluated to false"),
                "{lane}: unexpected error: {err}"
            );
            let written = std::fs::read_to_string(&side).expect("side-effect file");
            assert_eq!(written.lines().count(), 1, "{lane}: program ran more than once: {written:?}");
            std::fs::remove_file(&side).unwrap();
        }
    }

    /// A panic raised after the program started must reach the caller: the
    /// interpreter fallback is only for a JIT attempt that ran none of it.
    #[test]
    fn jit_attempt_panic_after_program_start_is_not_recoverable() {
        let escaped = std::panic::catch_unwind(|| {
            super::guarded_jit_attempt(|| {
                super::mark_program_started();
                panic!("after start");
            })
        });
        let payload = escaped.expect_err("a panic after program start must propagate");
        assert_eq!(super::panic_payload_to_string(payload.as_ref()), "after start");

        let recovered = super::guarded_jit_attempt(|| -> i32 { panic!("before start") });
        let payload = recovered.expect_err("a panic before program start is returned for fallback");
        assert_eq!(super::panic_payload_to_string(payload.as_ref()), "before start");

        assert_eq!(super::guarded_jit_attempt(|| 7).ok(), Some(7));
    }

    /// The JIT lane's no-main arm runs the module on the interpreter; the
    /// interpreter's `rt_cli_*` argv store must hold the supplied args there,
    /// as it does on the interpreted lane. Red before the fix: "0|".
    #[test]
    fn no_main_script_sees_cli_args_on_jit_lane() {
        let dir = tempfile::tempdir().expect("tempdir");
        let side = dir.path().join("side.txt");
        let entry = dir.path().join("noman_args.spl");
        std::fs::write(
            &entry,
            format!(
                "extern fn rt_file_append_text(path: text, content: text) -> bool\n\
                 extern fn rt_cli_arg_count() -> i64\n\
                 extern fn rt_cli_get_args() -> [text]\n\
                 val n = rt_cli_arg_count()\n\
                 val joined = rt_cli_get_args().join(\",\")\n\
                 val ok = rt_file_append_text(\"{}\", \"{{n}}|{{joined}}\")\n",
                side.display().to_string().replace('\\', "/")
            ),
        )
        .unwrap();
        let core = super::ExecCore::new();
        if !core.execution_mode.is_jit() {
            return; // SIMPLE_EXECUTION_MODE overrides the lane under test
        }
        let args = vec!["noman_args.spl".to_string(), "x".to_string(), "y".to_string()];
        let _env = jit_env_lock();
        let result = core.run_file_with_args(&entry, args);
        assert_eq!(result, Ok(0), "main-less script must run");
        let written = std::fs::read_to_string(&side).expect("side-effect file");
        assert_eq!(written, "3|noman_args.spl,x,y");
    }

    /// Serialises the tests that run the JIT lane against the one that sets
    /// `SIMPLE_JIT_STRICT`: under strict mode the no-main arm and the
    /// interpreter fallback refuse to run, so a concurrent setter flakes them.
    /// Every test that sets `SIMPLE_JIT_STRICT` or runs a fallback-capable
    /// JIT lane must hold this guard.
    pub(super) fn jit_env_lock() -> std::sync::MutexGuard<'static, ()> {
        static LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());
        LOCK.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    struct ScopedEnvVar {
        key: &'static str,
        previous: Option<std::ffi::OsString>,
    }

    impl ScopedEnvVar {
        fn set(key: &'static str, value: &str) -> Self {
            let previous = std::env::var_os(key);
            std::env::set_var(key, value);
            Self { key, previous }
        }
    }

    impl Drop for ScopedEnvVar {
        fn drop(&mut self) {
            match self.previous.take() {
                Some(value) => std::env::set_var(self.key, value),
                None => std::env::remove_var(self.key),
            }
        }
    }

    /// Every documented spelling must parse, and must parse to the lane its
    /// name promises. The `interpret`/`interpreter` pair is the one that
    /// actually caused a mismeasurement, so it is asserted explicitly.
    #[test]
    fn valid_modes_all_parse_to_their_named_lane() {
        assert_eq!(ExecutionMode::parse_str_checked("jit"), Ok(ExecutionMode::Jit));
        assert_eq!(
            ExecutionMode::parse_str_checked("interpret"),
            Ok(ExecutionMode::Interpret)
        );
        assert_eq!(
            ExecutionMode::parse_str_checked("interpreter"),
            Ok(ExecutionMode::Interpret)
        );
        assert_eq!(
            ExecutionMode::parse_str_checked("cranelift"),
            Ok(ExecutionMode::CraneliftJit)
        );
        assert_eq!(ExecutionMode::parse_str_checked("llvm"), Ok(ExecutionMode::LlvmJit));
        // interpret-optimized is an interpreter mode, not a JIT mode.
        assert_eq!(
            ExecutionMode::parse_str_checked("interpret-optimized"),
            Ok(ExecutionMode::Interpret)
        );
        assert_eq!(ExecutionMode::parse_str_checked("vhdl"), Ok(ExecutionMode::Jit));
        for w in ["wasm", "wasm32", "wasi", "wasm32-wasi"] {
            assert_eq!(ExecutionMode::parse_str_checked(w), Ok(ExecutionMode::Wasm));
        }
    }

    /// Every value advertised by VALID_MODES must actually parse, so the error
    /// message can never list a spelling the parser rejects.
    #[test]
    fn advertised_valid_modes_are_all_accepted() {
        for m in ExecutionMode::VALID_MODES {
            assert!(
                ExecutionMode::parse_str_checked(m).is_ok(),
                "VALID_MODES advertises {m:?} but the parser rejects it"
            );
        }
    }

    /// The regression itself: `interp` is a plausible abbreviation that is NOT
    /// a valid value, and it must be rejected rather than silently yielding the
    /// JIT. This exact typo produced a published "interpreter" measurement that
    /// was really a JIT run on 2026-08-21.
    #[test]
    fn unknown_mode_is_rejected_not_silently_jit() {
        let err = ExecutionMode::parse_str_checked("interp")
            .expect_err("`interp` must be rejected, not silently mapped to JIT");
        assert!(err.contains("interp"), "error must name the bad value: {err}");
        assert!(
            err.contains("interpret"),
            "error must list the valid values so the typo is fixable: {err}"
        );
    }

    /// The pure-Simple CLI keeps its own list of recognised modes in
    /// src/app/cli/_CliMain/args_and_os_commands.spl. If this parser rejects a
    /// mode that lane accepts, a documented workflow dies at exit code 2, so
    /// every mode named in the Simple CLI's warning text must parse here.
    #[test]
    fn accepts_every_mode_the_pure_simple_cli_recognises() {
        for m in [
            "interpret",
            "interpreter",
            "interpret-optimized",
            "jit",
            "cranelift",
            "llvm",
            "vhdl",
        ] {
            assert!(
                ExecutionMode::parse_str_checked(m).is_ok(),
                "pure-Simple CLI accepts {m:?} but this parser rejects it"
            );
        }
    }

    /// Neither an empty value nor arbitrary junk may select a lane.
    #[test]
    fn empty_and_junk_modes_are_rejected() {
        assert!(ExecutionMode::parse_str_checked("").is_err());
        assert!(
            ExecutionMode::parse_str_checked("JIT").is_err(),
            "match is case-sensitive"
        );
        assert!(ExecutionMode::parse_str_checked("native").is_err());
    }
}

#[cfg(test)]
mod jit_top_level_statement_tests {
    use super::ExecCore;

    fn skipped(src: &str) -> usize {
        let mut parser = simple_parser::Parser::new(src);
        let module = parser.parse().expect("parse fixture");
        ExecCore::jit_skipped_top_level_statements(&module.items)
    }

    /// A file with `fn main` used to run only `main` under the JIT, silently
    /// dropping module-level statements before/after the `main()` call.
    #[test]
    fn statements_around_main_call_force_interpreter_fallback() {
        let src = "print \"before\"\nfn main():\n    print \"in main\"\nmain()\nprint \"after\"\n";
        assert_eq!(skipped(src), 2);
    }

    /// The per-module JIT links a Simple function imported from another
    /// module: the loader flattens the import into the same JIT module, so
    /// strict mode (no interpreter fallback) still runs it. Pins the evidence
    /// that the `unresolved external symbol 'fail'` refusal in
    /// doc/08_tracking/bug/seed_jit_spec_files_never_jit_2026-11-04.md was an
    /// interpreter-only builtin, not a cross-module link gap.
    #[test]
    fn imported_simple_function_links_under_strict_jit() {
        let dir = tempfile::tempdir().expect("tempdir");
        std::fs::write(dir.path().join("modb.spl"), "pub fn helper(x: i64) -> i64:\n    x + 41\n").unwrap();
        let entry = dir.path().join("main.spl");
        std::fs::write(&entry, "use modb.{helper}\n\nfn main() -> i64:\n    helper(1)\n").unwrap();
        let rc = {
            let _env = super::execution_mode_validation_tests::jit_env_lock();
            std::env::set_var("SIMPLE_JIT_STRICT", "1");
            let rc = ExecCore::new().run_file_jit(&entry);
            std::env::remove_var("SIMPLE_JIT_STRICT");
            rc
        };
        assert_eq!(rc, Ok(42), "imported helper must run on the JIT");
    }

    /// A docstring above a `pub fn` is a bare string-literal statement; it must
    /// not demote the entry module to the interpreter.
    #[test]
    fn docstring_above_fn_is_not_a_skipped_statement() {
        let src = "\"\"\"helper doc\"\"\"\npub fn helper():\n    print \"x\"\n\"one-line doc\"\nfn main():\n    helper()\n";
        assert_eq!(skipped(src), 0);
    }

    /// Expressions with side effects stay counted.
    #[test]
    fn top_level_call_expression_is_counted() {
        assert_eq!(skipped("fn f():\n    print \"x\"\nf()\nfn main():\n    f()\n"), 1);
    }

    #[test]
    fn interpolated_top_level_string_is_counted() {
        assert_eq!(skipped("fn f() -> i64:\n    1\n\"doc {f()}\"\nfn main():\n    f()\n"), 1);
    }

    #[test]
    fn bindings_and_bare_main_call_stay_on_jit() {
        let src = "val greeting = \"hi\"\nfn main():\n    print greeting\nmain()\n";
        assert_eq!(skipped(src), 0);
    }

    /// Entry whose `present` is interpreter-only (`.?` existence check is a
    /// `FallbackReason::TryOperator` under AotNative), so the hybrid transform
    /// routes `main`'s call to it through `rt_interp_call`.
    const INTERP_FALLBACK_ENTRY: &str =
        "fn present(v: i64?) -> i64:\n    if v.?:\n        7\n    else:\n        3\n\nfn main() -> i64:\n    present(1)\n";

    /// Reproducer for
    /// doc/08_tracking/bug/smf_standalone_interp_fallback_functions_unavailable_2026-06-14.md:
    /// a standalone SMF with an interp-routed function used to be refused at
    /// compile time (and, before that gate, died with `rt_interp_call:
    /// function not found`). The `.interp_snapshot` section now seeds the
    /// interpreter before `main`, so the routed call resolves and the exit
    /// code is the interpreter-computed 7.
    #[test]
    fn smf_with_interp_fallback_function_runs_through_embedded_snapshot() {
        let dir = tempfile::tempdir().expect("tempdir");
        let src = dir.path().join("fb.spl");
        let out = dir.path().join("fb.smf");
        std::fs::write(&src, INTERP_FALLBACK_ENTRY).unwrap();
        let core = ExecCore::new();
        core.compile_file(&src, &out)
            .expect("a file-backed SMF with an interp-only function must compile");
        let module = core.load_module(&out).expect("load");
        assert!(module.interp_snapshot.is_some(), "SMF must carry .interp_snapshot");
        assert_eq!(core.run_smf_with_args(&out, vec![]), Ok(7));
    }

    /// Prevention, general shape: the snapshot travels WITH the artifact. With
    /// the pinned entry source deleted (artifact moved to another box), the
    /// embedded text is materialised and the routed call still resolves; and a
    /// module whose every function compiled natively carries no section at all.
    #[test]
    fn smf_interp_snapshot_survives_source_removal_and_is_absent_without_fallback() {
        let dir = tempfile::tempdir().expect("tempdir");
        let src = dir.path().join("fb.spl");
        let out = dir.path().join("fb.smf");
        std::fs::write(&src, INTERP_FALLBACK_ENTRY).unwrap();
        let core = ExecCore::new();
        core.compile_file(&src, &out).expect("compile");
        std::fs::remove_file(&src).expect("remove pinned entry");
        assert_eq!(core.run_smf_with_args(&out, vec![]), Ok(7));

        let plain_src = dir.path().join("plain.spl");
        let plain_out = dir.path().join("plain.smf");
        std::fs::write(&plain_src, "fn main() -> i64:\n    5\n").unwrap();
        core.compile_file(&plain_src, &plain_out).expect("compile");
        let module = core.load_module(&plain_out).expect("load");
        assert!(module.interp_snapshot.is_none(), "natively compiled SMF must not carry a snapshot");
        assert_eq!(core.run_smf_with_args(&plain_out, vec![]), Ok(5));
    }

    #[test]
    fn block_local_enum_statics_demote_jit_to_interpreter() {
        let dir = tempfile::tempdir().expect("tempdir");
        let entry = dir.path().join("main.spl");
        std::fs::write(
            &entry,
            "\
enum Opt:
    Yes
    No
    static fn make() -> i64:
        7000

fn local() -> i64:
    enum Opt:
        Yes
        No
        static fn c() -> i64:
            1
        static fn make() -> i64:
            Opt.c() + 10
    var r = Opt.make()
    if true:
        enum Opt:
            A
            B
            static fn c() -> i64:
                2
            static fn make() -> i64:
                Opt.c() + 20
        r = r * 100 + Opt.make()
    r * 100 + Opt.make()

fn main() -> i64:
    local()
",
        )
        .unwrap();
        let rc = {
            let _env = super::execution_mode_validation_tests::jit_env_lock();
            let mut core = ExecCore::new();
            core.set_execution_mode(super::ExecutionMode::Jit);
            core.run_file_with_args(&entry, vec![])
        };
        assert_eq!(rc, Ok(112211), "block-local enum statics must return 112211 instead of 70707000");
    }

    #[test]
    fn jit_struct_patterns_enforce_same_name_class_owner_identity() {
        let dir = tempfile::tempdir().expect("tempdir");
        std::fs::write(
            dir.path().join("qa.spl"),
            "\
pub class P:
    x: i64

pub fn qa_make() -> P:
    P(x: 3)

pub fn qa_any(p: any) -> i64:
    match p:
        case P { x }:
            x
        case _:
            9
",
        )
        .unwrap();
        std::fs::write(
            dir.path().join("qb.spl"),
            "\
pub class P:
    x: i64

pub fn qb_make() -> P:
    P(x: 5)
",
        )
        .unwrap();
        let alias_entry = dir.path().join("alias_main.spl");
        std::fs::write(
            &alias_entry,
            "\
use qa.{P, qa_make, qa_any}
use qb.{P as Q, qb_make}

fn mp(p: any) -> i64:
    match p:
        case P { x }:
            x
        case _:
            7

fn mq(p: any) -> i64:
    match p:
        case Q { x }:
            x
        case _:
            8

fn main() -> i64:
    mp(qa_make()) * 10000 + mp(qb_make()) * 1000 + mq(qa_make()) * 100 + mq(qb_make()) * 10 + qa_any(qb_make())
",
        )
        .unwrap();

        let noimport_entry = dir.path().join("noimport_main.spl");
        std::fs::write(
            &noimport_entry,
            "\
use qa.{qa_make}
use qb.{qb_make}

fn m_noi(p: any) -> i64:
    match p:
        case P { x }:
            x
        case _:
            4

fn main() -> i64:
    m_noi(qa_make()) * 10 + m_noi(qb_make())
",
        )
        .unwrap();

        let (rc_alias, rc_noimport) = {
            let _env = super::execution_mode_validation_tests::jit_env_lock();
            std::env::set_var("SIMPLE_JIT_STRICT", "1");
            let r1 = ExecCore::new().run_file_jit(&alias_entry);
            let r2 = ExecCore::new().run_file_jit(&noimport_entry);
            std::env::remove_var("SIMPLE_JIT_STRICT");
            (r1, r2)
        };
        assert_eq!(rc_alias, Ok(37859), "alias/owner match must accept own owner and reject foreign owner");
        assert_eq!(rc_noimport, Ok(44), "unimported colliding struct pattern must fail closed");
    }

    /// Bug: `simple_run_spec_with_own_main_exits_zero_2026-12-24`.
    /// A spec file that defines its own `fn main` runs on the JIT without
    /// synthesizing a `spec_entry`. Its `rt_bdd_*` results must still be
    /// forwarded to the shared BDD result table and fail closed on failing
    /// cases, while ordinary non-BDD programs keep their exit code and record
    /// no BDD results (even right after a failing spec in the same process).
    #[test]
    fn jit_spec_with_own_main_reports_bdd_results_and_preserves_ordinary_programs() {
        let core = ExecCore::new();
        if !core.execution_mode.is_jit() {
            return;
        }
        let _env = super::execution_mode_validation_tests::jit_env_lock();
        let dir = tempfile::tempdir().expect("tempdir");

        let failing_spec = dir.path().join("failing_own_main_spec.spl");
        std::fs::write(
            &failing_spec,
            "\
fn main() -> ():
    describe(\"own main failing\", fn() -> ():
        it(\"passes\", fn() -> ():
            expect(1).to_equal(1)
        )
        it(\"fails\", fn() -> ():
            expect(1).to_equal(2)
        )
    )
",
        )
        .unwrap();

        let passing_spec = dir.path().join("passing_own_main_spec.spl");
        std::fs::write(
            &passing_spec,
            "\
fn main() -> ():
    describe(\"own main passing\", fn() -> ():
        it(\"passes\", fn() -> ():
            expect(2).to_equal(2)
        )
    )
",
        )
        .unwrap();

        let explicit_exit_spec = dir.path().join("explicit_exit_own_main_spec.spl");
        std::fs::write(
            &explicit_exit_spec,
            "\
fn main() -> i64:
    describe(\"own main explicit exit\", fn() -> ():
        it(\"fails\", fn() -> ():
            expect(1).to_equal(2)
        )
    )
    7
",
        )
        .unwrap();

        let ordinary_zero = dir.path().join("ordinary_zero.spl");
        std::fs::write(&ordinary_zero, "fn main() -> i64:\n    0\n").unwrap();

        let ordinary_seven = dir.path().join("ordinary_seven.spl");
        std::fs::write(&ordinary_seven, "fn main() -> i64:\n    7\n").unwrap();

        // 1. Failing spec with own `fn main` exits 1 and populates get_test_results().
        let rc_fail = core.run_file_jit(&failing_spec);
        assert_eq!(rc_fail, Ok(1), "failing spec with own main must exit 1");
        let results_fail = simple_compiler::interpreter::get_test_results();
        assert_eq!(results_fail.len(), 2, "both examples must be recorded");
        assert_eq!(results_fail.iter().filter(|r| r.2 && !r.3).count(), 1);
        assert_eq!(results_fail.iter().filter(|r| !r.2 && !r.3).count(), 1);

        // 2. Same under SIMPLE_JIT_SPEC_ENTRY=1.
        std::env::set_var("SIMPLE_JIT_SPEC_ENTRY", "1");
        let rc_fail_opt = core.run_file_jit(&failing_spec);
        std::env::remove_var("SIMPLE_JIT_SPEC_ENTRY");
        assert_eq!(rc_fail_opt, Ok(1), "failing spec with own main under SIMPLE_JIT_SPEC_ENTRY=1 must exit 1");
        let results_fail_opt = simple_compiler::interpreter::get_test_results();
        assert_eq!(results_fail_opt.len(), 2);
        assert_eq!(results_fail_opt.iter().filter(|r| !r.2 && !r.3).count(), 1);

        // 3. Ordinary program right after a failing spec keeps exit 0 and has empty BDD results.
        let rc_ord0 = core.run_file_jit(&ordinary_zero);
        assert_eq!(rc_ord0, Ok(0));
        assert!(
            simple_compiler::interpreter::get_test_results().is_empty(),
            "ordinary program must not inherit prior BDD results"
        );

        // 4. Ordinary program with non-zero exit keeps its own exit code.
        let rc_ord7 = core.run_file_jit(&ordinary_seven);
        assert_eq!(rc_ord7, Ok(7));
        assert!(simple_compiler::interpreter::get_test_results().is_empty());

        // 5. Passing spec with own main exits 0 and records its passing example.
        let rc_pass = core.run_file_jit(&passing_spec);
        assert_eq!(rc_pass, Ok(0));
        let results_pass = simple_compiler::interpreter::get_test_results();
        assert_eq!(results_pass.len(), 1);
        assert!(results_pass[0].2 && !results_pass[0].3);

        // 6. Spec with own main returning an explicit non-zero exit preserves it
        //    while still recording the failed example.
        let rc_explicit = core.run_file_jit(&explicit_exit_spec);
        assert_eq!(rc_explicit, Ok(7), "explicit non-zero main exit code must be preserved");
        let results_explicit = simple_compiler::interpreter::get_test_results();
        assert_eq!(results_explicit.len(), 1);
        assert!(!results_explicit[0].2 && !results_explicit[0].3);
    }
}

/// Env-gated phase timer for the `run` JIT lane (`SIMPLE_RUN_PHASE_TRACE=1`).
///
/// Prints `[run-phase] <label> +<ms> (total <ms>)` to stderr after each phase
/// so startup cost can be attributed without an external profiler. Disabled it
/// costs one env lookup per run.
struct RunPhaseTrace {
    start: Option<std::time::Instant>,
    last: Option<std::time::Instant>,
    rss: bool,
}

impl RunPhaseTrace {
    fn from_env() -> Self {
        let now = std::env::var_os("SIMPLE_RUN_PHASE_TRACE")
            .is_some_and(|v| v != "0")
            .then(std::time::Instant::now);
        let rss = std::env::var_os("SIMPLE_PHASE_RSS").is_some_and(|v| v != "0");
        Self { start: now, last: now, rss }
    }

    fn mark(&mut self, label: &str) {
        if let (Some(start), Some(last)) = (self.start, self.last) {
            let now = std::time::Instant::now();
            if self.rss {
                let (rss_kib, hwm_kib) = Self::read_proc_rss_kib();
                eprintln!(
                    "[run-phase] {label} +{:.1}ms (total {:.1}ms) rss_kib={rss_kib} hwm_kib={hwm_kib}",
                    (now - last).as_secs_f64() * 1e3,
                    (now - start).as_secs_f64() * 1e3
                );
            } else {
                eprintln!(
                    "[run-phase] {label} +{:.1}ms (total {:.1}ms)",
                    (now - last).as_secs_f64() * 1e3,
                    (now - start).as_secs_f64() * 1e3
                );
            }
            self.last = Some(now);
        }
    }

    fn read_proc_rss_kib() -> (u64, u64) {
        #[cfg(target_os = "linux")]
        if let Ok(status) = std::fs::read_to_string("/proc/self/status") {
            let mut rss = 0u64;
            let mut hwm = 0u64;
            for line in status.lines() {
                if let Some(rest) = line.strip_prefix("VmRSS:") {
                    rss = rest.split_whitespace().next().and_then(|v| v.parse().ok()).unwrap_or(0);
                } else if let Some(rest) = line.strip_prefix("VmHWM:") {
                    hwm = rest.split_whitespace().next().and_then(|v| v.parse().ok()).unwrap_or(0);
                }
            }
            return (rss, hwm);
        }
        (0, 0)
    }
}

/// The entry file's own items, parsed alone. The probe lowering resolves its
/// imports through the module resolver for types, so only this file's bodies
/// are lowered, not every flattened import body.
fn entry_items_for_precheck(path: &Path) -> Option<Vec<simple_parser::ast::Node>> {
    let mut source = std::fs::read_to_string(path).ok()?;
    if source.contains('\r') {
        source = source.replace('\r', "");
    }
    let source = simple_compiler::pipeline::cfg_strip::strip_inactive_cfg_arch_globals(
        &source,
        simple_common::target::TargetArch::host(),
    );
    let mut module = simple_parser::Parser::new(&source).parse().ok()?;
    simple_compiler::pipeline::cfg_strip::strip_inactive_cfg_arch_fns_for_host(&mut module);
    Some(module.items)
}
