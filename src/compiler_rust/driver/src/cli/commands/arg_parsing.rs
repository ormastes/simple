//! Command-line argument parsing and filtering utilities

use std::env;

/// Fix mode flags for auto-fix behavior
#[derive(Debug, Clone, Default)]
pub struct FixFlags {
    /// Apply all safe-confidence fixes automatically
    pub fix: bool,
    /// Apply all fixes regardless of confidence
    pub fix_all: bool,
    /// Apply fixes for warnings only
    pub fix_warnings: bool,
    /// Apply fixes for errors only
    pub fix_errors: bool,
    /// Apply fixes for info/notes only
    pub fix_info: bool,
    /// Apply fix with specific ID prefix
    pub fix_id: Option<String>,
    /// Apply fixes for specific error code
    pub fix_code: Option<String>,
    /// Apply only the Nth fix (1-based)
    pub fix_nth: Option<usize>,
    /// Prompt for each fix interactively
    pub fix_interactive: bool,
    /// Show what would be fixed without applying
    pub fix_dry_run: bool,
}

impl FixFlags {
    pub fn parse(args: &[String]) -> Self {
        let mut flags = Self::default();
        let mut iter = args.iter().peekable();

        for arg in iter {
            match arg.as_str() {
                "--fix" => flags.fix = true,
                "--fix-all" => flags.fix_all = true,
                "--fix-warnings" => flags.fix_warnings = true,
                "--fix-errors" => flags.fix_errors = true,
                "--fix-info" => flags.fix_info = true,
                "--fix-interactive" => flags.fix_interactive = true,
                "--fix-dry-run" => flags.fix_dry_run = true,
                _ => {
                    if let Some(id) = arg.strip_prefix("--fix-id=") {
                        flags.fix_id = Some(id.to_string());
                    } else if let Some(code) = arg.strip_prefix("--fix-code=") {
                        flags.fix_code = Some(code.to_string());
                    } else if let Some(n) = arg.strip_prefix("--fix-nth=") {
                        flags.fix_nth = n.parse().ok();
                    }
                }
            }
        }

        flags
    }

    /// Whether any fix mode is active
    pub fn any_fix_mode(&self) -> bool {
        self.fix
            || self.fix_all
            || self.fix_warnings
            || self.fix_errors
            || self.fix_info
            || self.fix_id.is_some()
            || self.fix_code.is_some()
            || self.fix_nth.is_some()
            || self.fix_interactive
    }
}

/// Parse global flags from command-line arguments
pub struct GlobalFlags {
    pub gc_log: bool,
    pub gc_off: bool,
    pub use_notui: bool,
    pub macro_trace: bool,
    pub debug_mode: bool,
    pub fix_flags: FixFlags,
}

impl GlobalFlags {
    pub fn parse(args: &[String]) -> Self {
        Self {
            gc_log: args.iter().any(|a| a == "--gc-log"),
            gc_off: args.iter().any(|a| a == "--gc=off" || a == "--gc=OFF"),
            use_notui: args.iter().any(|a| a == "--notui"),
            macro_trace: args.iter().any(|a| a == "--macro-trace"),
            debug_mode: args
                .iter()
                .enumerate()
                .any(|(i, a)| a == "--debug" && !subcommand_owns_debug(&args[..i])),
            fix_flags: FixFlags::parse(args),
        }
    }

    /// Apply global flags to the runtime environment
    pub fn apply(&self) {
        simple_compiler::set_debug_mode(self.debug_mode);
        if self.macro_trace {
            simple_compiler::set_macro_trace(true);
        }
    }
}

/// Parse and set language flag for i18n localization
pub fn parse_lang_flag(args: &[String]) {
    if let Some(lang_pos) = args.iter().position(|a| a == "--lang") {
        if let Some(lang) = args.get(lang_pos + 1) {
            env::set_var("SIMPLE_LANG", lang);
        }
    }
}

/// `native-build` and `compile` take `--debug` as "emit debug info for the
/// output"; after either subcommand it is theirs, not the driver's tracing switch.
fn subcommand_owns_debug(before: &[String]) -> bool {
    let mut i = 0;
    while i < before.len() {
        let arg = before[i].as_str();
        if !arg.starts_with('-') {
            return arg == "native-build" || arg == "compile";
        }
        i += if takes_value(arg) { 2 } else { 1 };
    }
    false
}

/// Driver flags whose next argument is their value, not a subcommand.
fn takes_value(arg: &str) -> bool {
    matches!(
        arg,
        "--time-limit"
            | "--memory-limit"
            | "--fd-limit"
            | "--thread-limit"
            | "--network-allow"
            | "--network-block"
            | "--read-only"
            | "--read-write"
            | "--lang"
    )
}

/// Sandbox restriction flags written in the single-argument `--opt=value` form.
fn is_sandbox_equals_flag(arg: &str) -> bool {
    matches!(
        arg.split_once('=').map(|(k, _)| k),
        Some(
            "--time-limit"
                | "--memory-limit"
                | "--fd-limit"
                | "--thread-limit"
                | "--network-allow"
                | "--network-block"
                | "--read-only"
                | "--read-write"
        )
    )
}

/// Filter out internal flags (GC, sandbox, etc.) from arguments
pub fn filter_internal_flags(args: &[String]) -> Vec<String> {
    // Arguments after `run <script>` belong to the user program, not to the
    // driver: stripping "internal" flags (--fix, --gc*, --debug, ...) there
    // silently drops legitimate CLI flags before user code ever sees them
    // (e.g. `simple run qualify_ignore/main.spl test --fix` lost --fix).
    if args.len() >= 2 && args[0] == "run" {
        return args.to_vec();
    }
    // lint/fix own their repair options; the driver must forward them to
    // the application parser while still consuming GC/sandbox options.
    let mut app_owns_fix_flags = false;
    let mut filtered_args = Vec::new();
    let mut skip_next = false;

    for arg in args.iter() {
        if skip_next {
            skip_next = false;
            continue;
        }

        // Single flags without values
        if arg.starts_with("--gc")
            || arg == "--notui"
            || arg == "--startup-metrics"
            || arg == "--macro-trace"
            || (arg == "--debug" && !subcommand_owns_debug(&filtered_args))
            || arg == "--sandbox"
            || arg == "--no-network"
            || is_sandbox_equals_flag(arg)
            || (!app_owns_fix_flags && (arg == "--fix"
            || arg == "--fix-all"
            || arg == "--fix-warnings"
            || arg == "--fix-errors"
            || arg == "--fix-info"
            || arg == "--fix-interactive"
            || arg == "--fix-dry-run"
            || arg.starts_with("--fix-id=")
            || arg.starts_with("--fix-code=")
            || arg.starts_with("--fix-nth=")))
        {
            continue;
        }

        // Flags that take a value - skip the next argument too
        if takes_value(arg) {
            skip_next = true;
            continue;
        }

        if filtered_args.is_empty() {
            app_owns_fix_flags = matches!(arg.as_str(), "fix" | "lint");
        }
        filtered_args.push(arg.clone());
    }

    filtered_args
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_global_flags_parsing() {
        let args = vec!["simple".to_string(), "--gc-log".to_string(), "--debug".to_string()];
        let flags = GlobalFlags::parse(&args);
        assert!(flags.gc_log);
        assert!(flags.debug_mode);
        assert!(!flags.gc_off);
    }

    #[test]
    fn test_filter_internal_flags_preserves_run_args() {
        let args = vec!["run".to_string(), "tool.spl".to_string(), "--fix".to_string(), "--gc-log".to_string()];
        let filtered = filter_internal_flags(&args);
        assert_eq!(filtered, args);
    }

    #[test]
    fn test_filter_internal_flags() {
        let args = vec![
            "test.spl".to_string(),
            "--gc-log".to_string(),
            "--time-limit".to_string(),
            "60".to_string(),
            "arg1".to_string(),
        ];
        let filtered = filter_internal_flags(&args);
        assert_eq!(filtered, vec!["test.spl", "arg1"]);
    }

    #[test]
    fn test_filter_preserves_delegated_repair_options() {
        for command in ["fix", "lint"] {
            let args: Vec<String> = [
                "--gc-log", "--time-limit", "30", command, "sample.spl", "--fix-all", "--fix-id=L001",
                "--fix-dry-run", "--gc-log", "--time-limit", "60",
            ].into_iter().map(String::from).collect();
            let expected: Vec<String> = [
                command, "sample.spl", "--fix-all", "--fix-id=L001", "--fix-dry-run",
            ].into_iter().map(String::from).collect();
            assert_eq!(filter_internal_flags(&args), expected);
        }
    }

    #[test]
    fn test_filter_still_consumes_driver_repair_options() {
        let args: Vec<String> = ["sample.spl", "--fix-all", "--fix-id=L001", "--fix-dry-run"]
            .into_iter().map(String::from).collect();
        assert_eq!(filter_internal_flags(&args), vec!["sample.spl"]);
    }

    #[test]
    fn test_filter_lang_flag() {
        let args = vec![
            "test.spl".to_string(),
            "--lang".to_string(),
            "ko".to_string(),
            "arg1".to_string(),
        ];
        let filtered = filter_internal_flags(&args);
        assert_eq!(filtered, vec!["test.spl", "arg1"]);
    }

    #[test]
    fn test_native_build_and_compile_own_debug_flag() {
        for cmd in ["native-build", "compile"] {
            let args: Vec<String> = [cmd, "hello.spl", "--debug", "--xray"]
                .iter()
                .map(|s| s.to_string())
                .collect();
            assert!(!GlobalFlags::parse(&args).debug_mode, "{cmd}: --debug must not enable interpreter tracing");
            assert_eq!(filter_internal_flags(&args), args, "{cmd}: --debug must reach the subcommand");
        }
        let global: Vec<String> = ["--debug", "native-build", "hello.spl"].iter().map(|s| s.to_string()).collect();
        assert!(GlobalFlags::parse(&global).debug_mode);
        let valued: Vec<String> = ["--lang", "ko", "native-build", "hello.spl", "--debug"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        assert!(!GlobalFlags::parse(&valued).debug_mode, "a flag value is not the subcommand");
        assert_eq!(filter_internal_flags(&valued), vec!["native-build", "hello.spl", "--debug"]);
    }

    #[test]
    fn test_filter_sandbox_equals_form_and_preserves_longer_names() {
        let args: Vec<String> = [
            "script.spl",
            "--time-limit=30",
            "--memory-limit=2G",
            "--fd-limit=64",
            "--thread-limit=4",
            "--network-allow=example.com",
            "--network-block=evil.com",
            "--read-only=/tmp",
            "--read-write=/var/tmp",
            "--memory-limit-bytes",
            "1048576",
            "--memory-limit-bytes=2097152",
            "user_arg",
        ]
        .into_iter()
        .map(String::from)
        .collect();
        assert_eq!(
            filter_internal_flags(&args),
            vec![
                "script.spl",
                "--memory-limit-bytes",
                "1048576",
                "--memory-limit-bytes=2097152",
                "user_arg",
            ]
        );
    }

    #[test]
    fn test_apply_resets_debug_mode_when_flag_absent() {
        simple_compiler::set_debug_mode(true);
        let args = vec!["simple".to_string(), "script.spl".to_string()];
        let flags = GlobalFlags::parse(&args);
        flags.apply();
        assert!(!simple_compiler::is_debug_mode());
    }
}

