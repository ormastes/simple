//! Sandboxing configuration for the Simple CLI.

use simple_runtime::SandboxConfig;
use std::path::PathBuf;
use std::time::Duration;

/// Parse memory size from string (supports K/KB, M/MB, G/GB suffixes)
pub fn parse_memory_size(s: &str) -> Result<u64, String> {
    let trimmed = s.trim();
    let upper = trimmed.to_ascii_uppercase();
    let (num_str, multiplier) = if let Some(num) = upper.strip_suffix("GB") {
        (num, 1024 * 1024 * 1024)
    } else if let Some(num) = upper.strip_suffix('G') {
        (num, 1024 * 1024 * 1024)
    } else if let Some(num) = upper.strip_suffix("MB") {
        (num, 1024 * 1024)
    } else if let Some(num) = upper.strip_suffix('M') {
        (num, 1024 * 1024)
    } else if let Some(num) = upper.strip_suffix("KB") {
        (num, 1024)
    } else if let Some(num) = upper.strip_suffix('K') {
        (num, 1024)
    } else {
        (upper.as_str(), 1)
    };

    num_str
        .trim()
        .parse::<u64>()
        .map(|n| n * multiplier)
        .map_err(|e| format!("invalid memory size '{}': {}", trimmed, e))
}

const SANDBOX_VALUE_FLAGS: &[&str] = &[
    "--time-limit",
    "--memory-limit",
    "--fd-limit",
    "--thread-limit",
    "--network-allow",
    "--network-block",
    "--read-only",
    "--read-write",
];

fn is_sandbox_flag(arg: &str) -> bool {
    if arg == "--sandbox" || arg == "--no-network" {
        return true;
    }
    SANDBOX_VALUE_FLAGS
        .iter()
        .any(|flag| arg == *flag || arg.strip_prefix(flag).is_some_and(|rest| rest.starts_with('=')))
}

fn split_sandbox_value_option<'a>(args: &'a [String], i: usize) -> Option<(&'a str, &'a str, usize)> {
    let arg = args[i].as_str();
    for &flag in SANDBOX_VALUE_FLAGS {
        if let Some(rest) = arg.strip_prefix(flag) {
            if let Some(val) = rest.strip_prefix('=') {
                return Some((flag, val, 1));
            }
            if rest.is_empty() && i + 1 < args.len() {
                return Some((flag, args[i + 1].as_str(), 2));
            }
        }
    }
    None
}

fn parse_csv_strings(raw: &str) -> Vec<String> {
    raw.split(',')
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .map(String::from)
        .collect()
}

fn parse_csv_paths(raw: &str) -> Vec<PathBuf> {
    raw.split(',')
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .collect()
}

/// Parse sandbox configuration from command-line arguments
pub fn parse_sandbox_config(args: &[String]) -> Option<SandboxConfig> {
    // Check if sandboxing is enabled at all (exact match or `--opt=value` only;
    // never match longer names like `--memory-limit-bytes`).
    let has_sandbox_flag = args.iter().any(|a| is_sandbox_flag(a));

    if !has_sandbox_flag {
        return None;
    }

    let mut config = SandboxConfig::new();

    // Parse resource limits (supports both `--opt value` and `--opt=value`)
    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();

        if arg == "--no-network" {
            config = config.with_no_network();
            i += 1;
            continue;
        }

        if let Some((flag, value, step)) = split_sandbox_value_option(args, i) {
            match flag {
                "--time-limit" => {
                    if let Ok(secs) = value.parse::<u64>() {
                        config = config.with_cpu_time(Duration::from_secs(secs));
                    }
                }
                "--memory-limit" => {
                    if let Ok(bytes) = parse_memory_size(value) {
                        config = config.with_memory(bytes);
                    }
                }
                "--fd-limit" => {
                    if let Ok(count) = value.parse::<u64>() {
                        config = config.with_file_descriptors(count);
                    }
                }
                "--thread-limit" => {
                    if let Ok(count) = value.parse::<u64>() {
                        config = config.with_threads(count);
                    }
                }
                "--network-allow" => {
                    config = config.with_network_allowlist(parse_csv_strings(value));
                }
                "--network-block" => {
                    config = config.with_network_blocklist(parse_csv_strings(value));
                }
                "--read-only" => {
                    config = config.with_read_paths(parse_csv_paths(value));
                }
                "--read-write" => {
                    let paths = parse_csv_paths(value);
                    // For --read-write, set both read and write paths to the same set
                    config = config.with_restricted_paths(paths.clone(), paths);
                }
                _ => {}
            }
            i += step;
        } else {
            i += 1;
        }
    }

    Some(config)
}

/// Apply sandbox configuration to the current process
pub fn apply_sandbox(config: &SandboxConfig) -> Result<(), String> {
    simple_runtime::apply_sandbox(config).map_err(|e| format!("Failed to apply sandbox: {}", e))
}

#[cfg(test)]
mod tests {
    use super::*;
    use simple_runtime::sandbox::{FilesystemMode, NetworkMode};

    fn s(items: &[&str]) -> Vec<String> {
        items.iter().map(|v| (*v).to_string()).collect()
    }

    #[test]
    fn equals_form_parses_all_restriction_values() {
        let cfg = parse_sandbox_config(&s(&[
            "script.spl",
            "--time-limit=30",
            "--memory-limit=2G",
            "--fd-limit=64",
            "--thread-limit=4",
            "--network-allow=example.com,api.example.com",
            "--read-only=/tmp,/usr/lib",
        ]))
        .expect("equals-form restriction options must produce a SandboxConfig");

        assert_eq!(cfg.limits.cpu_time, Some(Duration::from_secs(30)));
        assert_eq!(cfg.limits.memory, Some(2 * 1024 * 1024 * 1024));
        assert_eq!(cfg.limits.file_descriptors, Some(64));
        assert_eq!(cfg.limits.threads, Some(4));
        assert_eq!(cfg.network.mode, NetworkMode::AllowList);
        assert!(cfg.network.allowed_domains.contains("example.com"));
        assert!(cfg.network.allowed_domains.contains("api.example.com"));
        assert_eq!(cfg.filesystem.mode, FilesystemMode::ReadOnly);
        assert!(cfg.filesystem.read_paths.contains(&PathBuf::from("/tmp")));
        assert!(cfg.filesystem.read_paths.contains(&PathBuf::from("/usr/lib")));
    }

    #[test]
    fn equals_form_network_block_and_read_write_parse_values() {
        let cfg = parse_sandbox_config(&s(&[
            "script.spl",
            "--network-block=evil.example",
            "--read-write=/tmp/work",
        ]))
        .expect("equals-form block/read-write must produce a SandboxConfig");

        assert_eq!(cfg.network.mode, NetworkMode::BlockList);
        assert!(cfg.network.blocked_domains.contains("evil.example"));
        assert_eq!(cfg.filesystem.mode, FilesystemMode::Restricted);
        assert!(cfg.filesystem.read_paths.contains(&PathBuf::from("/tmp/work")));
        assert!(cfg.filesystem.write_paths.contains(&PathBuf::from("/tmp/work")));
    }

    #[test]
    fn two_arg_form_still_parses_values() {
        let cfg = parse_sandbox_config(&s(&[
            "script.spl",
            "--memory-limit",
            "512M",
            "--read-only",
            "/tmp",
            "--time-limit",
            "15",
        ]))
        .expect("two-arg form must produce a SandboxConfig");

        assert_eq!(cfg.limits.memory, Some(512 * 1024 * 1024));
        assert_eq!(cfg.limits.cpu_time, Some(Duration::from_secs(15)));
        assert_eq!(cfg.filesystem.mode, FilesystemMode::ReadOnly);
        assert!(cfg.filesystem.read_paths.contains(&PathBuf::from("/tmp")));
    }

    #[test]
    fn longer_flag_names_do_not_enable_sandbox() {
        assert!(parse_sandbox_config(&s(&["app.spl", "--memory-limit-bytes", "1048576"])).is_none());
        assert!(parse_sandbox_config(&s(&["app.spl", "--memory-limit-bytes=1048576"])).is_none());
        assert!(parse_sandbox_config(&s(&["app.spl", "--read-only-mode"])).is_none());
        assert!(parse_sandbox_config(&s(&["app.spl", "--time-limit-ms=50"])).is_none());
        assert!(parse_sandbox_config(&s(&["app.spl", "--network-allow-all"])).is_none());
    }
}
