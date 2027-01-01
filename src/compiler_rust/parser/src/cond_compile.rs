//! Line-level conditional compilation: `@when(<cond>):` / `@elif(<cond>):` /
//! `@else:` / `@end`.
//!
//! This is the seed half of ONE grammar shared with the pure-Simple
//! preprocessor (`src/compiler/10.frontend/core/parser_preprocessor.spl`,
//! pass 1). Both are pinned to the same corpus,
//! `test/fixtures/conditional_compile/conformance/` (see `expectations.tsv`,
//! `env_targets.tsv`, `owner_files.txt`), by
//! `parser/tests/when_block_conformance.rs` here and
//! `test/01_unit/compiler/frontend/when_block_conformance_spec.spl` there.
//!
//! Grammar (identical on both sides):
//!   * A directive is alone on its line (leading whitespace allowed). Directive
//!     lines and every line of an inactive branch are blanked; kept lines are
//!     emitted VERBATIM -- branch bodies are flat (written at the directive's
//!     own indentation), never dedented. Line numbers are preserved.
//!   * Conditions: `or`/`||`, `and`/`&&`, `not`/`!`, parentheses, atoms.
//!   * Atom values may be quoted (`"` or `'`) and are case-insensitive; a
//!     key/value atom uses `=` or `==`, with any spacing (`os="x"`, `os = "x"`,
//!     `os ="x"`, `os= "x"` are all one atom: `=`/`==` are tokens of their own).
//!   * Atoms: `true` `compiled` `debug` (true); `false` `interpreter`
//!     `release` (false); a bare OS or arch name; `os=`/`platform=`/
//!     `target_os=` (OS); `arch=`/`target_arch=`/`cpu=` (arch);
//!     `family=`/`target_family=` (`unix` | `windows`); `feature=<name>`
//!     (true only when <name> is listed in the comma/space separated
//!     `SIMPLE_FEATURES` env var, case-insensitive; e.g. `macho`). Anything
//!     else is an error: silently `false` would make `not(typo)` true.
//!   * `@cfg(<cond>)` belongs to the ONE declaration below it. The other
//!     attributes of that declaration may stand before, between or after; all
//!     its `@cfg` lines must be true, otherwise the declaration goes together
//!     with every attribute. Comments may stand between, an empty line after a
//!     `@cfg` is an error (it reads like a condition for the whole file).
//!   * OS names: windows (win), linux, macos (mac, darwin), freebsd, openbsd,
//!     netbsd, android, simpleos, none (baremetal), unix (= the family).
//!   * Arch names: x86_64 (amd64, x64), x86 (i386, i686), aarch64 (arm64),
//!     arm (arm32, armv6, armv7), riscv64, riscv32, ppc64le (ppc64el,
//!     powerpc64le), thumbv6m, thumbv7m, thumbv7em, thumbv8m.main.
//!   * Structure: `@elif`/`@else`/`@end` without an open `@when`, an
//!     unclosed `@when`, a second `@else` in one block, an `@elif` after
//!     `@else`, or an empty `@when()`/`@elif()` condition leave the mask
//!     `balanced == false`. Every consumer fails closed on that (the parser
//!     returns a syntax error, the text strip path returns `Err`, the pure
//!     receipted preprocessor returns `Err`): both branches are never
//!     compiled. Pinned by `conformance/malformed/`.
//!
//! Target selection, ONE rule for the lexer and the compiler's text strip
//! path (`cfg_strip::cfg_target`), mirrored by `cfg_platform.spl`
//! (`cfg_detect_os` / `cfg_detect_arch`):
//!   1. the explicit `--target` of this process ([`set_explicit_target`],
//!      first call wins; the compiler also exports it as the triple below so
//!      worker children agree),
//!   2. the `SIMPLE_NATIVE_BUILD_TARGET` triple (what the pure-Simple
//!      native-build CLI exports for its `--target`),
//!   3. `SIMPLE_TARGET_OS` / `SIMPLE_TARGET_ARCH` (manual override),
//!   4. the host.
//! `Lexer::new_for_target` bypasses all of them. Environment and host
//! spellings are normalised with the FUZZY rule shared with
//! `cfg_normalize_os` / `cfg_normalize_arch` ([`normalize_host_os`],
//! [`normalize_host_arch`]: lowercase, substring match in a fixed order, so
//! `Windows_NT`, `darwin23`, `linux-gnu`, `AMD64`, `x86_64-pc-linux-gnu` all
//! resolve); atom VALUES use the exact alias table above.

/// Canonical OS name for an atom value, or `""` if unknown.
pub fn normalize_os(raw: &str) -> &'static str {
    match strip_quotes(raw).to_ascii_lowercase().as_str() {
        "windows" | "win" => "windows",
        "linux" => "linux",
        "macos" | "mac" | "darwin" => "macos",
        "freebsd" => "freebsd",
        "openbsd" => "openbsd",
        "netbsd" => "netbsd",
        "android" => "android",
        "simpleos" => "simpleos",
        "none" | "baremetal" => "none",
        "unix" => "unix",
        _ => "",
    }
}

/// Canonical architecture name for an atom value, or `""` if unknown.
pub fn normalize_arch(raw: &str) -> &'static str {
    match strip_quotes(raw).to_ascii_lowercase().as_str() {
        "x86_64" | "amd64" | "x64" => "x86_64",
        "x86" | "i386" | "i686" => "x86",
        "aarch64" | "arm64" => "aarch64",
        "arm" | "arm32" | "armv6" | "armv7" => "arm",
        "riscv64" => "riscv64",
        "riscv32" => "riscv32",
        "ppc64le" | "ppc64el" | "powerpc64le" => "ppc64le",
        "thumbv6m" => "thumbv6m",
        "thumbv7m" => "thumbv7m",
        "thumbv7em" => "thumbv7em",
        "thumbv8m.main" => "thumbv8m.main",
        _ => "",
    }
}

/// Canonical OS for an environment / host spelling (`Windows_NT`,
/// `darwin23.1`, `linux-gnu`, `uname -s` output...). Mirrors
/// `cfg_platform.spl` `cfg_normalize_os` exactly: lowercase, then the first
/// matching substring in this order.
pub fn normalize_host_os(raw: &str) -> &'static str {
    let v = strip_quotes(raw).to_ascii_lowercase();
    if v.is_empty() {
        return "";
    }
    if v == "win" || v.contains("windows") {
        return "windows";
    }
    if v.contains("linux") {
        return "linux";
    }
    if v == "mac" || v.contains("macos") || v.contains("darwin") || v.contains("mac") {
        return "macos";
    }
    if v.contains("freebsd") {
        return "freebsd";
    }
    if v.contains("openbsd") {
        return "openbsd";
    }
    if v.contains("simpleos") {
        return "simpleos";
    }
    if v.contains("netbsd") {
        return "netbsd";
    }
    if v.contains("android") {
        return "android";
    }
    if v.contains("unix") {
        return "unix";
    }
    if v == "none" || v == "baremetal" {
        return "none";
    }
    ""
}

/// Canonical arch for an environment / host spelling (`AMD64`,
/// `x86_64-pc-linux-gnu`, `riscv64gc`, `uname -m` output...). Mirrors
/// `cfg_platform.spl` `cfg_normalize_arch` exactly.
pub fn normalize_host_arch(raw: &str) -> &'static str {
    let v = strip_quotes(raw).to_ascii_lowercase();
    if v.is_empty() {
        return "";
    }
    if v == "x64" || v.contains("x86_64") || v.contains("amd64") {
        return "x86_64";
    }
    if v == "x86" || v.contains("i386") || v.contains("i686") {
        return "x86";
    }
    if v.contains("aarch64") || v.contains("arm64") {
        return "aarch64";
    }
    if v.starts_with("thumbv6m") {
        return "thumbv6m";
    }
    if v.starts_with("thumbv7em") {
        return "thumbv7em";
    }
    if v.starts_with("thumbv7m") {
        return "thumbv7m";
    }
    if v == "arm" || v == "arm32" || v.contains("armv7") || v.contains("armv6") {
        return "arm";
    }
    if v.contains("riscv64") {
        return "riscv64";
    }
    if v.contains("riscv32") {
        return "riscv32";
    }
    if v == "ppc64el" || v.contains("ppc64le") || v.contains("powerpc64le") {
        return "ppc64le";
    }
    ""
}

/// OS set selected by the `unix` predicate / `family=unix`.
pub fn is_unix(os: &str) -> bool {
    matches!(
        os,
        "linux" | "macos" | "freebsd" | "openbsd" | "netbsd" | "android" | "simpleos" | "unix"
    )
}

/// cfg OS of a target triple (`x86_64-pc-windows-msvc` -> `windows`,
/// `aarch64-unknown-none` -> `none`), `""` when no component names one.
/// Mirrors `cfg_platform.spl` `cfg_triple_os`.
pub fn triple_os(triple: &str) -> &'static str {
    for part in triple.trim().split('-').skip(1) {
        let lower = part.to_ascii_lowercase();
        if lower == "none" || lower == "baremetal" {
            return "none";
        }
        let os = if lower == "win32" { "windows" } else { normalize_host_os(&lower) };
        if !os.is_empty() && os != "unix" {
            return os;
        }
    }
    ""
}

/// cfg arch of a target triple (`riscv64gc-unknown-linux-gnu` -> `riscv64`);
/// a single component is not a triple. Mirrors `cfg_platform.spl`
/// `cfg_triple_arch`.
pub fn triple_arch(triple: &str) -> &'static str {
    let parts: Vec<&str> = triple.trim().split('-').collect();
    if parts.len() < 2 {
        return "";
    }
    normalize_host_arch(parts[0])
}

fn env_value(key: &str) -> String {
    std::env::var(key).unwrap_or_default()
}

/// The explicit `--target` of this process, as cfg names. Set once.
static EXPLICIT_TARGET: std::sync::OnceLock<(String, String)> = std::sync::OnceLock::new();

/// Register the process's explicit `--target` (cfg OS/arch names). The first
/// call wins; a later call with the same names is a no-op and returns `true`,
/// a later call with different names changes nothing and returns `false`.
pub fn set_explicit_target(os: &str, arch: &str) -> bool {
    let wanted = (os.to_string(), arch.to_string());
    EXPLICIT_TARGET.set(wanted.clone()).is_ok() || EXPLICIT_TARGET.get() == Some(&wanted)
}

/// The explicit `--target` registered with [`set_explicit_target`], if any.
pub fn explicit_target() -> Option<(&'static str, &'static str)> {
    EXPLICIT_TARGET.get().map(|(os, arch)| (os.as_str(), arch.as_str()))
}

/// The (os, arch) conditions are evaluated against when no explicit target is
/// passed to the lexer: see the module docs for the single precedence rule
/// (explicit `--target` > `SIMPLE_NATIVE_BUILD_TARGET` > `SIMPLE_TARGET_OS`/
/// `SIMPLE_TARGET_ARCH` > host).
pub fn default_target() -> (&'static str, &'static str) {
    if let Some(explicit) = explicit_target() {
        return explicit;
    }
    let triple = env_value("SIMPLE_NATIVE_BUILD_TARGET");
    let mut os = triple_os(&triple);
    if os.is_empty() {
        os = normalize_host_os(&env_value("SIMPLE_TARGET_OS"));
    }
    if os.is_empty() {
        os = match normalize_host_os(std::env::consts::OS) {
            "" => "unknown",
            host => host,
        };
    }
    let mut arch = triple_arch(&triple);
    if arch.is_empty() {
        arch = normalize_host_arch(&env_value("SIMPLE_TARGET_ARCH"));
    }
    if arch.is_empty() {
        arch = match normalize_host_arch(std::env::consts::ARCH) {
            "" => "unknown",
            host => host,
        };
    }
    (os, arch)
}

/// The (os, arch) names a conditional-compilation pass evaluates against.
/// Both the lexer path and the compiler's text-level strip path use these
/// NAMES (never a `TargetOS` round-trip), so an OS the seed's target enum
/// cannot represent (openbsd, netbsd, android) still selects consistently.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CfgTarget {
    pub os: String,
    pub arch: String,
}

impl CfgTarget {
    pub fn new(os: &str, arch: &str) -> Self {
        Self {
            os: os.to_string(),
            arch: arch.to_string(),
        }
    }

    /// [`default_target`] as an owned pair.
    pub fn from_env() -> Self {
        let (os, arch) = default_target();
        Self::new(os, arch)
    }
}

/// Opt-in build feature tags: `feature=<name>` is true only when <name> is
/// listed in `SIMPLE_FEATURES` (comma/space separated, case-insensitive).
/// Mirrors `cfg_feature_enabled` in `cfg_platform.spl`.
fn feature_enabled(name: &str) -> bool {
    let wanted = name.trim().to_ascii_lowercase();
    if wanted.is_empty() {
        return false;
    }
    std::env::var("SIMPLE_FEATURES")
        .map(|v| v.split([',', ' ']).any(|p| p.trim().eq_ignore_ascii_case(&wanted)))
        .unwrap_or(false)
}

fn strip_quotes(value: &str) -> &str {
    let t = value.trim();
    if t.len() >= 2 && ((t.starts_with('"') && t.ends_with('"')) || (t.starts_with('\'') && t.ends_with('\''))) {
        &t[1..t.len() - 1]
    } else {
        t
    }
}

struct CondEval<'s> {
    tokens: Vec<String>,
    pos: usize,
    os: &'s str,
    arch: &'s str,
    diagnostics: Vec<String>,
}

const KNOWN_WORDS: &str = "known are windows, linux, macos, freebsd, openbsd, netbsd, android, simpleos, \
    baremetal, unix; x86_64, x86, arm64, arm32, riscv64, riscv32, ppc64le, thumbv6m, thumbv7m, thumbv7em, \
    thumbv8m.main; feature=<name>; true, false. Code for SimpleOS and for no operating system: `baremetal or simpleos`";

impl CondEval<'_> {
    fn unsupported(&mut self, kind: &str, word: &str) -> bool {
        self.diagnostics
            .push(format!("unsupported cfg {kind} `{word}`; {KNOWN_WORDS}"));
        false
    }

    fn os_match(&mut self, raw: &str) -> bool {
        match normalize_os(raw) {
            "unix" => is_unix(self.os),
            "" => self.unsupported("OS", raw),
            os => self.os == os,
        }
    }

    fn arch_match(&mut self, raw: &str) -> bool {
        match normalize_arch(raw) {
            "" => self.unsupported("architecture", raw),
            arch => self.arch == arch,
        }
    }

    fn family_match(&mut self, raw: &str) -> bool {
        match strip_quotes(raw).to_ascii_lowercase().as_str() {
            "unix" => is_unix(self.os),
            "windows" => self.os == "windows",
            _ => self.unsupported("family", raw),
        }
    }

    fn atom(&mut self, token: &str) -> bool {
        let t = strip_quotes(token);
        match t.to_ascii_lowercase().as_str() {
            "true" | "compiled" | "debug" => return true,
            "false" | "interpreter" | "release" => return false,
            _ => {}
        }
        if !normalize_os(t).is_empty() {
            return self.os_match(t);
        }
        if !normalize_arch(t).is_empty() {
            return self.arch_match(t);
        }
        let split = if t.contains("==") { t.split_once("==") } else { t.split_once('=') };
        if let Some((key, value)) = split {
            let value = strip_quotes(value);
            match strip_quotes(key) {
                "os" | "platform" | "target_os" => return self.os_match(value),
                "arch" | "target_arch" | "cpu" => return self.arch_match(value),
                "family" | "target_family" => return self.family_match(value),
                "feature" => return feature_enabled(value),
                _ => {}
            }
        }
        self.unsupported("condition atom", t)
    }

    fn peek(&self) -> &str {
        self.tokens.get(self.pos).map(String::as_str).unwrap_or("")
    }

    fn take(&mut self) -> String {
        let tok = self.peek().to_string();
        if !tok.is_empty() {
            self.pos += 1;
        }
        tok
    }

    fn parse_or(&mut self) -> bool {
        let mut left = self.parse_and();
        while matches!(self.peek(), "or" | "||") {
            self.take();
            let right = self.parse_and();
            left = left || right;
        }
        left
    }

    fn parse_and(&mut self) -> bool {
        let mut left = self.parse_not();
        while matches!(self.peek(), "and" | "&&") {
            self.take();
            let right = self.parse_not();
            left = left && right;
        }
        left
    }

    fn parse_not(&mut self) -> bool {
        if matches!(self.peek(), "not" | "!") {
            self.take();
            return !self.parse_not();
        }
        self.parse_primary()
    }

    fn parse_primary(&mut self) -> bool {
        if self.peek() == "(" {
            self.take();
            let value = self.parse_or();
            if self.peek() == ")" {
                self.take();
            }
            return value;
        }
        let atom = self.take();
        // `=` / `==` are tokens of their own: re-join `key`, operator, value
        // into one atom whatever the spacing was.
        let mut eq = String::new();
        while matches!(self.peek(), "=" | "==") {
            eq.push_str(&self.take());
        }
        if !eq.is_empty() {
            let value = self.take();
            return self.atom(&format!("{atom}{eq}{value}"));
        }
        self.atom(&atom)
    }
}

fn tokenize_condition(condition: &str) -> Vec<String> {
    let mut tokens = Vec::new();
    let mut current = String::new();
    let chars: Vec<char> = condition.chars().collect();
    let mut i = 0;
    let flush = |current: &mut String, tokens: &mut Vec<String>| {
        if !current.is_empty() {
            tokens.push(std::mem::take(current));
        }
    };
    while i < chars.len() {
        let ch = chars[i];
        match ch {
            ' ' | '\t' | '\r' => flush(&mut current, &mut tokens),
            '(' | ')' | '!' => {
                flush(&mut current, &mut tokens);
                tokens.push(ch.to_string());
            }
            '&' | '|' | '=' if chars.get(i + 1) == Some(&ch) => {
                flush(&mut current, &mut tokens);
                tokens.push(format!("{ch}{ch}"));
                i += 1;
            }
            '=' => {
                flush(&mut current, &mut tokens);
                tokens.push("=".to_string());
            }
            _ => current.push(ch),
        }
        i += 1;
    }
    flush(&mut current, &mut tokens);
    tokens
}

/// Evaluate a condition against `(os, arch)`. Diagnostics name every atom
/// that was not understood (and therefore evaluated to `false`).
pub fn eval_condition(condition: &str, os: &str, arch: &str) -> (bool, Vec<String>) {
    let mut ev = CondEval {
        tokens: tokenize_condition(condition),
        pos: 0,
        os,
        arch,
        diagnostics: Vec::new(),
    };
    if ev.tokens.is_empty() {
        return (false, vec!["empty cfg condition".to_string()]);
    }
    let value = ev.parse_or();
    if ev.pos != ev.tokens.len() {
        ev.diagnostics
            .push(format!("malformed cfg condition `{condition}` (trailing tokens ignored)"));
    }
    (value, ev.diagnostics)
}

/// Text between the first `(` and its matching `)`.
fn paren_condition(line: &str) -> &str {
    let Some(start) = line.find('(') else { return "" };
    let mut depth = 1;
    for (i, ch) in line[start + 1..].char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return line[start + 1..start + 1 + i].trim();
                }
            }
            _ => {}
        }
    }
    line[start + 1..].trim()
}

/// Result of the conditional-compilation pass, indexed by 0-based line.
#[derive(Debug, Clone)]
pub struct LineMask {
    /// `true` for directive lines and lines of inactive branches.
    pub skip: Vec<bool>,
    /// `false` when the directives are malformed or a condition holds a word
    /// that no table knows. Consumers must fail closed on this (module docs).
    pub balanced: bool,
    /// What makes `balanced` false, with line numbers.
    pub diagnostics: Vec<String>,
}

struct Frame {
    parent: bool,
    taken: bool,
    else_seen: bool,
}

/// Track multi-line triple-quoted text (`"""..."""` or `'''...'''`) across
/// lines. Returns `Some('"')` / `Some('\'')` if `line` ends inside an open
/// triple-quoted string, or `None` if outside. Single-line strings and `#`
/// comments outside triple-quoted text never open one. Mirrors
/// `_pp_advance_triple_quote` in `parser_preprocessor.spl`.
fn advance_triple_quote(line: &str, start_triple: Option<char>) -> Option<char> {
    if start_triple.is_none() && !line.contains("\"\"\"") && !line.contains("'''") {
        return None;
    }
    let chars: Vec<char> = line.chars().collect();
    let n = chars.len();
    let mut triple = start_triple;
    let mut single_quote: Option<char> = None;
    let mut escaped = false;
    let mut raw = false;
    let mut before = ' ';
    let mut last = ' ';
    let mut i = 0;
    while i < n {
        let ch = chars[i];
        if let Some(tq) = triple {
            if ch == tq && i + 2 < n && chars[i + 1] == tq && chars[i + 2] == tq {
                triple = None;
                before = ' ';
                last = ' ';
                i += 3;
                continue;
            }
            i += 1;
            continue;
        }
        if let Some(sq) = single_quote {
            if escaped {
                escaped = false;
            } else if ch == '\\' && !raw {
                escaped = true;
            } else if ch == sq {
                single_quote = None;
            }
            before = last;
            last = ch;
            i += 1;
            continue;
        }
        if ch == '#' {
            break;
        }
        if ch == '"' || ch == '\'' {
            if i + 2 < n && chars[i + 1] == ch && chars[i + 2] == ch {
                triple = Some(ch);
                before = ' ';
                last = ' ';
                i += 3;
                continue;
            }
            single_quote = Some(ch);
            raw = last == 'r' && !before.is_ascii_alphanumeric() && before != '_';
            before = last;
            last = ch;
            i += 1;
            continue;
        }
        before = last;
        last = ch;
        i += 1;
    }
    triple
}

/// Compute the [`LineMask`] for `source`. `None` when the source contains no
/// directive at all (the common case).
pub fn inactive_line_mask(source: &str, os: &str, arch: &str) -> Option<LineMask> {
    if !["@when(", "@elif(", "@else", "@end", "@cfg("].iter().any(|word| source.contains(word)) {
        return None;
    }
    let mut stack: Vec<Frame> = Vec::new();
    let mut active = true;
    let mut skip = Vec::new();
    let mut diagnostics = Vec::new();
    let mut balanced = true;
    let mut any = false;
    let mut triple: Option<char> = None;
    for (index, line) in source.split('\n').enumerate() {
        let in_triple = triple.is_some();
        if in_triple {
            triple = advance_triple_quote(line, triple);
            skip.push(!active);
            any |= !active;
            continue;
        }
        let t = line.trim();
        let line_no = index + 1;
        let mut eval = |cond: &str, diagnostics: &mut Vec<String>| {
            let (value, diags) = eval_condition(cond, os, arch);
            diagnostics.extend(diags.into_iter().map(|d| format!("line {line_no}: {d}")));
            value
        };
        if t.starts_with("@when(") {
            let cond = paren_condition(t);
            if cond.is_empty() {
                balanced = false;
                diagnostics.push(format!("line {line_no}: empty @when condition"));
            }
            let cond_ok = eval(cond, &mut diagnostics);
            let current = active && cond_ok;
            stack.push(Frame {
                parent: active,
                taken: current,
                else_seen: false,
            });
            active = current;
        } else if t.starts_with("@elif(") {
            let cond = paren_condition(t);
            if cond.is_empty() {
                balanced = false;
                diagnostics.push(format!("line {line_no}: empty @elif condition"));
            }
            if let Some(frame) = stack.last_mut() {
                if frame.else_seen {
                    balanced = false;
                    diagnostics.push(format!("line {line_no}: @elif after @else"));
                }
                let mut current = false;
                let cond_ok = eval(cond, &mut diagnostics);
                if frame.parent && !frame.taken {
                    current = cond_ok;
                    frame.taken |= current;
                }
                active = current;
            } else {
                balanced = false;
                diagnostics.push(format!("line {line_no}: @elif without @when"));
            }
        } else if t == "@else" || t == "@else:" {
            if let Some(frame) = stack.last_mut() {
                if frame.else_seen {
                    balanced = false;
                    diagnostics.push(format!("line {line_no}: duplicate @else"));
                }
                frame.else_seen = true;
                let current = frame.parent && !frame.taken;
                frame.taken |= current;
                active = current;
            } else {
                balanced = false;
                diagnostics.push(format!("line {line_no}: @else without @when"));
            }
        } else if t == "@end" {
            match stack.pop() {
                Some(frame) => active = frame.parent,
                None => {
                    balanced = false;
                    diagnostics.push(format!("line {line_no}: @end without @when"));
                }
            }
        } else {
            triple = advance_triple_quote(line, triple);
            skip.push(!active);
            any |= !active;
            continue;
        }
        skip.push(true);
        any = true;
    }
    if !stack.is_empty() {
        balanced = false;
        diagnostics.push("unclosed @when block".to_string());
    }
    if source.contains("@cfg(") {
        any |= mask_cfg_declarations(source, os, arch, &mut skip, &mut diagnostics);
    }
    balanced &= diagnostics.is_empty();
    if any || !diagnostics.is_empty() {
        Some(LineMask {
            skip,
            balanced,
            diagnostics,
        })
    } else {
        None
    }
}

/// Net bracket depth of one line, without strings and comments. A backslash in
/// a raw string (`r"\"`) escapes nothing.
fn bracket_delta(line: &str) -> i32 {
    let (mut depth, mut quote, mut escaped, mut raw) = (0, None, false, false);
    let (mut before, mut last) = (' ', ' ');
    for ch in line.chars() {
        match quote {
            Some(_) if escaped => escaped = false,
            Some(_) if ch == '\\' && !raw => escaped = true,
            Some(q) if ch == q => quote = None,
            Some(_) => {}
            None => match ch {
                '"' | '\'' => {
                    quote = Some(ch);
                    raw = last == 'r' && !before.is_ascii_alphanumeric() && before != '_';
                }
                '#' => break,
                '(' | '[' | '{' => depth += 1,
                ')' | ']' | '}' => depth -= 1,
                _ => {}
            },
        }
        before = last;
        last = ch;
    }
    depth
}

/// The code on `line` before any `#` comment outside strings, trimmed.
fn strip_trailing_comment(line: &str) -> &str {
    if !line.contains('#') {
        return line.trim();
    }
    let (mut quote, mut escaped, mut raw) = (None, false, false);
    let (mut before, mut last) = (' ', ' ');
    for (idx, ch) in line.char_indices() {
        match quote {
            Some(_) if escaped => escaped = false,
            Some(_) if ch == '\\' && !raw => escaped = true,
            Some(q) if ch == q => quote = None,
            Some(_) => {}
            None => match ch {
                '"' | '\'' => {
                    quote = Some(ch);
                    raw = last == 'r' && !before.is_ascii_alphanumeric() && before != '_';
                }
                '#' => return line[..idx].trim(),
                _ => {}
            },
        }
        before = last;
        last = ch;
    }
    line.trim()
}

/// `""` for a comment.
fn without_comment(rest: &str) -> &str {
    let rest = rest.trim();
    if rest.starts_with('#') {
        ""
    } else {
        rest
    }
}

/// What follows the bracket that closes `depth` open ones, "" when that is only
/// a comment, nothing, or in a later line.
fn behind_close(line: &str, depth: i32) -> &str {
    line.match_indices(')')
        .find(|(at, _)| depth + bracket_delta(&line[..=*at]) == 0)
        .map_or("", |(at, _)| without_comment(&line[at + 1..]))
}

/// The same for the attribute at the start of a line.
fn behind_attribute(line: &str) -> &str {
    match line[1..].find([' ', '\t', '(', '@']).map(|at| at + 1) {
        Some(at) if line[at..].starts_with('(') => behind_close(line, 0),
        Some(at) => without_comment(&line[at..]),
        None => "",
    }
}

/// What follows all attributes at the start of a line. In
/// `@inline fn part() -> i64: 1` it is the declaration.
fn after_attributes(line: &str) -> &str {
    let mut rest = line.trim();
    while rest.starts_with('@') {
        rest = behind_attribute(rest);
    }
    rest
}

/// An evaluated `@cfg` starts its line: behind another attribute nothing reads
/// it, so it is an error there.
fn check_cfg_position(attributes: &str, line: usize, diagnostics: &mut Vec<String>) {
    let mut rest = attributes;
    while rest.starts_with('@') {
        if rest.starts_with("@cfg(") {
            diagnostics.push(format!("line {line}: a @cfg must be the first on its line"));
            return;
        }
        rest = behind_attribute(rest);
    }
}

fn indent_of(line: &str) -> usize {
    line.chars()
        .map_while(|c| match c {
            ' ' => Some(1),
            '\t' => Some(4),
            _ => None,
        })
        .sum()
}

/// `@cfg("key", "value")` is `@cfg(key=value)`. The comma of `any(a, b)` and
/// `all(a, b)` is none of that kind.
fn cfg_condition(line: &str) -> String {
    let raw = paren_condition(line);
    match raw.split_once(',') {
        Some((key, value)) if !raw.contains('(') => {
            let value = value.split(',').next().unwrap_or("");
            format!("{}={}", strip_quotes(key), strip_quotes(value))
        }
        _ => raw.to_string(),
    }
}

/// Is this condition left to the AST and global passes of the compiler crate
/// (`pipeline::cfg_strip`)? They select functions, globals and imports by bare
/// architecture names and also know `all(..)`/`any(..)`, the caller's own target
/// and the hint for a call of a removed function.
fn selected_by_arch_pass(condition: &str, declaration: &str, indent: usize) -> bool {
    let mut has_arch = false;
    let arch_only = tokenize_condition(&condition.replace(',', " ")).iter().all(|token| {
        if matches!(
            token.as_str(),
            "(" | ")" | "!" | "&&" | "||" | "and" | "or" | "not" | "all" | "any"
        ) {
            return true;
        }
        let norm = normalize_arch(token);
        let is_arch = !token.starts_with("thumb") && !norm.is_empty() && norm != "ppc64le";
        if is_arch {
            has_arch = true;
        }
        is_arch
    });
    if !arch_only || !has_arch {
        return false;
    }
    let code = strip_trailing_comment(declaration);
    let mut is_extern = false;
    let mut keyword = None;
    let mut words = code
        .split(|c: char| !c.is_alphanumeric() && c != '_')
        .filter(|word| !word.is_empty());
    while let Some(word) = words.next() {
        match word {
            "extern" => is_extern = true,
            "pub" | "async" | "static" | "common" | "lazy" => {}
            _ => {
                keyword = Some(word);
                break;
            }
        }
    }
    if is_extern {
        return false;
    }
    match keyword {
        Some("fn" | "val" | "var" | "let" | "const") => indent == 0,
        Some("use" | "import" | "from") => true,
        Some("export") => {
            let first = words.next();
            matches!(first, Some("use" | "from")) || words.any(|w| w == "from")
        }
        _ => false,
    }
}

/// `@cfg` on declarations: mark every line of a declaration whose condition is
/// false, together with its attributes, and the evaluated `@cfg` lines of the
/// others. Mirrors the second pass of the pure-Simple preprocessor.
fn mask_cfg_declarations(source: &str, os: &str, arch: &str, skip: &mut [bool], diagnostics: &mut Vec<String>) -> bool {
    let lines: Vec<&str> = source.split('\n').collect();
    let mut any = false;
    let mut triple: Option<char> = None;
    let mut i = 0;
    while i < lines.len() {
        if skip[i] {
            i += 1;
            continue;
        }
        let in_triple = triple.is_some();
        if in_triple {
            triple = advance_triple_quote(lines[i], triple);
            i += 1;
            continue;
        }
        let t = lines[i].trim();
        if !t.starts_with('@') {
            triple = advance_triple_quote(lines[i], triple);
            i += 1;
            continue;
        }
        if !after_attributes(t).is_empty() {
            check_cfg_position(behind_attribute(t), i + 1, diagnostics);
            if t.starts_with("@cfg(") {
                diagnostics.push(format!(
                    "line {}: the declaration stands on the line of its @cfg: write it on the line below",
                    i + 1
                ));
            }
            triple = advance_triple_quote(lines[i], triple);
            i += 1;
            continue;
        }
        // The attributes from `start` on belong to the declaration at `end`.
        let start = i;
        let mut end = i;
        let mut cfgs: Vec<usize> = Vec::new();
        // Its text, when it stands on the line that closes an attribute.
        let mut on_closing_line = "";
        'attributes: while end < lines.len() {
            let t = lines[end].trim();
            if skip[end] {
                end += 1;
                continue;
            }
            if t.starts_with('@') && after_attributes(t).is_empty() {
                check_cfg_position(behind_attribute(t), end + 1, diagnostics);
                if t.starts_with("@cfg(") {
                    cfgs.push(end);
                }
                let mut depth = bracket_delta(t);
                while depth > 0 && end + 1 < lines.len() {
                    end += 1;
                    let behind = behind_close(lines[end], depth);
                    check_cfg_position(behind, end + 1, diagnostics);
                    if !after_attributes(behind).is_empty() {
                        on_closing_line = behind;
                        break 'attributes;
                    }
                    depth += bracket_delta(lines[end]);
                }
            } else if t.is_empty() {
                if let Some(cfg) = cfgs.last() {
                    diagnostics.push(format!(
                        "line {}: empty line after the @cfg of line {}: a @cfg belongs to the one declaration below it; \
                         for several use `@when(<condition>):` ... `@end`",
                        end + 1,
                        cfg + 1
                    ));
                } else {
                    break;
                }
            } else if !t.starts_with('#') {
                break;
            }
            end += 1;
        }
        i = end;
        let (declaration, indent) = match on_closing_line {
            "" => lines.get(end).map_or(("", 0), |line| (*line, indent_of(line))),
            text => (text, indent_of(lines[start])),
        };
        let mut active = true;
        for cfg in cfgs {
            let condition = cfg_condition(lines[cfg].trim());
            if selected_by_arch_pass(&condition, after_attributes(declaration), indent) {
                continue;
            }
            let (value, diags) = eval_condition(&condition, os, arch);
            diagnostics.extend(diags.into_iter().map(|d| format!("line {}: {d}", cfg + 1)));
            active &= value;
            skip[cfg] = true;
            any = true;
        }
        if active {
            continue;
        }
        if end == lines.len() {
            skip[start..end].fill(true);
            continue;
        }
        // The declaration line, everything up to the close of the brackets it
        // opens, then everything indented below it (keeping multi-line
        // triple-quoted strings inside the excluded body intact).
        let mut depth = bracket_delta(declaration);
        let mut body_triple = advance_triple_quote(declaration, None);
        i = end + 1;
        while i < lines.len() {
            let t = lines[i].trim();
            if body_triple.is_some() {
                body_triple = advance_triple_quote(lines[i], body_triple);
                i += 1;
            } else if t.is_empty() || skip[i] {
                i += 1;
            } else if depth > 0 {
                depth += bracket_delta(lines[i]);
                body_triple = advance_triple_quote(lines[i], body_triple);
                let code = strip_trailing_comment(lines[i]);
                i += 1;
                if depth <= 0 && !(code.ends_with(':') || code.ends_with('{')) {
                    break;
                }
            } else if indent_of(lines[i]) > indent {
                body_triple = advance_triple_quote(lines[i], body_triple);
                i += 1;
            } else {
                break;
            }
        }
        skip[start..i].fill(true);
    }
    any
}

/// Text-level result of [`select_branches`].
#[derive(Debug, Clone)]
pub struct Selection {
    /// Source with directive and inactive lines blanked (same line count).
    pub source: String,
    /// `false` on unbalanced directives; consumers fail closed.
    pub balanced: bool,
    /// Diagnostics (unsupported atoms, structural problems).
    pub diagnostics: Vec<String>,
}

/// Apply conditional compilation as text: directive lines and inactive-branch
/// lines become empty, kept lines are copied verbatim, so the result has the
/// same line count as `source`. This is byte-for-byte what the pure-Simple
/// preprocessor produces, but for the conditions of [`selected_by_arch_pass`]. Returns `source` unchanged (balanced,
/// no diagnostics) when it contains no directive.
pub fn select_branches(source: &str, os: &str, arch: &str) -> Selection {
    let Some(mask) = inactive_line_mask(source, os, arch) else {
        return Selection {
            source: source.to_owned(),
            balanced: true,
            diagnostics: Vec::new(),
        };
    };
    let mut out = String::with_capacity(source.len());
    for (index, line) in source.split('\n').enumerate() {
        if index > 0 {
            out.push('\n');
        }
        if !mask.skip.get(index).copied().unwrap_or(false) {
            out.push_str(line);
        }
    }
    Selection {
        source: out,
        balanced: mask.balanced,
        diagnostics: mask.diagnostics,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SRC: &str = "@when(os=\"windows\"):\nfn a() -> i64: 1\n@else:\nfn a() -> i64: 2\n@end\n";

    fn kept(source: &str, os: &str, arch: &str) -> Vec<String> {
        select_branches(source, os, arch)
            .source
            .split('\n')
            .filter(|l| !l.trim().is_empty())
            .map(|l| l.trim().to_string())
            .collect()
    }

    #[test]
    fn windows_branch_active() {
        assert_eq!(kept(SRC, "windows", "x86_64"), vec!["fn a() -> i64: 1"]);
    }

    #[test]
    fn else_branch_active_for_non_windows_targets() {
        for os in ["linux", "macos", "freebsd", "simpleos"] {
            for arch in ["x86_64", "aarch64", "riscv64"] {
                assert_eq!(kept(SRC, os, arch), vec!["fn a() -> i64: 2"], "{os}/{arch}");
            }
        }
    }

    #[test]
    fn elif_chain_and_nesting() {
        let src = "@when(os=\"windows\"):\nW\n@elif(os == \"linux\" and arch=\"aarch64\"):\nLA\n@when(riscv64):\nNEVER\n@end\n@elif(unix):\nU\n@else:\nE\n@end\n";
        assert_eq!(kept(src, "windows", "x86_64"), vec!["W"]);
        assert_eq!(kept(src, "linux", "aarch64"), vec!["LA"]);
        assert_eq!(kept(src, "linux", "x86_64"), vec!["U"]);
        assert_eq!(kept(src, "simpleos", "riscv64"), vec!["U"]);
        assert_eq!(kept(src, "none", "thumbv7em"), vec!["E"]);
    }

    #[test]
    fn operators_aliases_and_spacing() {
        assert!(eval_condition("!(win || darwin) && arm64", "linux", "aarch64").0);
        assert!(eval_condition("not os='mac'", "linux", "x86_64").0);
        assert!(eval_condition("target_arch == amd64", "linux", "x86_64").0);
        assert!(eval_condition("target_os = Linux and cpu = X64", "linux", "x86_64").0);
        assert!(eval_condition("family=\"unix\" and not family=windows", "freebsd", "x86_64").0);
        assert!(eval_condition("platform='Darwin' or baremetal", "none", "riscv64").0);
        assert!(!eval_condition("os = \"windows\"", "linux", "x86_64").0);
        for spaced in ["os =\"linux\"", "os= \"linux\"", "os  ==  \"linux\"", "os==\"linux\""] {
            let (value, diags) = eval_condition(spaced, "linux", "x86_64");
            assert!(value && diags.is_empty(), "{spaced}: {diags:?}");
        }
        let (value, diags) = eval_condition("feature=\"gpu\"", "linux", "x86_64");
        assert!(!value && diags.is_empty(), "feature= is a recognised key, false unless listed in SIMPLE_FEATURES");
    }

    #[test]
    fn architecture_lists_are_left_to_the_compiler_pass() {
        for src in [
            "@cfg(any(aarch64, riscv64))\nfn f() -> i64: 1\n",
            "@cfg(all(not(x86_64), not(x86)))\nfn f() -> i64: 1\n",
        ] {
            let selection = select_branches(src, "linux", "x86_64");
            assert!(selection.balanced, "{:?}", selection.diagnostics);
            assert_eq!(selection.source, src);
        }
        // The two-argument form is still one key and its value.
        let src = "@cfg(\"target_os\", \"windows\")\nfn f() -> i64: 1\n";
        assert_eq!(kept(src, "linux", "x86_64"), Vec::<&str>::new());
    }

    #[test]
    fn unsupported_atom_is_an_error() {
        let (value, diags) = eval_condition("vendor=\"acme\"", "linux", "x86_64");
        assert!(!value);
        assert_eq!(diags.len(), 1);
        let src = "@when(vendor=\"acme\"):\nG\n@else:\nE\n@end\n";
        assert!(!select_branches(src, "linux", "x86_64").balanced);
    }

    #[test]
    fn kept_lines_are_verbatim_and_line_count_is_preserved() {
        let src = "fn f():\n    @when(windows):\n    val x = 1\n    @else:\n    val x = 2\n    @end\n    x\n";
        let sel = select_branches(src, "linux", "x86_64");
        assert!(sel.balanced && sel.diagnostics.is_empty());
        assert_eq!(sel.source, "fn f():\n\n\n\n    val x = 2\n\n    x\n");
        assert_eq!(sel.source.split('\n').count(), src.split('\n').count());
    }

    #[test]
    fn unbalanced_directives_are_flagged() {
        for src in [
            "@else:\nX\n",
            "@end\n",
            "@elif(linux):\n",
            "@when(linux):\nX\n",
            "@when(linux):\nA\n@else:\nB\n@else:\nC\n@end\n",
            "@when(linux):\nA\n@else:\nB\n@elif(windows):\nC\n@end\n",
            "@when():\nA\n@end\n",
            "@when(linux):\nA\n@elif():\nB\n@end\n",
        ] {
            let sel = select_branches(src, "linux", "x86_64");
            assert!(!sel.balanced, "{src:?}");
            assert!(!sel.diagnostics.is_empty(), "{src:?}");
        }
        assert!(select_branches(SRC, "linux", "x86_64").balanced);
    }

    #[test]
    fn host_spellings_use_the_shared_fuzzy_rule() {
        assert_eq!(normalize_host_os("Windows_NT"), "windows");
        assert_eq!(normalize_host_os("darwin23.1"), "macos");
        assert_eq!(normalize_host_os("linux-gnu"), "linux");
        assert_eq!(normalize_host_os("none"), "none");
        assert_eq!(normalize_host_os("FreeBSD"), "freebsd");
        assert_eq!(normalize_host_arch("AMD64"), "x86_64");
        assert_eq!(normalize_host_arch("x86_64-pc-linux-gnu"), "x86_64");
        assert_eq!(normalize_host_arch("riscv64gc"), "riscv64");
        assert_eq!(normalize_host_arch("arm64"), "aarch64");
        assert_eq!(normalize_host_arch("Intel64 Family 6"), "");
        // Atom values stay exact: a host spelling is not an atom.
        assert_eq!(normalize_os("Windows_NT"), "");
        assert_eq!(normalize_arch("x86_64-pc-linux-gnu"), "");
    }

    #[test]
    fn triple_selection_matches_cfg_platform() {
        assert_eq!((triple_os("x86_64-pc-windows-msvc"), triple_arch("x86_64-pc-windows-msvc")), ("windows", "x86_64"));
        assert_eq!((triple_os("aarch64-apple-darwin"), triple_arch("aarch64-apple-darwin")), ("macos", "aarch64"));
        assert_eq!((triple_os("riscv64gc-unknown-none-elf"), triple_arch("riscv64gc-unknown-none-elf")), ("none", "riscv64"));
        assert_eq!((triple_os("x86_64-unknown-simpleos"), triple_arch("x86_64-unknown-simpleos")), ("simpleos", "x86_64"));
        assert_eq!((triple_os("thumbv7em-none-eabihf"), triple_arch("thumbv7em-none-eabihf")), ("none", "thumbv7em"));
        assert_eq!((triple_os("garbage"), triple_arch("x86_64")), ("", ""));
    }

    #[test]
    fn no_directives_is_none() {
        assert!(inactive_line_mask("fn main():\n    pass\n", "linux", "x86_64").is_none());
        let sel = select_branches("fn main():\n    pass\n", "linux", "x86_64");
        assert_eq!(sel.source, "fn main():\n    pass\n");
        assert!(sel.balanced && sel.diagnostics.is_empty());
    }

    /// Seed parity pin: block-form `@when(...):` / `@else:` / `@end` around
    /// top-level items must PARSE end to end. A stale deployed seed rejected
    /// the MCP import chain at `windows_redirected_process.spl` with
    /// "expected Fn, found Colon".
    #[test]
    fn block_when_chain_parses_end_to_end() {
        let src = "@when(os=\"windows\"):\nfn f() -> i64: 1\n@else:\nfn f() -> i64: 2\n@end\nfn main():\n    print f()\n";
        crate::Parser::new(src).parse().expect("block @when chain parses");
        let real = include_str!("../../../lib/nogc_sync_mut/io/windows_redirected_process.spl");
        crate::Parser::new(real).parse().expect("windows_redirected_process.spl parses");
    }

    #[test]
    fn multiline_header_closing_comment_removes_body() {
        let src = "@cfg(false)\npub fn gone(\n    a: i64\n) -> i64:  # note\n    a\nfn kept() -> i64: 7\n";
        let sel = select_branches(src, "linux", "x86_64");
        assert!(sel.balanced && sel.diagnostics.is_empty(), "{:?}", sel.diagnostics);
        assert_eq!(kept(src, "linux", "x86_64"), vec!["fn kept() -> i64: 7"]);
    }

    #[test]
    fn cfg_and_when_inside_triple_quoted_text_are_preserved() {
        let src = "val a = \"\"\"\n@cfg(windows)\nfn gone() -> i64: 1\n@cfg(linux)\nfn stayed() -> i64: 2\n@when(windows):\nfn in_when() -> i64: 3\n@end\n\"\"\"\n@cfg(windows)\nfn really_gone() -> i64: 4\nfn after() -> i64: 5\n";
        let sel = select_branches(src, "linux", "aarch64");
        assert!(sel.balanced && sel.diagnostics.is_empty(), "{:?}", sel.diagnostics);
        assert!(sel.source.contains("@cfg(windows)\nfn gone() -> i64: 1"));
        assert!(sel.source.contains("@cfg(linux)\nfn stayed() -> i64: 2"));
        assert!(sel.source.contains("@when(windows):\nfn in_when() -> i64: 3\n@end"));
        assert!(!sel.source.contains("really_gone"));
        assert!(sel.source.contains("fn after() -> i64: 5"));
    }

    #[test]
    fn false_cfg_skips_body_with_unindented_triple_quoted_text() {
        let src = "@cfg(windows)\nfn skipped() -> text:\n    \"\"\"\ncol0 inside skipped\n\"\"\"\nfn kept() -> i64: 9\n";
        let sel = select_branches(src, "linux", "x86_64");
        assert!(sel.balanced && sel.diagnostics.is_empty(), "{:?}", sel.diagnostics);
        assert!(!sel.source.contains("skipped"));
        assert!(!sel.source.contains("col0 inside skipped"));
        assert!(sel.source.contains("fn kept() -> i64: 9"));
    }

    #[test]
    fn arch_cfg_on_export_use_variants_is_left_to_the_compiler_pass() {
        for src in [
            "@cfg(arm64)\nexport use os.arm.{read_byte}\n",
            "@cfg(x86_64)\nexport   use os.x86.{read_byte}\n",
            "@cfg(riscv64)\nexport\tuse os.riscv.{read_byte}\n",
            "@cfg(arm64)\npub export use os.arm.{read_byte}\n",
            "@cfg(arm64)\nexport read_byte from os.arm\n",
        ] {
            for target_arch in ["x86_64", "aarch64", "riscv64"] {
                let sel = select_branches(src, "linux", target_arch);
                assert!(sel.balanced && sel.diagnostics.is_empty(), "{src:?} ({target_arch}): {:?}", sel.diagnostics);
                assert_eq!(sel.source, src, "line mask must preserve arch @cfg export use for {target_arch}");
            }
        }
    }
}
