use std::collections::HashSet;

pub fn runtime_manifest_symbols(content: &str) -> Vec<String> {
    let mut seen = HashSet::new();
    let mut symbols = Vec::new();
    let mut in_list = false;

    for line in content.lines() {
        if line.trim_start().starts_with("//") {
            continue;
        }
        if line.contains("pub const RUNTIME_SYMBOL_NAMES") {
            in_list = true;
            continue;
        }
        if !in_list {
            continue;
        }
        if line.contains("];") {
            break;
        }
        if let Some(start) = line.find('"') {
            let rest = &line[start + 1..];
            if let Some(end) = rest.find('"') {
                let symbol = rest[..end].to_string();
                if seen.insert(symbol.clone()) {
                    symbols.push(symbol);
                }
            }
        }
    }
    symbols
}

#[cfg(test)]
mod tests {
    use super::runtime_manifest_symbols;

    #[test]
    fn line_comments_do_not_change_manifest_inventory() {
        let source = r#"
            pub const RUNTIME_SYMBOL_NAMES: &[&str] = &[
                // extern "C"
                "rt_before",
                // A commented terminator: ];
                "rt_after",
                "rt_before",
            ];
        "#;

        assert_eq!(runtime_manifest_symbols(source), ["rt_before", "rt_after"]);
    }

    #[test]
    fn release_manifest_ignores_quoted_comment() {
        let symbols = runtime_manifest_symbols(include_str!("../../common/src/runtime_symbols.rs"));

        assert!(!symbols.iter().any(|symbol| symbol == "C"));
        assert!(symbols
            .iter()
            .any(|symbol| symbol == "rt_arm_array_get_byte_u32"));
    }
}
