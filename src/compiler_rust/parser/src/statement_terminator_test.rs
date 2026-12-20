//! Fable ruling 2026-12-11 item 3(a), bug
//! `compiler_parser_accepts_malformed_expression_runs_2026_12_11`: a statement
//! must be followed by NEWLINE, `;`, DEDENT, EOF or a continuation keyword the
//! block already allows (`else`/`elif`). `42 43 44` and `val y = 42 43` used to
//! parse silently as juxtaposed statements and run (printing 44 / 42).
//! Staged per the ruling's census threshold: this redeploy reports the
//! W-STMT-END-001 warning; the next one turns it into a parse error.
#[cfg(test)]
mod statement_terminator {
    /// `Some(hint messages)` when the source parses, `None` on a parse error.
    fn warnings(src: &str) -> Option<Vec<String>> {
        let mut parser = crate::Parser::new(src);
        parser.parse().ok()?;
        Some(
            parser
                .error_hints()
                .iter()
                .filter(|h| h.message.contains("W-STMT-END-001"))
                .map(|h| h.message.clone())
                .collect(),
        )
    }

    #[test]
    fn juxtaposed_literals_in_body_warn() {
        let w = warnings("fn f() -> i64:\n    42 43 44\n").expect("parses with a warning");
        assert_eq!(w.len(), 2, "{w:?}");
        assert!(w[0].contains("expected end of statement"), "{w:?}");
    }

    #[test]
    fn val_initializer_followed_by_literal_warns() {
        let w = warnings("fn f():\n    val y = 42 43\n    print y\n").expect("parses with a warning");
        assert_eq!(w.len(), 1, "{w:?}");
    }

    #[test]
    fn juxtaposed_literals_at_top_level_warn() {
        let w = warnings("42 43\n").expect("parses with a warning");
        assert_eq!(w.len(), 1, "{w:?}");
    }

    #[test]
    fn terminated_statements_do_not_warn() {
        let ok = [
            "fn f() -> i64:\n    val a = 1; val b = 2\n    a + b\n",
            "fn f(c: bool) -> i64:\n    if c:\n        1\n    else:\n        2\n",
            "fn f(c: bool) -> i64:\n    if c: return 1 else: return 2\n",
            "fn f(c: bool):\n    if c:\n        print 1\n    print 2\n",
            "fn f(xs: [i64]) -> i64:\n    var t = 0\n    for x in xs:\n        t = t + x\n    t\n",
            "fn f(n: i64) -> i64:\n    match n:\n        case 1: 10\n        case _: 20\n",
            "fn main():\n    print 1\n",
            "fn test(m: u64):\n    asm volatile:\n        \"csrr {0}, mcause\"\n        out(reg) m\n",
        ];
        for src in ok {
            assert_eq!(warnings(src), Some(Vec::new()), "no warning expected: {src:?}");
        }
    }
}
