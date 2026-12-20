//! Error Recovery and Helpful Diagnostics
//!
//! This module provides:
//! - Detection of common mistakes from other languages
//! - "Did you mean?" suggestions
//! - Warnings for verbose/unnecessary syntax
//! - Helpful error messages for newcomers

use crate::error::ParseError;
use crate::token::{NamePattern, Span, Token, TokenKind};

/// Common programming mistakes from other languages
#[derive(Debug, Clone, PartialEq)]
pub enum CommonMistake {
    // Python-style
    PythonDef,   // def instead of fn
    PythonTrue,  // True instead of true
    PythonFalse, // False instead of false
    PythonElif,  // elif is correct (not else if)

    // Rust-style
    RustLetMut,    // let mut instead of var
    RustFnMut,     // fn(&mut self) instead of me fn()
    RustLifetime,  // 'a lifetime syntax not supported
    RustMacro,     // macro! syntax
    RustTurbofish, // ::<T> instead of <T>

    // Java/C++ style
    JavaPublicClass, // public class instead of pub class
    JavaVoid,        // void instead of no return type
    JavaNew,         // new Type() instead of Type {}
    JavaThis,        // this instead of self
    CppTemplate,     // template<T> instead of <T>
    CppNamespace,    // namespace instead of mod

    // TypeScript/JavaScript
    TsFunction,      // function instead of fn
    TsConst,         // const instead of val
    TsLet,           // let instead of val (warn if immutable)
    TsInterface,     // interface instead of trait
    TsArrowFunction, // => in function definition

    // C-style
    CSemicolon, // unnecessary semicolons
    CTypeFirst, // int x instead of val x: i32

    // Generic mistakes
    MissingColon,        // Missing : before type/block
    WrongBrackets,       // [] instead of <> for generics
    ExplicitSelf,        // (self) parameter when implicit
    VerboseReturnType,   // -> Type when type inference works
    SemicolonAfterBlock, // }; instead of }

    // Colon-specific mistakes
    MissingCommaInArgs,      // func(x: 10 y: 20) → func(x: 10, y: 20)
    MissingColonBeforeBlock, // fn foo() \n → fn foo(): \n
    DictInsteadOfStruct,     // {x: 10} when Point(x: 10) intended
    MissingIndentAfterColon, // fn foo(): \n no indent
    WrongIndentLevel,        // Inconsistent indentation
}

impl CommonMistake {
    /// Get helpful error message for this mistake
    pub fn message(&self) -> String {
        match self {
            // Python
            Self::PythonDef => "Use 'fn' to define functions in Simple, not 'def'.\n\
                 \n\
                 Python:  def add(a, b):\n\
                 Simple:  fn add(a, b):"
                .to_string(),
            Self::PythonTrue | Self::PythonFalse => "Use lowercase 'true' and 'false' in Simple.\n\
                 \n\
                 Python:  if True:\n\
                 Simple:  if true:"
                .to_string(),
            Self::PythonElif => "'elif' is the correct syntax in Simple (not 'else if').\n\
                 \n\
                 Python:  elif x > 0:\n\
                 Simple:  elif x > 0:  # elif is built-in"
                .to_string(),

            // Rust
            Self::RustLetMut => "Use 'var' for mutable variables, 'val' for immutable.\n\
                 \n\
                 Rust:    let mut x = 5;\n\
                 Simple:  var x = 5     # mutable\n\
                          val y = 10    # immutable (preferred)"
                .to_string(),
            Self::RustFnMut => "Use 'me' keyword for mutable methods, 'self' is implicit.\n\
                 \n\
                 Rust:    fn update(&mut self) {}\n\
                 Simple:  me update():  # 'me' keyword, self implicit"
                .to_string(),
            Self::RustLifetime => "Simple doesn't use Rust-style lifetime annotations.\n\
                 Reference capabilities (mut/iso) handle memory safety instead."
                .to_string(),
            Self::RustTurbofish => "Use <T> syntax directly, not ::<T>.\n\
                 \n\
                 Rust:    vec.collect::<Vec<_>>()\n\
                 Simple:  vec.collect<Vec<T>>()"
                .to_string(),
            Self::RustMacro => "Simple uses '@' for macros, not '!'.\n\
                 \n\
                 Rust:    println!(\"hello\");\n\
                 Simple:  @println(\"hello\")"
                .to_string(),

            // Java/C++
            Self::JavaPublicClass => "Use 'pub class' or 'pub struct' in Simple.\n\
                 \n\
                 Java:    public class Point {}\n\
                 Simple:  pub class Point:  # or 'pub struct Point:'"
                .to_string(),
            Self::JavaVoid => "Omit return type for void functions in Simple.\n\
                 \n\
                 Java:    void print(String s) {}\n\
                 Simple:  fn print(s: String):  # no return type"
                .to_string(),
            Self::JavaNew => "Use struct literal syntax instead of 'new'.\n\
                 \n\
                 Java:    Point p = new Point(1, 2);\n\
                 Simple:  val p = Point { x: 1, y: 2 }"
                .to_string(),
            // Do NOT recommend a bare `x = value` here. Inside a method body a
            // bare `field = value` does not assign the receiver's field -- it is
            // rejected as an unresolved/invalid assignment, and before that guard
            // landed it silently minted a shadowing local. `self` is implicit in
            // the PARAMETER LIST only, never in field access.
            // See doc/08_tracking/bug/interp_implicit_self_field_assignment_silent_noop_2026-07-17.md
            Self::JavaThis => "Use 'self' instead of 'this'. Field access keeps the 'self.' prefix.\n\
                 \n\
                 Java:    this.x = value;\n\
                 Simple:  self.x = value  # 'self' is implicit only in the parameter list"
                .to_string(),
            Self::CppTemplate => "Generic parameters come after the name in Simple.\n\
                 \n\
                 C++:     template<typename T> class Vec {};\n\
                 Simple:  struct Vec<T>:"
                .to_string(),
            Self::CppNamespace => "Use 'mod' for modules instead of 'namespace'.\n\
                 \n\
                 C++:     namespace math {}\n\
                 Simple:  mod math:"
                .to_string(),

            // TypeScript/JavaScript
            Self::TsFunction => "Use 'fn' to define functions in Simple.\n\
                 \n\
                 TypeScript:  function add(a, b) {}\n\
                 Simple:      fn add(a, b):"
                .to_string(),
            Self::TsConst => "Use 'val' for immutable variables in Simple.\n\
                 \n\
                 TypeScript:  const x = 5;\n\
                 Simple:      val x = 5"
                .to_string(),
            Self::TsLet => "Use 'val' for immutable or 'var' for mutable variables.\n\
                 \n\
                 TypeScript:  let x = 5;  // could be reassigned\n\
                 Simple:      val x = 5   // immutable (preferred)\n\
                              var y = 5   // mutable"
                .to_string(),
            Self::TsInterface => "Use 'trait' instead of 'interface' in Simple.\n\
                 \n\
                 TypeScript:  interface Named {}\n\
                 Simple:      trait Named:"
                .to_string(),
            Self::TsArrowFunction => "Use ':' for function bodies, '=>' is for lambdas.\n\
                 \n\
                 TypeScript:  const add = (a, b) => a + b;\n\
                 Simple:      val add = \\a, b: a + b  # lambda uses backslash"
                .to_string(),

            // C-style
            Self::CSemicolon => "Semicolons are optional in Simple (only needed for same-line statements).\n\
                 \n\
                 C:       int x = 5;\n\
                 Simple:  val x = 5  # no semicolon needed"
                .to_string(),
            Self::CTypeFirst => "Type comes after the variable name in Simple.\n\
                 \n\
                 C:       int x = 5;\n\
                 Simple:  val x: i32 = 5  # type after name\n\
                          val x = 5       # or use type inference"
                .to_string(),

            // Generic
            Self::MissingColon => "Function and block definitions require ':' before the body.\n\
                 \n\
                 Missing: fn foo()\n\
                 Correct: fn foo():"
                .to_string(),
            Self::WrongBrackets => "Use angle brackets <> for generic types (not square brackets).\n\
                 \n\
                 Old:     List[T]\n\
                 New:     List<T>  # industry standard"
                .to_string(),
            Self::ExplicitSelf => "The 'self' parameter is implicit in methods. Don't write it.\n\
                 \n\
                 Explicit:  fn get_x(self) -> i32:  # redundant\n\
                 Implicit:  fn get_x() -> i32:      # self is automatic"
                .to_string(),
            Self::VerboseReturnType => "Return type can be inferred. Only specify when needed for clarity.\n\
                 \n\
                 Verbose:  fn add(a: i32, b: i32) -> i32: a + b\n\
                 Concise:  fn add(a: i32, b: i32): a + b  # return type inferred"
                .to_string(),
            Self::SemicolonAfterBlock => "Don't use semicolons after block closures.\n\
                 \n\
                 Wrong:  if x > 0: { ... };\n\
                 Right:  if x > 0: { ... }"
                .to_string(),

            // Colon-specific
            Self::MissingCommaInArgs => "Missing comma between function arguments.\n\
                 \n\
                 Wrong:  func(x: 10 y: 20)\n\
                 Right:  func(x: 10, y: 20)"
                .to_string(),
            Self::MissingColonBeforeBlock => "Missing colon before function or block body.\n\
                 \n\
                 Wrong:  fn foo()\n\
                 Right:  fn foo():"
                .to_string(),
            Self::DictInsteadOfStruct => "Use struct literal syntax for struct initialization.\n\
                 \n\
                 Dict:    {x: 10, y: 20}\n\
                 Struct:  Point(x: 10, y: 20)  # or Point { x: 10, y: 20 }"
                .to_string(),
            Self::MissingIndentAfterColon => "Missing indentation after colon.\n\
                 \n\
                 Wrong:  fn foo():\n\
                 return 42\n\
                 Right:  fn foo():\n\
                     return 42"
                .to_string(),
            Self::WrongIndentLevel => "Inconsistent indentation level.\n\
                 \n\
                 Use consistent indentation (4 spaces or tabs)."
                .to_string(),
        }
    }

    /// Get suggested fix
    pub fn suggestion(&self) -> String {
        match self {
            Self::PythonDef => "Replace 'def' with 'fn'".to_string(),
            Self::PythonTrue => "Replace 'True' with 'true'".to_string(),
            Self::PythonFalse => "Replace 'False' with 'false'".to_string(),
            Self::PythonElif => "'elif' is correct - use it instead of 'else if'".to_string(),
            Self::RustLetMut => "Use 'var' instead of 'let mut'".to_string(),
            Self::RustMacro => "Use '@' for macros instead of '!'".to_string(),
            Self::RustFnMut => "Use 'me' keyword instead of '&mut self' parameter".to_string(),
            Self::JavaPublicClass => "Use 'pub class' or 'pub struct'".to_string(),
            Self::JavaVoid => "Omit the return type (-> Type) for void functions".to_string(),
            Self::JavaNew => "Use struct literal: Type { field: value }".to_string(),
            Self::JavaThis => "Replace 'this.' with 'self.' (keep the prefix on field access)".to_string(),
            Self::TsFunction => "Replace 'function' with 'fn'".to_string(),
            Self::TsConst => "Replace 'const' with 'val'".to_string(),
            Self::TsLet => "Use 'val' (immutable) or 'var' (mutable)".to_string(),
            Self::TsInterface => "Replace 'interface' with 'trait'".to_string(),
            Self::MissingColon => "Add ':' before the function body".to_string(),
            Self::WrongBrackets => "Use <> instead of [] for generics".to_string(),
            Self::ExplicitSelf => "Remove the 'self' parameter (it's implicit)".to_string(),
            Self::VerboseReturnType => "Consider omitting return type (type inference works)".to_string(),
            Self::CTypeFirst => "Use 'val' or 'var' with type after name".to_string(),
            Self::MissingCommaInArgs => "Insert missing comma between arguments".to_string(),
            Self::MissingColonBeforeBlock => "Add ':' before the function body".to_string(),
            Self::DictInsteadOfStruct => "Use struct literal: Type(field: value) or Type { field: value }".to_string(),
            Self::MissingIndentAfterColon => "Add indentation after colon".to_string(),
            Self::WrongIndentLevel => "Fix indentation level".to_string(),
            Self::RustLifetime => "Remove the lifetime annotation ('a) — Simple has no lifetime syntax".to_string(),
            Self::RustTurbofish => "Use <T> directly instead of ::<T>".to_string(),
            Self::CppTemplate => "Put generic parameters after the name: Name<T>, not template<T>".to_string(),
            Self::CppNamespace => "Use 'mod' instead of 'namespace'".to_string(),
            Self::TsArrowFunction => "Use ':' for function bodies; '=>' is for lambdas only".to_string(),
            Self::CSemicolon => "Remove the semicolon (optional in Simple except for same-line statements)".to_string(),
            Self::SemicolonAfterBlock => "Remove the semicolon after the closing brace".to_string(),
        }
    }

    /// Severity this mistake is reported at.
    ///
    /// Single source of truth. `parser_impl::core` (initial token) and
    /// `parser_helpers::advance` (every subsequent token) both classify the
    /// same detections and previously carried byte-identical copies of this
    /// `match`, which could silently diverge. Both now call this.
    pub fn hint_level(&self) -> ErrorHintLevel {
        match self {
            // Errors for wrong keywords/syntax
            Self::PythonDef
            | Self::PythonTrue
            | Self::PythonFalse
            | Self::RustLetMut
            | Self::JavaPublicClass
            | Self::JavaVoid
            | Self::JavaNew
            | Self::JavaThis
            | Self::TsFunction
            | Self::TsConst
            | Self::TsInterface
            | Self::CppNamespace
            | Self::CppTemplate
            | Self::CTypeFirst
            | Self::MissingColon => ErrorHintLevel::Error,

            // Warnings for verbose but valid syntax
            Self::VerboseReturnType
            | Self::ExplicitSelf
            | Self::WrongBrackets
            | Self::CSemicolon
            | Self::SemicolonAfterBlock => ErrorHintLevel::Warning,

            // Info for style preferences
            Self::TsLet | Self::RustFnMut => ErrorHintLevel::Info,

            // Hints for advanced features
            Self::RustLifetime | Self::RustMacro | Self::RustTurbofish | Self::TsArrowFunction | Self::PythonElif => {
                ErrorHintLevel::Hint
            }

            // Colon-specific mistakes
            Self::MissingCommaInArgs
            | Self::MissingColonBeforeBlock
            | Self::DictInsteadOfStruct
            | Self::MissingIndentAfterColon
            | Self::WrongIndentLevel => ErrorHintLevel::Error,
        }
    }
}

/// Detect common mistakes from token sequences
pub fn detect_common_mistake(current: &Token, previous: &Token, next: Option<&Token>) -> Option<CommonMistake> {
    detect_common_mistake_lookahead(current, previous, next, None)
}

/// Same detection with one extra token of lookahead.
///
/// `after_next` is the token following `next`. Only the `identifier[Type` rule
/// uses it, and only to tell a GENERIC APPLICATION apart from an INDEX whose key
/// happens to start with a capital letter. Callers that cannot supply it pass
/// `None`, which preserves the original (over-eager) behaviour.
pub fn detect_common_mistake_lookahead(
    current: &Token,
    previous: &Token,
    next: Option<&Token>,
    after_next: Option<&Token>,
) -> Option<CommonMistake> {
    // Check for Python-style 'def'.
    //
    // `def` is NOT a Simple keyword, so it is a perfectly legal identifier — e.g.
    // `var def = GenericTypeDef.new(name)` in
    // src/compiler_rust/lib/std/src/verification/lean/auto_gen.spl. Firing on the
    // bare token flagged those uses as Python-isms. Python's `def` is always
    // immediately followed by the function NAME (`def add(a, b):`), so require an
    // identifier in `next` before reporting. Same spirit as the `void`/`new`
    // position guards below.
    if current.lexeme == "def"
        && matches!(current.kind, TokenKind::Identifier { .. })
        && matches!(next.map(|t| &t.kind), Some(TokenKind::Identifier { .. }))
    {
        return Some(CommonMistake::PythonDef);
    }

    // `None` is a valid Simple enum/unit variant, especially for Option<T>.
    // Without type information this recovery pass cannot distinguish Python
    // `None` from valid Simple code, so do not emit a common-mistake warning.
    if current.lexeme == "None" && matches!(current.kind, TokenKind::Identifier { .. }) {
        return None;
    }

    // Check for 'True' or 'False' (Python/Java)
    if current.lexeme == "True" && matches!(current.kind, TokenKind::Identifier { .. }) {
        return Some(CommonMistake::PythonTrue);
    }
    if current.lexeme == "False" && matches!(current.kind, TokenKind::Identifier { .. }) {
        return Some(CommonMistake::PythonFalse);
    }

    // Check for 'let mut' (Rust)
    if matches!(previous.kind, TokenKind::Let)
        && current.lexeme == "mut"
        && matches!(current.kind, TokenKind::Identifier { .. })
    {
        return Some(CommonMistake::RustLetMut);
    }

    // Check for 'public class' (Java)
    if current.lexeme == "public" && matches!(current.kind, TokenKind::Identifier { .. }) {
        if let Some(next_token) = next {
            if next_token.lexeme == "class" {
                return Some(CommonMistake::JavaPublicClass);
            }
        }
    }

    // Check for 'void' (Java/C++) - but NOT when used as a type annotation after ->
    // In Simple, -> void is a valid (but verbose) way to say "no return value"
    // Only flag Java-style "void foo()" pattern, not "fn foo() -> void"
    // The Arrow guard alone only covers a bare `-> void`. `void` is also a legal
    // Simple type in two more positions that this rule was flagging:
    //   * inside a generic argument list — `-> Result<void, FileError>` (previous
    //     is `<` or `,`), and
    //   * as a pointee — `*void` (previous is `*`), e.g.
    //     `fn sys_mmap(addr: *void, ...)` in std's file/__init__.spl.
    //   * as the unit VALUE in a call argument — `return Ok(void)` for a
    //     `Result<void, E>` function (previous is `(`).
    // Java's `void foo()` never has any of these to its left.
    if current.lexeme == "void"
        && matches!(current.kind, TokenKind::Identifier { .. })
        && !matches!(
            previous.kind,
            TokenKind::Arrow | TokenKind::Lt | TokenKind::Comma | TokenKind::Star | TokenKind::LParen
        )
    {
        return Some(CommonMistake::JavaVoid);
    }

    // Check for 'new' keyword (Java/C++) - but NOT when used as method/function name
    // In Simple, 'new' is a valid identifier for:
    // - Method names after dot (e.g., Type.new())
    // - Function names after fn keyword (e.g., fn new() or static fn new())
    // - Static method calls after :: (e.g., List::new())
    // - Variable names in patterns (e.g., val (saved_path, new, diff) = ...)
    // - After comma in destructuring (e.g., val (x, new, y) = ...)
    // - After opening paren in patterns (e.g., val (new, ...) = ...)
    // - After operators (e.g., is_new or new), comparison operators included
    //   (e.g. `old.raw == new.raw`) — this allow-list previously carried the
    //   arithmetic/logical operators only and missed every comparison, so
    //   `x == new.y` (and !=, <, >, <=, >=) raised a bogus JavaNew hint even
    //   though `x + new.y` did not. See
    //   doc/08_tracking/bug/java_new_hint_fires_after_comparison_operators_2026-09-13.md.
    // Only flag standalone 'new Type()' pattern as a mistake
    if matches!(current.kind, TokenKind::New)
        && !matches!(
            previous.kind,
            TokenKind::Dot
                | TokenKind::Fn
                | TokenKind::DoubleColon
                | TokenKind::Comma
                | TokenKind::LParen
                | TokenKind::Val
                | TokenKind::Var
                | TokenKind::Or
                | TokenKind::And
                | TokenKind::Assign
                | TokenKind::Plus
                | TokenKind::Minus
                | TokenKind::Star
                | TokenKind::Slash
                | TokenKind::Eq
                | TokenKind::NotEq
                | TokenKind::Lt
                | TokenKind::Gt
                | TokenKind::LtEq
                | TokenKind::GtEq
        )
        // Positive lookahead, mirroring the `function` check below: the Java
        // mistake is `new Type(...)`, so it is only a mistake when a TYPE NAME
        // follows. Without this, the previous-token denylist had to enumerate
        // every position `new` can legally appear in as an ordinary
        // identifier, and it silently missed several — `for new in [...]`
        // (previous = `for`), `new` as a loop/collection element, `f(new)`
        // after a non-listed token — turning a *hint* into a hard parse
        // failure for valid programs. Requiring the following token to be an
        // identifier keeps every real `new Type(...)` diagnosis and drops
        // exactly the false positives.
        && next.is_some_and(|token| matches!(token.kind, TokenKind::Identifier { .. }))
    {
        return Some(CommonMistake::JavaNew);
    }

    // Check for 'this' (Java/JavaScript)
    if current.lexeme == "this" && matches!(current.kind, TokenKind::Identifier { .. }) {
        return Some(CommonMistake::JavaThis);
    }

    // Check for JavaScript/TypeScript `function name`, while preserving
    // `function` as a valid Simple identifier in binders and field access.
    if current.lexeme == "function"
        && matches!(current.kind, TokenKind::Identifier { .. })
        && next.is_some_and(|token| matches!(token.kind, TokenKind::Identifier { .. }))
    {
        return Some(CommonMistake::TsFunction);
    }

    // Check for 'const' (TypeScript/JavaScript)
    if current.lexeme == "const" && matches!(current.kind, TokenKind::Identifier { .. }) {
        return Some(CommonMistake::TsConst);
    }

    // Check for 'interface' (TypeScript/Java). Only the declaration shape
    // `interface <Name>` is the mistake: `interface` is a legal Simple
    // identifier as a parameter/binder/argument name (`interface: i64` in
    // src/lib/nogc_sync_mut/io/linux_installed_supervisor_abi_v1.spl) and as a
    // dotted module-path segment (`use std.common.torch.interface.{...}`).
    // Positive lookahead, same principle as `namespace` below.
    if current.lexeme == "interface"
        && matches!(current.kind, TokenKind::Identifier { .. })
        && previous.lexeme != "."
        && next.is_some_and(|token| matches!(token.kind, TokenKind::Identifier { .. }))
    {
        return Some(CommonMistake::TsInterface);
    }

    // Check for 'namespace' (C++). A bare identifier named `namespace` is
    // valid Simple code (`val namespace = ...`, `ns.namespace.len()`), so only
    // flag the C++ mistake when a namespace NAME follows — the `namespace
    // math {}` shape. Positive lookahead, same principle as the `new` rule
    // above; without it every legitimate `namespace` identifier is a hard
    // Error-level parse failure (src/app/build/targets/action_identity.spl).
    if current.lexeme == "namespace"
        && matches!(current.kind, TokenKind::Identifier { .. })
        && next.is_some_and(|token| matches!(token.kind, TokenKind::Identifier { .. }))
    {
        return Some(CommonMistake::CppNamespace);
    }

    // Check for 'template<...>' (C++). A bare identifier named `template` is
    // valid Simple code, so only flag the C++ mistake when it is immediately
    // followed by '<' (the `template<T>` form).
    if current.lexeme == "template"
        && matches!(current.kind, TokenKind::Identifier { .. })
        && next.is_some_and(|n| matches!(n.kind, TokenKind::Lt))
    {
        return Some(CommonMistake::CppTemplate);
    }

    // Check for 'let' without 'mut' (TypeScript/JavaScript) - info level suggestion to use val/var
    if matches!(current.kind, TokenKind::Let) {
        // Only suggest if not followed by 'mut' (which is already handled above)
        if let Some(next_token) = next {
            if next_token.lexeme != "mut" {
                return Some(CommonMistake::TsLet);
            }
        } else {
            return Some(CommonMistake::TsLet);
        }
    }

    // NOTE: the `) =>` shape used to be reported here as
    // `CommonMistake::TsArrowFunction` ("'=>' is not used"). That is no longer
    // true: `() => e`, `(x) => e` and `(x, y) => e` are supported arrow-lambda
    // productions (see `try_arrow_lambda_from_paren_list`,
    // expressions/primary/collections.rs), and the documented syntax reference
    // uses the form. `) =>` matched EXACTLY the now-valid production and
    // nothing else, so the rule can only misfire on correct code; it is
    // removed rather than narrowed. The `TsArrowFunction` variant itself is
    // kept — it still carries the guidance text for the BARE `x => e` form,
    // which remains unimplemented in both parsers.
    // doc/08_tracking/bug/
    // seed_parser_arrow_lambda_block_expr_wrapped_return_type_2026-08-23.md

    // Check for wrong brackets in generics: identifier[
    //
    // `List[T]` (the mistake) and `dict[Key(...)]` / `arr[MAX_LEN]` (correct
    // index expressions) are lexically identical up to the capitalized name, so
    // the capital letter alone is NOT evidence. Two extra discriminators, both
    // cheap and both false-positive-only (they can suppress a report, never
    // create one):
    //
    //   * what follows the name -- a type list continues with `]` or `,`, while
    //     an index key continues with `(` (call / struct literal), `.`, `[`, an
    //     operator, and so on. `recovered_constants[SymbolId(id: idx)] = c` is
    //     the shape that made this fire 284 times in one run over the compiler.
    //   * the NAME shape -- SCREAMING_SNAKE_CASE is a constant, never a type
    //     parameter, so `buf[MAX_LEN]` is an index.
    //
    // With no `after_next` available the original behaviour is kept, so callers
    // that cannot look that far ahead are unaffected.
    if matches!(current.kind, TokenKind::LBracket) && matches!(previous.kind, TokenKind::Identifier { .. }) {
        if let Some(next_token) = next {
            if let TokenKind::Identifier { name, .. } = &next_token.kind {
                let capitalized = name.chars().next().is_some_and(|c: char| c.is_uppercase());
                let screaming_const = name.contains('_') && name.chars().all(|c: char| !c.is_lowercase());
                let closes_like_type_list = match after_next {
                    None => true,
                    Some(t) => matches!(t.kind, TokenKind::RBracket | TokenKind::Comma),
                };
                if capitalized && !screaming_const && closes_like_type_list {
                    return Some(CommonMistake::WrongBrackets);
                }
            }
        }
    }

    // Check for Rust turbofish: ::<
    if matches!(current.kind, TokenKind::Lt) && matches!(previous.kind, TokenKind::DoubleColon) {
        return Some(CommonMistake::RustTurbofish);
    }

    // Check for Rust macro syntax: identifier!
    if current.lexeme == "!"
        && matches!(current.kind, TokenKind::Not)
        && matches!(previous.kind, TokenKind::Identifier { .. })
    {
        return Some(CommonMistake::RustMacro);
    }

    // Check for C-style type-first declarations: int x, float y, etc.
    if let TokenKind::Identifier { name: type_name, .. } = &current.kind {
        // Common C/C++/Java type names
        let c_types = [
            "int", "uint", "float", "double", "char", "long", "short", "byte", "boolean", "void", "string", "String",
            "int8", "int16", "int32", "int64", "uint8", "uint16", "uint32", "uint64", "float32", "float64",
        ];

        if c_types.contains(&type_name.as_str()) {
            // Check if followed by identifier (likely a variable name)
            if let Some(next_token) = next {
                if matches!(next_token.kind, TokenKind::Identifier { .. }) {
                    return Some(CommonMistake::CTypeFirst);
                }
            }
        }
    }

    None
}

/// Warning levels for diagnostics
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ErrorHintLevel {
    Error,
    Warning,
    Info,
    Hint,
}

/// Diagnostic message with helpful information
#[derive(Debug, Clone)]
pub struct ErrorHint {
    pub level: ErrorHintLevel,
    pub message: String,
    pub span: Span,
    pub suggestion: Option<String>,
    pub help: Option<String>,
}

impl ErrorHint {
    pub fn error(message: String, span: Span) -> Self {
        Self {
            level: ErrorHintLevel::Error,
            message,
            span,
            suggestion: None,
            help: None,
        }
    }

    pub fn warning(message: String, span: Span) -> Self {
        Self {
            level: ErrorHintLevel::Warning,
            message,
            span,
            suggestion: None,
            help: None,
        }
    }

    pub fn with_suggestion(mut self, suggestion: String) -> Self {
        self.suggestion = Some(suggestion);
        self
    }

    pub fn with_help(mut self, help: String) -> Self {
        self.help = Some(help);
        self
    }

    /// Format diagnostic for display
    pub fn format(&self, source: &str) -> String {
        let level_str = match self.level {
            ErrorHintLevel::Error => "error",
            ErrorHintLevel::Warning => "warning",
            ErrorHintLevel::Info => "info",
            ErrorHintLevel::Hint => "hint",
        };

        let mut output = format!(
            "{}: {}\n  --> line {}:{}\n",
            level_str, self.message, self.span.line, self.span.column
        );

        // Show source line with caret
        if let Some(line) = source.lines().nth(self.span.line - 1) {
            output.push_str("   |\n");
            output.push_str(&format!("{:3} | {}\n", self.span.line, line));
            output.push_str(&format!("   | {}^\n", " ".repeat(self.span.column - 1)));
        }

        if let Some(ref suggestion) = self.suggestion {
            output.push_str(&format!("\nSuggestion: {}\n", suggestion));
        }

        if let Some(ref help) = self.help {
            output.push_str(&format!("\nHelp: {}\n", help));
        }

        output
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_python_def_detection() {
        let token = Token::new(
            TokenKind::Identifier {
                name: "def".to_string(),
                pattern: NamePattern::detect("def"),
            },
            Span::new(0, 3, 1, 1),
            "def".to_string(),
        );
        let prev = Token::new(TokenKind::Newline, Span::new(0, 0, 1, 1), "".to_string());

        // Python's `def` is always followed by the function NAME. This test used to
        // pass `None` for `next`; it now supplies that name, because PythonDef is
        // only reported in definition position (see the identifier regression test
        // below). Strengthened, not relaxed: the Python shape must still be caught.
        let name = ident_token("add");
        let mistake = detect_common_mistake(&token, &prev, Some(&name));
        assert_eq!(mistake, Some(CommonMistake::PythonDef));
    }

    /// Build a bare identifier token with the given lexeme.
    fn ident_token(name: &str) -> Token {
        Token::new(
            TokenKind::Identifier {
                name: name.to_string(),
                pattern: NamePattern::detect(name),
            },
            Span::new(0, name.len(), 1, 1),
            name.to_string(),
        )
    }

    /// `def` is not a Simple keyword, so it is a legal identifier. Regression for
    /// the suite rows on `var def = GenericTypeDef.new(name)` in
    /// src/compiler_rust/lib/std/src/verification/lean/auto_gen.spl, which were
    /// reported as Python-isms. Fails before the definition-position guard.
    #[test]
    fn test_def_as_identifier_is_not_a_python_mistake() {
        let def = ident_token("def");
        let var = Token::new(TokenKind::Var, Span::new(0, 3, 1, 1), "var".to_string());
        let assign = Token::new(TokenKind::Assign, Span::new(4, 5, 1, 5), "=".to_string());

        // `var def = ...` — assignment target, not a definition.
        assert_eq!(detect_common_mistake(&def, &var, Some(&assign)), None);
        // `def = def.add_nested_field(field)` — reassignment, prev is a newline.
        let nl = Token::new(TokenKind::Newline, Span::new(0, 0, 1, 1), "".to_string());
        assert_eq!(detect_common_mistake(&def, &nl, Some(&assign)), None);
    }

    /// `void` is a legal Simple type inside a generic argument list and behind a
    /// pointer sigil. Regression for the suite rows on
    /// `fn sys_munmap(...) -> Result<void, FileError>` and `addr: *void` in
    /// src/compiler_rust/lib/std/src/file/__init__.spl. Fails before the
    /// position guard, which previously excluded only a bare `-> void`.
    #[test]
    fn test_void_in_type_position_is_not_a_java_mistake() {
        let void = ident_token("void");
        let comma = Token::new(TokenKind::Comma, Span::new(0, 1, 1, 1), ",".to_string());

        for prev_kind in [
            TokenKind::Lt,
            TokenKind::Comma,
            TokenKind::Star,
            TokenKind::Arrow,
            TokenKind::LParen,
        ] {
            let prev = Token::new(prev_kind, Span::new(0, 1, 1, 1), "".to_string());
            assert_eq!(
                detect_common_mistake(&void, &prev, Some(&comma)),
                None,
                "void in a type position must not be flagged"
            );
        }
    }

    /// The positive cases must keep firing — the guards above narrow position,
    /// they must not disable either rule.
    #[test]
    fn test_java_void_declaration_still_detected() {
        let void = ident_token("void");
        let nl = Token::new(TokenKind::Newline, Span::new(0, 0, 1, 1), "".to_string());
        let name = ident_token("foo");
        assert_eq!(
            detect_common_mistake(&void, &nl, Some(&name)),
            Some(CommonMistake::JavaVoid)
        );
    }

    /// `new` is a legal Simple identifier after a comparison operator, not just
    /// after the arithmetic/logical ones. Regression for the suite rows on
    /// `if old.raw == new.raw:` in
    /// src/lib/nogc_async_mut/fs_driver/fat32_stub.spl, which turned a style
    /// hint into a hard parse ERROR and cost every importing spec its whole
    /// run. See
    /// doc/08_tracking/bug/java_new_hint_fires_after_comparison_operators_2026-09-13.md.
    #[test]
    fn test_new_after_comparison_operator_is_not_a_java_mistake() {
        let new_tok = Token::new(TokenKind::New, Span::new(0, 3, 1, 1), "new".to_string());
        let name = ident_token("raw");

        for prev_kind in [
            TokenKind::Eq,
            TokenKind::NotEq,
            TokenKind::Lt,
            TokenKind::Gt,
            TokenKind::LtEq,
            TokenKind::GtEq,
        ] {
            let prev = Token::new(prev_kind, Span::new(0, 1, 1, 1), "".to_string());
            assert_eq!(
                detect_common_mistake(&new_tok, &prev, Some(&name)),
                None,
                "`new` after a comparison operator must not be flagged"
            );
        }
    }

    /// The positive case must keep firing — the fix above narrows the
    /// allow-list, it must not disable the rule for the pattern it exists to
    /// catch.
    #[test]
    fn test_java_new_declaration_still_detected() {
        let new_tok = Token::new(TokenKind::New, Span::new(0, 3, 1, 1), "new".to_string());
        let nl = Token::new(TokenKind::Newline, Span::new(0, 0, 1, 1), "".to_string());
        let name = ident_token("Foo");
        assert_eq!(
            detect_common_mistake(&new_tok, &nl, Some(&name)),
            Some(CommonMistake::JavaNew)
        );
    }

    /// `interface` is a legal Simple identifier outside declaration position.
    /// Regression for `path: i64, interface: i64, member: i64` in
    /// src/lib/nogc_sync_mut/io/linux_installed_supervisor_abi_v1.spl:32, which
    /// was reported as "Replace 'interface' with 'trait'". See
    /// doc/08_tracking/bug/interface_param_name_flagged_as_common_mistake_2026-12-12.md.
    #[test]
    fn test_interface_as_identifier_is_not_a_ts_mistake() {
        let iface = ident_token("interface");
        let comma = Token::new(TokenKind::Comma, Span::new(0, 1, 1, 1), ",".to_string());
        let colon = Token::new(TokenKind::Colon, Span::new(0, 1, 1, 1), ":".to_string());
        let rparen = Token::new(TokenKind::RParen, Span::new(0, 1, 1, 1), ")".to_string());
        let dot = Token::new(TokenKind::Dot, Span::new(0, 1, 1, 1), ".".to_string());
        // parameter name, call argument, dotted module-path segment
        assert_eq!(detect_common_mistake(&iface, &comma, Some(&colon)), None);
        assert_eq!(detect_common_mistake(&iface, &comma, Some(&rparen)), None);
        assert_eq!(detect_common_mistake(&iface, &dot, Some(&dot)), None);
    }

    /// The TypeScript/Java declaration shape `interface Named` must still be caught.
    #[test]
    fn test_ts_interface_declaration_still_detected() {
        let iface = ident_token("interface");
        let nl = Token::new(TokenKind::Newline, Span::new(0, 0, 1, 1), "".to_string());
        let name = ident_token("Named");
        assert_eq!(
            detect_common_mistake(&iface, &nl, Some(&name)),
            Some(CommonMistake::TsInterface)
        );
    }

    /// `suggestion()` is what the compiler actually prints — `format!("Common
    /// mistake detected: {}", mistake.suggestion())` at
    /// parser_helpers.rs:92 and parser_impl/core.rs:157 — so a variant with no
    /// explicit arm in `suggestion()`'s match silently produced "Common
    /// mistake detected: See error message for details": an ERROR-severity
    /// diagnostic that names no mistake at all. 7 of 32 variants
    /// (RustLifetime, RustTurbofish, CppTemplate, CppNamespace,
    /// TsArrowFunction, CSemicolon, SemicolonAfterBlock) fell through the old
    /// `_ => "See error message for details"` wildcard. The wildcard is now
    /// removed entirely, so a FUTURE variant added without a `suggestion()`
    /// arm fails to COMPILE (match no longer exhaustive) rather than
    /// silently producing the useless generic text again — this test is a
    /// second, explicit guard for the same property. See
    /// doc/08_tracking/bug/common_mistake_generic_suggestion_fallback_2026-09-14.md.
    #[test]
    fn test_no_common_mistake_variant_has_the_generic_suggestion() {
        let all = [
            CommonMistake::PythonDef,
            CommonMistake::PythonTrue,
            CommonMistake::PythonFalse,
            CommonMistake::PythonElif,
            CommonMistake::RustLetMut,
            CommonMistake::RustFnMut,
            CommonMistake::RustLifetime,
            CommonMistake::RustMacro,
            CommonMistake::RustTurbofish,
            CommonMistake::JavaPublicClass,
            CommonMistake::JavaVoid,
            CommonMistake::JavaNew,
            CommonMistake::JavaThis,
            CommonMistake::CppTemplate,
            CommonMistake::CppNamespace,
            CommonMistake::TsFunction,
            CommonMistake::TsConst,
            CommonMistake::TsLet,
            CommonMistake::TsInterface,
            CommonMistake::TsArrowFunction,
            CommonMistake::CSemicolon,
            CommonMistake::CTypeFirst,
            CommonMistake::MissingColon,
            CommonMistake::WrongBrackets,
            CommonMistake::ExplicitSelf,
            CommonMistake::VerboseReturnType,
            CommonMistake::SemicolonAfterBlock,
            CommonMistake::MissingCommaInArgs,
            CommonMistake::MissingColonBeforeBlock,
            CommonMistake::DictInsteadOfStruct,
            CommonMistake::MissingIndentAfterColon,
            CommonMistake::WrongIndentLevel,
        ];
        for m in &all {
            let s = m.suggestion();
            assert_ne!(
                s, "See error message for details",
                "{:?} has no specific suggestion() arm",
                m
            );
        }
    }

    #[test]
    fn test_mistake_messages() {
        let mistake = CommonMistake::PythonDef;
        let msg = mistake.message();
        assert!(msg.contains("Use 'fn'"));
        assert!(msg.contains("not 'def'"));
    }
}
