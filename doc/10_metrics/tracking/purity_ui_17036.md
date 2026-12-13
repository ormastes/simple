# Core purity and UI isolation verification

Linux x86-64, [reviewed source](https://github.com/ormastes/simple/pull/17036) at `da36ec6cfcbcb81fdd6fe9070f4fcf73c07bfc76`. The Simple examples used the compiler-library interpreter. Native, MCP and ARM64 execution were outside this evidence.

## check-core-lib-purity.shs

Runner SHA-256 `dbcbfe2b1c5e451c0f0aaaff4e864e1c51fa2a198e16bb600e538697a22deb40`

```text
core_purity_files_scanned=1805
core_purity_baselined=11
core_purity_current=11
core_purity_ok=true
PASS — 1805 file(s) scanned, 0 new, 0 stale
```

## c_parser_preprocess_spec.spl

Runner SHA-256 `a46ddd4379e5249e9c30e37046bcdb3cb5a9a61b44454b6bf66dd57fef1c458d`

```text
  ✓ keeps nested branches within their parent and updates active constants
  ✓ substitutes whole identifiers outside comments and quoted literals
  ✓ reports invalid nesting
  ✓ requires an explicit root and refuses parent traversal
  ✓ shares include guards across bounded local header reads
5 examples, 0 failures
  ✓ resolves nested constants and leaves the caller's table untouched
  ✓ rejects unsupported conditions without emitting either alternative
  ✓ stops mutual recursion and preserves the next independent line
3 examples, 0 failures
```

## import_c_defines_spec.spl

Runner SHA-256 `a46ddd4379e5249e9c30e37046bcdb3cb5a9a61b44454b6bf66dd57fef1c458d`

```text
  ✓ preprocessor accepts initial_defines parameter
  ✓ initial defines are copied into active define table
  ✓ CImportDefine carries name and value for forwarding
  ✓ build_define_map converts CImportDefine list to map
4 examples, 0 failures
  ✓ handles #ifdef with define table lookup
  ✓ handles #ifndef as inverse of #ifdef
  ✓ keeps nested skipped branches inactive
  ✓ evaluates defined() in #if conditions
4 examples, 0 failures
  ✓ collects defines during preprocessing
  ✓ detects integer values in defines
  ✓ extracts macro names and values
  ✓ flags unsupported function-like macros without substituting their bodies
4 examples, 0 failures
  ✓ expands defines as whole-word identifiers
  ✓ checks word boundaries before and after match
  ✓ recognizes digits and underscores inside identifiers
3 examples, 0 failures
  ✓ handles #include with file resolution
  ✓ recursively preprocesses included files
  ✓ reports error for missing includes
  ✓ handles line continuation with backslash
4 examples, 0 failures
```

## c_parser_reader_spec.spl

Runner SHA-256 `a46ddd4379e5249e9c30e37046bcdb3cb5a9a61b44454b6bf66dd57fef1c458d`

```text
  ✓ propagates the reader, root and macros across nested active includes
  ✓ rejects invalid relative paths before dispatch and propagates reader errors
  ✓ stops cycles at the include depth limit
3 examples, 0 failures
```

## check-ui-backend-isolation.shs

Runner SHA-256 `1eea26bb702cf546c5f138e3110045d40370499a6772fb1bc88c48a42fe3191b`

```text
ui_backend_isolation_checked=589
ui_backend_isolation_baselined=26
ui_backend_isolation_current=26
ui_backend_isolation_new=0
ui_backend_isolation_ok=true
PASS — 589 UI files checked, 0 new violations
```

## interpreter_backend_state_spec.spl

Runner SHA-256 `a46ddd4379e5249e9c30e37046bcdb3cb5a9a61b44454b6bf66dd57fef1c458d`

```text
  ✓ updates the shared breakpoint owner and clears it on detach
1 example, 0 failures
```

## UI scanner controls

```text
PASS — check-ui-backend-isolation: selftest 9/9 fixtures correct
```
