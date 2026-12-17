# JS Bytecode Register Writeback and Option None Prevention Specification

> Tests covering `JsInterpreter.lookup_global_value`, `EnvironmentStack.get_var` `None` return semantics, and bytecode register writeback (`_bc_unbox` / `_bc_copy_reg`).

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# JS Bytecode Register Writeback and Option None Prevention Specification

## Scenarios

### JS engine Option None and bytecode register writeback

#### returns Option None instead of nil from lookup_global_value and env_stack.get_var

- Create a fresh JsInterpreter without globals registered
- Verify missing lookups return true for .is_none()

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create a fresh JsInterpreter without globals registered")
var interp = JsInterpreter.new(JsLogger.new("option-none-prev", LogLevel.Error))
step("Verify missing lookups return true for .is_none()")
expect(interp.lookup_global_value("Proxy").is_none()).to_equal(true)
expect(interp.env_stack.get_var(interp.global_env, "MissingName").is_none()).to_equal(true)
```

</details>

#### preserves JS_BC_THIS, arguments, and register copies in bytecode-compiled functions

- Execute a bytecode-eligible function and method receiver via JsInterpreter
   - Expected: out equals `ok:9`

<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Execute a bytecode-eligible function and method receiver via JsInterpreter")
var interp = JsInterpreter.new(JsLogger.new("bc-unbox-prev", LogLevel.Error))
expect(interp.bytecode.enabled).to_equal(true)
val stmts = js_parse_program_subset(
    "function add_two(a, b) { var sum = a + b; return sum; } " +
    "var obj = { prefix: 'ok:', fmt: function(x) { return this.prefix + x; } }; " +
    "obj.fmt(String(add_two(4, 5)));"
)
val res = interp.execute(stmts)
expect(res.is_ok()).to_equal(true)
var out = ""
match res.unwrap():
    case JsValue.String(s): out = s
    case _: out = ""
expect(out).to_equal("ok:9")
```

</details>

</details>
