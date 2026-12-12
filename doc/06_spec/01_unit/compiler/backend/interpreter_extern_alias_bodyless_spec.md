# Extern aliases in the pure-Simple compiler

This specification follows a declaration through the pure-Simple parser, HIR, MIR, and HIR interpreter. It covers todos 1128, 1138, and 1141. [Executable SPipe specification](../../../../../test/01_unit/compiler/backend/interpreter_extern_alias_bodyless_spec.spl)

| Scenario | Expected behavior |
| --- | --- |
| Declare a body-less alias using a positional target, named target, or extern keyword | HIR marks it as external and retains the declared runtime link symbol. |
| Call an alias from the declaring module | MIR calls the atomic runtime targets. |
| Call an alias from an importing module | MIR uses the same runtime targets across the module boundary. |
| Declare an alias with a non-runtime ABI kind | The function keeps its declared name. |
| Execute imported atomic aliases | Creating a counter at 5 and adding 2 yields 7. |
| Shadow a glob-imported alias with a local function | Calling the local function with 2 returns 42. |
| Call a bodied runtime declaration directly and through a renamed import | The Simple body adds 40 to each argument. Calls with 1 and 2 sum to 83. MIR contains two calls to that body. |
| Stack two runtime attributes | The first attribute supplies the runtime target. |
| Make a body-less alias public | Its HIR declaration retains the runtime target. |
| Retarget a private alias | Its HIR interface digest changes. |
| Change only the source attribute | The source interface digest changes. |
