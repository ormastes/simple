# Stage 2 loses the callable type of a Result payload

The standalone DevHub registry fixture at
`01c5d47a799f373e00f2de536a33337d38428b10` returns a function type alias
through `Result<DevHubProjectBindingResolverV1, text>`. Its loader returns
an indexed lookup closure. The consumer checks for an error, unwraps the
result and calls the returned function with an authority store and selector.

Native build with the admitted Stage 2 executable
`11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464`,
two workers, `--entry-closure` and `--runtime-bundle core-c-bootstrap`
exited 1. The exact source entry is
`test/fixtures/devhub/project_binding_registry/main.spl`. MIR reported
`unsupported Result unwrap payload type: payload is other, not a tuple`
at line 22, column 20, and `indirect callable lacks a proven function signature`
at line 25, column 17 on the first lookup. The fixture never linked or ran.

The retained local argv, log and process exit are under
`/home/yoon/dev/simple-completion-a3-project-binding-native-20261209/cycle1-function-alias/`.
A native compiler regression should require that a captured callable returned
as an aliased Result payload can be unwrapped and invoked with its declared
parameter and return types. A named resolver holding a typed read callback
allows the project-binding owner to keep the validated index private.
