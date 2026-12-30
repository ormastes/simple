# Extension lifecycle reference model

The model uses two owners, at most two generations per owner, three request
identities, and two shared admission credits. Preparation and publication are
separate. Replacing or closing an owner leaves in-flight lease credits charged
until cancellation or completion. The guarded completion checks the generation
that originally accepted the request.

The guarded configuration checks publication, credit and lease conservation,
at-most-once commit, freshness at commit time, and eventual settlement of
admitted requests. Settlement assumes weak fairness of completion or
cancellation for each pending request. It places no wall-clock bound on either.
The mutant disables only the generation check on completion.

Run from this directory using the project's pinned TLA+ tools release.

```sh
java -Xmx512m -cp "$TLA2TOOLS_JAR" tlc2.TLC -workers 1 \
  -metadir /tmp/extension-lifecycle-guarded -config guarded.cfg ExtensionLifecycle.tla
java -Xmx512m -cp "$TLA2TOOLS_JAR" tlc2.TLC -workers 1 \
  -metadir /tmp/extension-lifecycle-mutant -config mutant.cfg ExtensionLifecycle.tla
```

TLC 2.19 from v1.7.4 checked 4,773 reachable states and all three temporal
branches of the guarded model. The mutant exited with code 12 and a
`FreshCommit` counterexample. This is evidence for the finite reference
contract. It does not exercise OS delivery, provider cleanup, or the deployed
ExtensionHost.
