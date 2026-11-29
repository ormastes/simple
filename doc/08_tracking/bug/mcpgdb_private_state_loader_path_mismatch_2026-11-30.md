# MCPGDB safe loader reads a different state path from its private writer

Source finding on `28f09071a16c2151a689966b5db8858bef30fd4a`; native reproduction is UNRUN.

`src/app/mcpgdb/state.spl:155` writes state under
`mcpgdb_private_root_v1() + "/mcpgdb_state_" + sanitize_state_segment(cwd()) + ".txt"`.
`src/app/mcpgdb/state_loader.spl:23` instead reads
`"/tmp/mcpgdb_state_" + sanitize_state_segment(cwd()) + ".txt"`.

Native runners call `load_persisted_state_safe()`, which resets in-memory state
and reads that shared temporary path. Consequently, they cannot reload their
own private writes and may observe another invocation's stale state for the same
working directory. Windows resident workspace/session handlers avoid this loader;
their acceptance cannot establish Linux private-state persistence.

This defect is not repaired by the separate backend-probe dispatch change.
The native offline checker must preserve its fresh-private-workspace assertions.
A proper regression needs two isolated private roots, actual write/reload
roundtrips, and an unrelated shared `/tmp` sentinel that remains unobserved and
unchanged. No persistence PASS or central fixing claim is asserted here.
