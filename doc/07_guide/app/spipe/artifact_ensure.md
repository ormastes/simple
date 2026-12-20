# SPipe artifact allocation on release/1.0.0

Use the CLI to inspect a proposed artifact path and its SDN metadata.

```sh
spipe artifact ensure --feature linux-app-compat --kind requirement \
  --owner test --purpose host-cli-lifecycle --request-key smoke \
  --ns LSMOKE --mode provisional
```

The result includes a stable ID, a human ID, the canonical document path, a section anchor and a template ID. Check the exit status before reading the SDN.

## Kind selection

Omitting `--kind` selects `requirement`. Use either `--kind design` or `--kind=design` once. Empty, unknown and repeated values fail before allocation.

Supported names are `draft`, `research`, `requirement`, `ac`, `acceptance_spec`, `architecture`, `design`, `manual`, `unit_spec`, `integration_spec`, `rtl_spec`, `bug` and `formal`.

## Limits of a CLI invocation

Each invocation starts with an empty allocator. Separate commands can issue the same ID for different requests. Do not use this CLI alone to reserve unique IDs across processes. In particular, a later `artifact settle --id PROV-test-0001 --ns LSMOKE` cannot see the provisional entry from the example.

Within one process, pass the allocator state returned by `spipe_artifact_ensure_v1` into `spipe_settle_provisional_v1`. Keep the updated state after settlement. Leased allocation also requires state with an available lease for the owner.
