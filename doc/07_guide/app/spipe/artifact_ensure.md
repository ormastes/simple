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

## Sharing reservations between processes

Pass the same ledger path and namespace to every command. Use a dedicated, trusted local directory where only cooperating writers can change files.

```sh
spipe artifact ensure --ledger ./desktop.sdn --ns DEMO --feature desktop \
  --owner ui --purpose input --request-key keyboard --mode provisional
spipe artifact settle --ledger ./desktop.sdn --ns DEMO --id PROV-ui-0001
```

A new ledger starts at online sequence 42. In this example settlement returns `REQ-DEMO-0042` with the original provisional ID as an alias. Retrying settlement returns the existing allocation. For an ensure retry, reuse the same feature, kind and request key.

The CLI stores an SDN event table, replays it under an exclusive sibling lock and replaces the ledger after each new event. The file is limited to 1 MiB. Ledger fields cannot contain double quotes, backslashes or ASCII control characters. Keep the namespace fixed. A ledger has no preallocated leases, so use online or provisional mode.

When a caller already knows the canonical repository-relative path, pass
`--expected-path PATH` with `artifact ensure --ledger PATH`. The CLI compares
the supplied string with the allocator's exact canonical path before writing
an event. A mismatch returns `artifact: expected path mismatch` and leaves the
ledger unchanged. This option also applies when retrying an existing request.

If the ledger is busy, retry the same operation after the writer exits. A crash can leave a `.lock` file. Verify that no writer is active before removing a stale lock. Preserve the ledger when investigating read or sync failures. Recreating it can reuse IDs.

Without `--ledger`, each invocation uses a fresh allocator. IDs from these calls can collide, and a later process cannot settle them. In-process clients can pass the allocator state returned by `spipe_artifact_ensure_v1` into `spipe_settle_provisional_v1` and retain the updated state.
