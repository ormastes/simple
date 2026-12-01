# Ownership

- Implementation and merge owner: root Codex, isolated sparse work branch based
  on `release/1.0.0`; preserve unrelated sessions and dirty shared files.
- Architecture and final source reviewer: user-requested Astra, high effort.
- Lower-model sidecars: N/A.
- Shared helper names and invariants are recorded in the detail design.
  Scenarios call production owners directly; no placeholder helper passes.
- Full CPU/OS execution qualification requires retained target runs and remains
  separate from host-independent source edits.
