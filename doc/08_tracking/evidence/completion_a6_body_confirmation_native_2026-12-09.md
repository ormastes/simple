# A6 messenger confirmation body binding: scoped native receipt

The DevHub send probe remains a policy-gated stub in this lane. The pure gate now accepts the current body as an input, verifies the confirmation target/room/body digest, and rejects empty receipt identity/confirmer and non-OK policy code. It uses `sha256:` plus SHA-256 of exact UTF-8 bytes; legacy unversioned receipt digests require reconfirmation. This does not authenticate the confirmer, provide a durable single-use grant, or send a message. The CLI continues to construct its local probe receipt and passes the current body into the gate.

Actual native diagnostic at source `2baafb5541afbbaaf1a6c50d96a9765f659bc569`, entry `test/fixtures/devhub/messenger_body_confirmation/main.spl`; production policy/CLI, SSpec, fixture and design bytes identical in rebased tree `7d1c2532efd` (release base `c2ddc1fcd77a58614b9a1b267fbfef42b9a3e176`).

- Producer: admitted attempt-six Stage 2 SHA-256 `11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464` (diagnostic producer, not installed SDK qualification).
- `native-build --source src/app --source src/lib --entry test/fixtures/devhub/messenger_body_confirmation/main.spl --entry-closure --runtime-bundle core-c-bootstrap --threads 2`, then execute artifact. Build and run exit 0.
- Binary SHA-256 `dff712c44f9512af3ce2b3043ba7e494f668abdd03ac37d257e238ea81ca6d7d`; build log `b9d90119526f488019abd75eabaff4c88ee21a3d2818b9972be91828e610064c`; run log `f83d7691f6f9adbab6f2e7adeeb52a4a1e7eca1d7bab3c6d9e974472e1bc1f8c`.
- Executed independent ASCII and mixed UTF-8/newline SHA-256 vectors, valid matching receipt, changed body rejection, legacy digest rejection, missing confirmer/receipt ID and non-OK policy rejection, read-only source precedence. Output `PASS messenger confirmation: SHA-256, exact body, structural receipt and read-only precedence; no send`.

The direct fixture constructs typed target data and calls production policy; no provider is contacted. Installed SSpec execution, actual verified user binding and durable intent, two-client room history/reconnect, approved sender and remote acknowledgement remain open.
