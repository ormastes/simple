# Select a server and retain controller intent

Source: `test/03_system/app/orchestrator/feature/server_contexts_spec.spl`.
Manually authored companion. **4/4 PASS** on Windows x64 (`Microsoft Windows NT 10.0.26300.0`, 2026-11-29) under the Rust bootstrap seed interpreter (`simple-local-20261129a.exe --mode=interpreter`); not self-hosted native qualification.

The application selects the same server and credential reference for Simple
and Orchestrator, selects a separate local Caret override, and projects the
agent's explicit container address. The actual Caret remote dispatcher
refuses a local selection before reading the gateway request. An explicit
SSH alias reaches the bounded input read. Progress and cancel on an idle
dispatcher leave transport unopened. An unresolved native SSH exit
remains a failure across cleanup turns. The controller scenario initializes a real private state root,
submits the AgentSession fixture through the typed gateway, inspects its UID,
records cancellation using the original source digest, and inspects the retained
cancelled state. It asserts that metadata submission is not execution authority
and requested cancellation is not observed process termination.

No SSH endpoint, container, runtime process or signed successful dispatch is
claimed by this scenario. Native SSH and Linux/Windows container receipts remain
required. The private test root is retained as inspectable evidence.
