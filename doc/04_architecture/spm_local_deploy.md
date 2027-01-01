# Local SPM deployment boundary

A POSIX process owns a private stdin/stdout request stream and handles one request at a time. The CLI shares the same dispatcher. No listener, persistence queue or credentials cross that stream. Only the operator can provision adapters under the private home directory. Per-target directory locks serialize independent calls. The dispatcher checks ownership, permissions, link count and file type before spawning the trusted adapter with a clean environment. Only the adapter knows provider credential formats and release destinations.

A target can fail independently. The dispatcher never retries submissions. A crash may leave a lock and an uncertain provider result. Reconcile local and provider receipts before recovering. See the [operations guide](../05_design/spm_local_deploy.md).
