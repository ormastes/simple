# Text registration under allocation pressure

REQ-RT-REGISTRATION-PRESSURE requires both hosted concat entry points to identify which registration operation failed. A successful payload allocation can precede a failure in the session ownership list, transient ownership list, or immortal pointer registry.

The Linux hosted ABI suite runs the native clone contract fixture in child processes. For both entry points the fixture injects failure, compares the entire panic message, checks registry cardinality, and requires exit 101. Successful clones must remain readable after the source is freed. The system specification invokes this suite from the repository root.

## Open bootstrap investigation

The retained RC68 worker record reports producer SHA-256 35ca37211f484d4cc687e0f0242daced83627add92d88a89ffefdcb66cb7c26f at source 8dd47263. The worker exited after surface freeze with peak commit 34,557,140 KiB and a generic registration panic. Its historical logs cannot identify the failing registration operation.

TODO: On the next scheduled independent MSVC MIR worker run with this runtime, record the producer hash, precise panic message, worker peak commit, and available system commit at failure. Revisit allocation policy once evidence identifies the owner.
