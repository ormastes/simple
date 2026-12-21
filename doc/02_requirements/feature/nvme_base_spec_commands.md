# NVMe Base-Spec Command Requirements

The selected baseline is the must-have NVMe command floor requested for
production firmware evidence.

- REQ-001: Identify Controller and Identify Namespace must report usable controller and namespace data.
- REQ-002: IO completion and submission queues must support legal create/delete order and reject missing or busy queue bindings.
- REQ-003: Read, Write Zeroes, DSM Trim, and Flush command semantics must pass the firmware self-checks.
- REQ-004: Get/Set Features, Get Log Page, Format NVM, and firmware command guards must pass.
- REQ-005: Reserved-field, namespace, Abort, and backpressure guards must fail closed.

## REQ-NVME-TYPED-QUEUE-001

The host-side configuration API for REQ-002 uses distinct nominal types for
queue ID and queue depth. The public symbol is `configure_queue` in
[`nvme_queue_config.spl`](../../../examples/09_embedded/simpleos_nvme_fw/fw/nvme_queue_config.spl).
The contract applies to the public Simple type surface. The release qualification
route uses the admitted full CLI and managed file-to-object LLVM backend with
stub fallback disabled.

| Acceptance criterion | Required result | `focused-api` case |
| --- | --- | --- |
| `AC-NVME-TYPED-QUEUE-01` | `configure_queue(QueueId(value: 7), QueueDepth(value: 64))` builds and the client prints `queue 7 64` after verifying command encoding and the queue limits. | `nvme_queue_config_valid` |
| `AC-NVME-TYPED-QUEUE-02` | Swapped `QueueDepth` and `QueueId` values are rejected at the call with the expected nominal-type diagnostic. Neither an executable nor a program-entry marker is produced. | `nvme_queue_config_swapped` |
| `AC-NVME-TYPED-QUEUE-03` | Raw integers are rejected at the call with the expected diagnostic. Neither an executable nor a program-entry marker is produced. | `nvme_queue_config_raw` |

The [client fixture](../../../test/fixtures/unit_native/queue_client.spl) imports
the public symbol and writes the entry marker before the call. The
[managed test driver](../../../scripts/check/check-typed-queue-incremental.cjs)
creates the named cases and checks their source spans and artifacts. Use the
[managed typed queue procedure](../../03_plan/language/language_reference_acceptance_completion.md#managed-typed-queue-execution)
to retain checker output, managed build logs, the job receipt and the verified
evidence bundle. Acceptance credit requires an admitted receipt with these
exact case results, bound to the candidate revision and toolchain. The links and
offline fixture checks contribute zero execution credit.

The same procedure's `focused-local` case `suffix` calls
`configure_queue(7_qid, 64_qdepth)` in the
[local fixture](../../../test/fixtures/unit_native/typed_queue.spl), where both
suffixes are declared in the calling module. The `focused-api` positive case
exercises the imported types through their explicit constructors.

