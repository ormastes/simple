# SJ repository lease generations

All participating writers use the same private repository root and trust its directory ancestry. A clean upgrade requires old writers to stop. Existing occupied or incomplete lease directories require offline inspection. Recovery has no timeout that can evict a running writer.

| Operation | Condition for acknowledgement |
| --- | --- |
| Acquire | The owner creates `.sj/lease` with exclusive mode-0700 mkdir. It writes the human label and the SHA-256 digest of fresh, checked 128-bit OS entropy to two exclusive files. It synchronizes both files, the leaf and its parent, then checks the complete marker bytes. The caller receives the generation secret. |
| Perform held work | The caller retains the secret through its final mutation. Helpers that accept an existing generation check both marker files against its digest. All work under a generation must complete before its owner releases it. |
| Release | After validating both files, the caller must successfully unlink the generation-specific claim before touching shared names. Exactly one releaser can win that unlink. It removes the shared marker and the empty leaf nonrecursively, then synchronizes the parent. The caller can acknowledge its release even when a successor has acquired the leaf. |

The checked entropy provider supplies fresh generation secrets. Reused labels have no authority. The on-disk marker and claim contain only the digest, label and format version. The trusted directory assumption covers intermediate path components and cooperating writers through each operation. An unexpected child can keep the directory occupied after a failed release. An I/O or synchronization failure after taking or consuming a claim requires reconciliation before callers can assume the mutation completed.

The legacy label-only acquire and release entry points return an error without mutating the repository. Read-only occupancy and label observations remain available. This owner uses the selected native provider’s exclusive mkdir, file and directory synchronization, and nonrecursive remove operations. Windows execution and crash/power-loss qualification remain open.

The native fixture launches independent processes in a newly allocated private checkout. Its controls cover simultaneous acquisitions and duplicate releases, repeated labels with distinct generations, stale and wrong handles, corrupted markers, durable-marker byte comparison, and retention of an unexpected child. The fixture can be run against an independently produced executable. [Fixture harness](../../../../test/fixtures/scv/sj_lease_generation/run.shs)
