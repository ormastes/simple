# Native nested integer array update mixed tagged and raw values

Status: open. Observed on the admitted AArch64 Stage 2 compiler at source pin `38cb1016a31f`, SHA-256 `c7c151462a203bc700d3793c65e917b6df0119efa54a058dccf486c3707b05a0`. The build used LLVM, the hosted C runtime, and a source base of `b897ed510bdb1e93850cfe831d5110ff4a7ba2ed` with the initial task-ready index change.

The native ready-selection fixture reselected an already completed row after dispatching two independent tasks. Both manifest orders reproduced the failure. At that point the selected row was `SUCCEEDED` and its ready leaf read zero.

The failing index update assigned a nested integer array expression in a struct. The observed shape was `next.counts[node] = next.counts[node] + delta`, where `counts` has type `[i64]` and `delta` is `-1`. Disassembly of the loop showed `rt_array_get` followed by an integer add and `rt_array_set`. GDB observed the root word change from `0x108` to `0x107` and the leaf from `0x8` to `0x7`, which is raw subtraction from tagged values. The expected tagged words for 32 and 0 were `0x100` and `0x0`.

Reading the array entry into a local annotated `i64` before arithmetic restored correct ready selection on the same producer. The resulting native probe passed both manifest orders and the cache, retry, failure, and recovery cases.

Retained binaries and logs are in `/tmp/simple-ready-scan.eZiiCu/`, including the failing `ready_scan_candidate` and diagnostic `ready_scan_final`. A standalone minimized reproduction and verification with a current producer remain pending.
