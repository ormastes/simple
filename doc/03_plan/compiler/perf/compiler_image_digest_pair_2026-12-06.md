# Compiler executable digest reuse

A retained Linux compiler (SHA-256 765d694965b856596ce25116f7609f4fa373f72aec81d6690592d984b4af143b) emitted a 1,784-byte object from two fresh files totaling 129 bytes. In a private empty cache, both coordinator and worker hashed their own 66,650,728-byte executable three times. The six open stacks referred to the same device and inode as the running image. The trace counts opens and samples SHA execution. A byte counter and current release wall-time comparison remain pending.

| Process | Milliseconds after process start | Hash caller |
|---|---:|---|
| Coordinator | 56 | io_runtime.file_hash_sha256_or_empty |
| Coordinator | 316 | file_ops.file_hash_sha256 |
| Coordinator | 572 | native_build_compiler_executable_hash_uncached |
| Worker | 10 | file_ops.file_hash_sha256 |
| Worker | 890 | native_build_compiler_executable_hash_uncached |
| Worker | 1142 | native_build_running_image_hash |

The historical raw evidence is in the Windows workspace directory C:/dev/wt-perf/frontend-retained-phase-1206. Files owner-stacks.log and selfopens-{919,951}.log identify the callers. buckets.log attributes 114 of 135 coordinator CPU samples before closure publication to SHA-256 compression. Instrumentation and process startup contribute to wall times. Current release already has separate in-process role memos and a sealed persistent memo.

## Binding a digest to a file

In src/compiler/80.driver/driver_build/incremental.spl, the persistent writer hashes a pathname, then stats the pathname again to populate a row. Replacement between these operations can publish the old digest with the new object's metadata. The hosted hash API returns only the digest. The descriptor snapshot API takes an already open file. The private simple_core read helper does not expose the descriptor from the hosted hash operation.

On Linux with Python 3.11+, run python3 scripts/check/fixtures/compiler_image_digest_pair_linux.py. This Linux mechanism control opens the running ELF and a selected name, checks descriptor identity, replaces the selected name and hashes through the still-open descriptor. The alternate file, missing name and directory exercise rejection paths. The printed hash identifies the interpreter executing the fixture.

## Production acceptance

1. On a selected-compiler cache miss, open both role descriptors with atomic close-on-exec. Check regular-file identity, size and change metadata before hashing. Compute one real digest from the selected descriptor and repeat the checks on both descriptors. Keep the handles open throughout. Resolve any /proc/self/fd path inside the holding process.
2. Publish the measured descriptor's metadata with its digest. If the selected path changed, skip publication under that path. Preserve separate authority and fallback behavior for alternate executables, unavailable descriptors and other platforms. Preserve persistent memo seal and time-window validation. Never share a coordinator's memo with its worker by inheritance of a digest string alone.
3. Exercise replacement before open, between open and hash, and after hash. Exercise in-place changes on writable alternate inputs, symlink and hardlink aliases, rejected inputs, independent processes and concurrent publication. Verify existing warm-cache hits and bit-identical object output. Compare hash reads and end-to-end elapsed times on the same current compiler and inputs before claiming a speedup.
