# Runtime object cache publication

Cold POSIX runtime compilation publishes each newly compiled object into a cache keyed by the runtime inputs. Both the worker pool and serial compiler path use `runtime_c_cache_publish_object_v1`. The previous implementation materialized each object as a Simple byte array before writing the staging file.

Use the existing exclusive, no-follow copy primitive to stream bytes into the private staging file. Require a nonempty source and an equal staged length before renaming. An occupied staging name belongs to another operation. After a successful copy the publisher owns cleanup if size validation or rename fails.

The filesystem spec exercises binary contents, an occupied staging path, missing and empty inputs, and a directory blocking the final rename. The existing cache key and link input selection continue to determine reuse. TODO: measure cold publication time and peak memory on a representative native build before claiming an end-to-end speedup.
