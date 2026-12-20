# Hosted entry compiler identity

The Unix hosted LLVM linker selects its C driver before compiling runtime objects and preparing the entry object. Driver classification uses the first three stdout lines of its version probe. The entry-object cache key uses the complete trimmed stdout, including vendor build suffixes. Both observations can share the same successful version query within a compiler process. The entry cache retains its existing query for paths discovered through other routes. Strict mode continues to bypass the entry cache.

The clang-only specification uses a counting tool, a fourth-line vendor suffix and an opaque wrapper whose fourth line names clang. The first two check a single probe and complete identity. The opaque wrapper checks the classification boundary.

On this host, twelve paired and twelve single version probes through an instrumented wrapper around Ubuntu clang took median 50.01 ms and 27.00 ms, respectively. The wrapper recorded 24 and 12 invocations. Clang also produced an ELF executable from C source. This subprocess control measures the identity query alone.

TODO: Run the committed POSIX specification on an admitted producer and record the fresh-project wall clock against a prewarmed dependency cache.
