# Native pool callback results

The self-host compiler accepts `SIMPLE_NATIVE_POOL_I64_RETURN_ABI=1` for diagnostic builds with the hosted ELF C runtime. It opts in capturing, zero-argument callbacks whose declared return type is signed 64-bit integer. This setting participates in native module and full-build cache identity.

The producer references two versioned symbols. The pool supplies `rt_pool_native_i64_0_abi_v1()` and the core supplies `rt_core_closure_new_native_i64_0_v1(entry, capture_count, pool_abi)`. The constructor records the result convention in a reserved closure-header byte. The pool reads it while submitting the original retained closure. An opted-in task delivers its signed result directly. The original constructor continues to select tagged result decoding.

An older core or pool cannot link an object using the new pair. The retained Rust core supports the original boxed callback route. Rust-owned and pure-Simple closure constructors have no opt-in capability. Builds using the default compiler settings keep their existing entry convention.

The retained diagnostic compiler returned eight wrong totals in 36 A16 cases. A component relink of its seven typed constructor references against the paired hosted C providers returned all 36 expected totals. An integrated build from the changed compiler source remains unverified.
