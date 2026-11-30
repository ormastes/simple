//! SFFI (Foreign Function Interface) for RuntimeValue operations.
//!
//! This module provides C-compatible SFFI functions for interacting with the Simple
//! runtime from compiled code. The module is organized into logical submodules:
//!
//! ## Phase 1: Core Value Operations ✅
//! - `value_ops` - Value creation, extraction, and type checking
//! - `memory` - Raw memory allocation and pointer conversion
//! - `equality` - Value equality comparison
//!
//! ## Phase 2: Hashing & Concurrency ✅
//! - `hash` - Hash functions (SHA1, SHA256, XXHash)
//! - `concurrent` - Concurrent data structures (Arena, Map, Queue, Stack, Pool, TLS)
//!
//! ## Phase 3: I/O & Runtime Services ✅
//! - `interpreter_bridge` - Interpreter call/eval handlers for hybrid execution
//! - `error_handling` - Runtime error reporting (function/method not found)
//! - `contracts` - Design by Contract checking (pre/post conditions, invariants)
//! - `io_capture` - Stdout/stderr capture and mock stdin for testing
//! - `io_print` - Print functions with capture support and stdin input
//!
//! ## Phase 4: Math Functions ✅
//! - `math` - Mathematical functions (trig, hyperbolic, logarithmic, power, rounding)
//!
//! ## Phase 5: Time & Timestamp Functions ✅
//! - `time` - Time functions and timestamp operations (current time, component extraction, arithmetic)
//!
//! ## Phase 6: File I/O & Path Operations ✅
//! - `file_io` - File system operations (read/write, copy, remove, stat, mmap, path manipulation)
//!
//! ## Phase 7: Environment & Process Operations ✅
//! - `env_process` - Environment variables, process execution, platform detection, coverage probes
//!
//! ## Phase 8: Atomic Operations ✅
//! - `atomic` - Atomic operations (AtomicBool, AtomicInt, AtomicFlag, Once)
//!
//! ## Phase 9: Synchronization Primitives ✅
//! - `sync` - Synchronization (Condvar, RwLock helpers, Thread-Local Storage, threading utilities)
//!
//! ## Phase 10A: Utility Functions ✅
//! - `utils` - Utilities (Base64 encode/decode, FNV hash)
//!
//! ## Phase 10B: PyTorch/ML Integration ✅
//! - `pytorch` - PyTorch operations (tensors, autograd, layers, optimizers, JIT, ONNX, distributed)
//!
//! ## Phase 11: Runtime Configuration ✅
//! - `config` - Runtime configuration (macro trace, debug mode)
//!
//! ## Phase 12: Regular Expressions ✅
//! - `regex` - Regular expression operations (match, find, capture, replace, split)
//!
//! ## Refactoring Complete! ✅
//! All SFFI functions have been extracted from sffi_legacy.rs into organized, tested modules.
//!
//! All SFFI functions use `#[no_mangle]` and `extern "C"` for C compatibility.

// Phase 1: Core value operations
pub mod equality;
pub mod ordered_key;
pub mod capture_text;
pub mod memory;
pub mod value_ops;

// Phase 2: Hashing & concurrency
pub mod concurrent;
pub mod hash;

// Phase 3: I/O & runtime services
pub mod contracts;
pub mod error_handling;
pub mod interpreter_bridge;
pub mod io_capture;
pub mod io_print;

// Phase 4: Math functions
pub mod math;

// Phase 5: Time & timestamp functions
pub mod time;

// Phase 6: File I/O & path operations
pub mod file_io;
pub mod file_lock_owned_v2;
pub mod privdrop_v1;

// Phase 7: Environment & process operations
pub mod env_process;
pub mod bounded_win_https;

// Phase 7B: Dynamic function pointer calls
pub mod dyncall;

// Phase 8: Atomic operations
pub mod atomic;

// Phase 9: Synchronization primitives
pub mod sync;

// Phase 10A: Utility functions
pub mod utils;

// Phase 10B: PyTorch/ML integration
//
// The legacy RuntimeValue-based PyTorch SFFI exports overlapping `rt_torch_*`
// symbols with the canonical handle-based runtime in `value::torch`. Keep it
// out of the default runtime build until the ABI overlap is resolved.

// Phase 11: Runtime configuration
pub mod config;

// Phase 12: Regular expressions
#[cfg(feature = "runtime-regex")]
pub mod regex;
#[cfg(not(feature = "runtime-regex"))]
pub mod regex_stub;

// Phase 13: Sandbox operations
pub mod sandbox;

// Phase 14: Random number generation
pub mod random;

// Phase 15: Resource registry for leak detection
pub mod resource_registry;

// Phase 16: Package management operations
pub mod package;

// Phase 17: Cryptographic comparison
pub mod crypto_compare;

// Phase 18: WebSocket masking
pub mod ws_mask;

// Phase 19: Signature verification (RSA-SHA256, Ed25519)
pub mod signature;

// Phase 20: Curve25519 DH key exchange
pub mod dh;

// Re-export all public SFFI functions for backward compatibility
// Phase 1
pub use equality::*;
pub use ordered_key::*;
pub use capture_text::*;
pub use memory::*;
pub use value_ops::*;

// Phase 2
pub use concurrent::*;
pub use hash::*;

// Phase 3
pub use contracts::*;
pub use error_handling::*;
pub use interpreter_bridge::*;
pub use io_capture::*;
pub use io_print::*;

// Phase 4
pub use math::*;

// Phase 5
pub use time::*;

// Phase 6
pub use file_io::*;

// Phase 7
pub use env_process::*;
pub use bounded_win_https::rt_win_https_get_bounded_v1;
pub use bounded_win_https::{rt_win_https_stream_open_v1, rt_win_https_stream_read_v1, rt_win_https_stream_close_v1};

// Phase 7B
pub use dyncall::*;

// Phase 8
pub use atomic::*;

// Phase 9
pub use sync::*;

// Phase 10A
pub use utils::*;

// Phase 11
pub use config::*;

// Phase 12
#[cfg(feature = "runtime-regex")]
pub use regex::*;
#[cfg(not(feature = "runtime-regex"))]
pub use regex_stub::*;

// Phase 13
pub use sandbox::*;

// Phase 14
pub use random::*;

// Phase 15
pub use resource_registry::*;

// Phase 16
pub use package::*;

// Phase 17
pub use crypto_compare::*;

// Phase 18
pub use ws_mask::*;

// Phase 19
pub use signature::*;

// Phase 20
pub use dh::*;
