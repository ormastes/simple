//! Interpreter-mode `rt_tls_engine_*`. The seed has no OpenSSL, and its runtime
//! refuses every call (runtime/src/value/tls_engine.rs). The same answers here,
//! so that a program reads "TLS is not available in this runtime" from
//! `TlsEngineConfig` instead of an unknown-extern error.

use crate::error::CompileError;
use crate::value::Value;

/// A handle, a byte count or a number: none.
pub fn refuse_number(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(-1))
}

/// Free or finish: no such handle.
pub fn refuse_flag(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Bool(false))
}

/// Bytes or text of an engine that does not exist.
pub fn refuse_value(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Nil)
}
