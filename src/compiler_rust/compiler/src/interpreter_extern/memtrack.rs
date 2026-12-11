//! Memory-tracker extern functions (`spl_memtrack_*`).
//!
//! The C runtime (`src/runtime/runtime_memtrack.c`) is linked into the seed
//! through the runtime crate. Native builds call these symbols directly; the
//! interpreter had no dispatch entry for them, so any interpreted code that
//! reached the tracker died with `unknown extern function`. These handlers
//! forward to the same C functions.

use crate::error::CompileError;
use crate::value::Value;

use super::common::arg_extract::get_int;

extern "C" {
    fn spl_memtrack_enable();
    fn spl_memtrack_disable();
    fn spl_memtrack_is_enabled() -> i32;
    fn spl_memtrack_snapshot() -> i64;
    fn spl_memtrack_live_count() -> i64;
    fn spl_memtrack_live_bytes() -> i64;
    fn spl_memtrack_reset();
    fn spl_memtrack_count_since(snapshot_id: i64) -> i64;
    fn spl_memtrack_bytes_since(snapshot_id: i64) -> i64;
    fn spl_memtrack_clear_listener();
}

pub fn memtrack_enable(_args: &[Value]) -> Result<Value, CompileError> {
    unsafe { spl_memtrack_enable() };
    Ok(Value::Nil)
}

pub fn memtrack_disable(_args: &[Value]) -> Result<Value, CompileError> {
    unsafe { spl_memtrack_disable() };
    Ok(Value::Nil)
}

pub fn memtrack_is_enabled(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(unsafe { spl_memtrack_is_enabled() } as i64))
}

pub fn memtrack_snapshot(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(unsafe { spl_memtrack_snapshot() }))
}

pub fn memtrack_live_count(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(unsafe { spl_memtrack_live_count() }))
}

pub fn memtrack_live_bytes(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(unsafe { spl_memtrack_live_bytes() }))
}

pub fn memtrack_reset(_args: &[Value]) -> Result<Value, CompileError> {
    unsafe { spl_memtrack_reset() };
    Ok(Value::Nil)
}

pub fn memtrack_count_since(args: &[Value]) -> Result<Value, CompileError> {
    let id = get_int(args, 0, "spl_memtrack_count_since")?;
    Ok(Value::Int(unsafe { spl_memtrack_count_since(id) }))
}

pub fn memtrack_bytes_since(args: &[Value]) -> Result<Value, CompileError> {
    let id = get_int(args, 0, "spl_memtrack_bytes_since")?;
    Ok(Value::Int(unsafe { spl_memtrack_bytes_since(id) }))
}

pub fn memtrack_clear_listener(_args: &[Value]) -> Result<Value, CompileError> {
    unsafe { spl_memtrack_clear_listener() };
    Ok(Value::Nil)
}
