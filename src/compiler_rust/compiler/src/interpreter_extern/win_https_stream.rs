//! Raw tuple-carrier bridges; use the same interpreter Value::Int convention
//! as rt_tuple_new/get/len, not an independently re-encoded typed response.
use crate::error::CompileError;
use crate::value::Value;
use simple_runtime::value::{rt_array_new, rt_array_push, rt_array_free, rt_string_new, rt_string_free};
use simple_runtime::value::sffi::bounded_win_https;
use simple_runtime::RuntimeValue;

struct Arguments {
    texts: Vec<RuntimeValue>,
    arrays: Vec<RuntimeValue>,
}
impl Drop for Arguments {
    fn drop(&mut self) {
        for value in self.arrays.drain(..) {
            rt_array_free(value);
        }
        for value in self.texts.drain(..) {
            rt_string_free(value);
        }
    }
}
impl Arguments {
    fn text(&mut self, value: &Value) -> Result<RuntimeValue, CompileError> {
        let Value::Str(text) = value else {
            return Err(CompileError::runtime("HTTPS stream requires text"));
        };
        let value = rt_string_new(text.as_ptr(), text.len() as u64);
        if value.is_nil() {
            return Err(CompileError::runtime("HTTPS stream text allocation failed"));
        }
        self.texts.push(value);
        Ok(value)
    }
}
fn integer(args: &[Value], index: usize) -> Result<i64, CompileError> {
    args.get(index)
        .ok_or_else(|| CompileError::runtime("HTTPS stream missing argument"))?
        .as_int()
}
pub fn open(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 4 {
        return Err(CompileError::runtime("HTTPS stream open requires four arguments"));
    }
    let mut owned = Arguments {
        texts: Vec::new(),
        arrays: Vec::new(),
    };
    let url = owned.text(&args[0])?;
    let address = owned.text(&args[1])?;
    let headers = match &args[2] {
        Value::Array(items) | Value::FrozenArray(items) => items,
        _ => return Err(CompileError::runtime("HTTPS stream headers must be an array")),
    };
    if headers.len() > 1024 {
        return Err(CompileError::runtime("HTTPS stream header count limit"));
    }
    let array = rt_array_new(headers.len() as u64);
    if array.is_nil() {
        return Err(CompileError::runtime("HTTPS stream header allocation failed"));
    }
    owned.arrays.push(array);
    for item in headers.iter() {
        let text = owned.text(item)?;
        if !rt_array_push(array, text) {
            return Err(CompileError::runtime("HTTPS stream header allocation failed"));
        }
    }
    let value = bounded_win_https::rt_win_https_stream_open_v1(url, address, array, integer(args, 3)?);
    Ok(Value::Int(value.to_raw() as i64))
}
pub fn read(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 3 {
        return Err(CompileError::runtime("HTTPS stream read requires three arguments"));
    }
    let value = bounded_win_https::rt_win_https_stream_read_v1(integer(args, 0)?, integer(args, 1)?, integer(args, 2)?);
    Ok(Value::Int(value.to_raw() as i64))
}
pub fn close(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime("HTTPS stream close requires one argument"));
    }
    Ok(Value::Bool(bounded_win_https::rt_win_https_stream_close_v1(integer(
        args, 0,
    )?)))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn stream_facade_unboxes_registered_runtime_tuple_handle_words() {
        use std::collections::HashMap;
        use crate::value::Env;
        let mut env = Env::new();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let methods = HashMap::new();
        let handler = super::super::EXTERN_DISPATCH
            .get("rt_value_unbox_int")
            .expect("facade dependency must be registered");
        // Scalar carrier test, not authorization to use these numbers as leases.
        for expected in [-1, 65, ((u32::MAX as i64) << 6) + 32] {
            let tuple = simple_runtime::value::rt_tuple_new(1);
            assert!(simple_runtime::value::rt_tuple_set(
                tuple,
                0,
                RuntimeValue::from_int(expected)
            ));
            let field =
                super::super::conversion::rt_tuple_get_fn(&[Value::Int(tuple.to_raw() as i64), Value::Int(0)]).unwrap();
            let decoded = handler(&[field], &mut env, &mut functions, &mut classes, &enums, &methods).unwrap();
            assert!(matches!(decoded, Value::Int(actual) if actual == expected));
        }
    }
    #[test]
    fn invalid_handles_return_raw_tuple_errors_and_never_eof() {
        let Value::Int(raw) = read(&[Value::Int(-1), Value::Int(1), Value::Int(1)]).unwrap() else {
            panic!("raw carrier");
        };
        let tuple = RuntimeValue::from_raw(raw as u64);
        assert_eq!(simple_runtime::value::rt_tuple_len(tuple), 2);
        let error = simple_runtime::value::rt_tuple_get(tuple, 1);
        assert!(simple_runtime::value::rt_string_len(error) > 0);
        assert!(matches!(close(&[Value::Int(-1)]).unwrap(), Value::Bool(false)));
    }
}
