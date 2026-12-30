//! The TLS engine (src/lib/nogc_sync_mut/tls_engine/engine.spl) is backed by
//! OpenSSL in the C runtime (runtime_https_openssl_core.c). This runtime has
//! none: every call is a failure by the contract, never an empty success, so
//! `TlsEngineConfig` answers "TLS is not available in this runtime".

use crate::value::RuntimeValue;

#[no_mangle]
pub extern "C" fn rt_tls_engine_config_server(
    _cert_path: RuntimeValue,
    _key_path: RuntimeValue,
    _alpn: RuntimeValue,
) -> i64 {
    -1
}

#[no_mangle]
pub extern "C" fn rt_tls_engine_config_client(
    _trust_path: RuntimeValue,
    _server_name: RuntimeValue,
    _alpn: RuntimeValue,
) -> i64 {
    -1
}

#[no_mangle]
pub extern "C" fn rt_tls_engine_config_free(_config: i64) -> bool {
    false
}

#[no_mangle]
pub extern "C" fn rt_tls_engine_new(_config: i64) -> i64 {
    -1
}

#[no_mangle]
pub extern "C" fn rt_tls_engine_free(_engine: i64) -> bool {
    false
}

#[no_mangle]
pub extern "C" fn rt_tls_engine_feed(_engine: i64, _cipher: RuntimeValue) -> i64 {
    -1
}

#[no_mangle]
pub extern "C" fn rt_tls_engine_take(_engine: i64) -> RuntimeValue {
    RuntimeValue::NIL
}

#[no_mangle]
pub extern "C" fn rt_tls_engine_read(_engine: i64, _max_bytes: i64) -> RuntimeValue {
    RuntimeValue::NIL
}

#[no_mangle]
pub extern "C" fn rt_tls_engine_write(_engine: i64, _plain: RuntimeValue) -> i64 {
    -1
}

#[no_mangle]
pub extern "C" fn rt_tls_engine_finish(_engine: i64, _what: i64) -> bool {
    false
}

#[no_mangle]
pub extern "C" fn rt_tls_engine_number(_engine: i64, _what: i64) -> i64 {
    -1
}

#[no_mangle]
pub extern "C" fn rt_tls_engine_name(_engine: i64, _what: i64) -> RuntimeValue {
    RuntimeValue::NIL
}
