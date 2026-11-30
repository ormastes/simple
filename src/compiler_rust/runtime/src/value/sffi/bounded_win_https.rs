//! Rust-runtime owner for the bounded Windows HTTPS ABI.
//!
//! WinHTTP retains system certificate/hostname verification. The caller's IPv4
//! address pins transport resolution while the URL host remains the TLS/HTTP
//! authority. Redirects, cookies, implicit proxies, unbounded reads and retries
//! are deliberately absent. The C twin lives in runtime_native.c.

use crate::value::collections::{rt_string_new, rt_tuple_new, rt_tuple_set};
use crate::value::RuntimeValue;

struct Reply {
    status: i64,
    headers: String,
    body: Vec<u8>,
}

fn reply_value(result: Result<Reply, String>) -> RuntimeValue {
    let (status, headers, body, error) = match result {
        Ok(reply) => (reply.status, reply.headers, reply.body, String::new()),
        Err(error) => (-1, String::new(), Vec::new(), error),
    };
    let tuple = rt_tuple_new(5);
    if tuple.is_nil() {
        return RuntimeValue::NIL;
    }
    let body = unsafe { super::file_io::file_ops::bytes_to_runtime_array(&body) };
    if body.is_nil() {
        return RuntimeValue::NIL;
    }
    let values = [
        RuntimeValue::from_int(status),
        rt_string_new(b"".as_ptr(), 0), // C bounded GET also omits reason text.
        rt_string_new(headers.as_ptr(), headers.len() as u64),
        body,
        rt_string_new(error.as_ptr(), error.len() as u64),
    ];
    for (index, value) in values.into_iter().enumerate() {
        if value.is_nil() || !rt_tuple_set(tuple, index as u64, value) {
            return RuntimeValue::NIL;
        }
    }
    tuple
}

/// Five-field binary HTTP response, identical to the C bounded-provider ABI.
#[no_mangle]
pub extern "C" fn rt_win_https_get_bounded_v1(
    url: RuntimeValue,
    address: RuntimeValue,
    headers: RuntimeValue,
    timeout_ms: i64,
    max_body: i64,
) -> RuntimeValue {
    #[cfg(windows)]
    let result = windows::get(url, address, headers, timeout_ms, max_body);
    #[cfg(not(windows))]
    let result = {
        let _ = (url, address, headers, timeout_ms, max_body);
        Err("bounded Windows HTTPS is unavailable".to_owned())
    };
    reply_value(result)
}

fn stream_reply(handle: Option<i64>, bytes: &[u8], error: &str) -> RuntimeValue {
    let tuple = rt_tuple_new(if handle.is_some() { 3 } else { 2 });
    let body = unsafe { super::file_io::file_ops::bytes_to_runtime_array(bytes) };
    let message = rt_string_new(error.as_ptr(), error.len() as u64);
    if tuple.is_nil() || body.is_nil() || message.is_nil() { return RuntimeValue::NIL; }
    let values = if let Some(handle) = handle {
        vec![RuntimeValue::from_int(handle), body, message]
    } else { vec![body, message] };
    for (index, value) in values.into_iter().enumerate() {
        if !rt_tuple_set(tuple, index as u64, value) { return RuntimeValue::NIL; }
    }
    tuple
}

#[no_mangle]
pub extern "C" fn rt_win_https_stream_open_v1(url: RuntimeValue, address: RuntimeValue,
    headers: RuntimeValue, timeout_ms: i64) -> RuntimeValue {
    #[cfg(windows)]
    let result = windows::stream_open(url, address, headers, timeout_ms);
    #[cfg(not(windows))]
    let result: Result<(i64, Vec<u8>), String> = {
        let _ = (url, address, headers, timeout_ms);
        Err("Windows HTTPS streaming is unavailable".into())
    };
    match result {
        Ok((handle, bytes)) => {
            let reply = stream_reply(Some(handle), &bytes, "");
            if reply.is_nil() { rt_win_https_stream_close_v1(handle); }
            reply
        }
        Err(error) => stream_reply(Some(-1), &[], &error),
    }
}

#[no_mangle]
pub extern "C" fn rt_win_https_stream_read_v1(handle: i64, maximum: i64, remaining_ms: i64) -> RuntimeValue {
    #[cfg(windows)]
    let result = windows::stream_read(handle, maximum, remaining_ms);
    #[cfg(not(windows))]
    let result: Result<Vec<u8>, String> = {
        let _ = (handle, maximum, remaining_ms);
        Err("Windows HTTPS streaming is unavailable".into())
    };
    match result {
        Ok(bytes) => stream_reply(None, &bytes, ""),
        Err(error) => stream_reply(None, &[], &error),
    }
}

#[no_mangle]
pub extern "C" fn rt_win_https_stream_close_v1(handle: i64) -> bool {
    #[cfg(windows)]
    { windows::stream_close(handle) }
    #[cfg(not(windows))]
    { let _ = handle; false }
}

#[cfg(test)]
mod stream_carrier_tests {
    use super::*;
    use crate::value::collections::{rt_array_new, rt_tuple_get, rt_tuple_len, rt_string_len};
    #[test]
    fn refused_open_and_invalid_read_preserve_exact_error_carriers() {
        let url_bytes = b"http://invalid.example/";
        let url = rt_string_new(url_bytes.as_ptr(), url_bytes.len() as u64);
        let address = rt_string_new(b"127.0.0.1".as_ptr(), 9);
        let opened = rt_win_https_stream_open_v1(url, address, rt_array_new(0), 1);
        assert_eq!(rt_tuple_len(opened), 3);
        assert_eq!(rt_tuple_get(opened, 0).as_int(), -1);
        assert!(rt_string_len(rt_tuple_get(opened, 2)) > 0);
        let read = rt_win_https_stream_read_v1(-1, 1, 1);
        assert_eq!(rt_tuple_len(read), 2);
        assert!(rt_string_len(rt_tuple_get(read, 1)) > 0);
        assert!(!rt_win_https_stream_close_v1(-1));
    }
}

#[cfg(windows)]
mod windows {
    use super::*;
    use crate::value::collections::{rt_array_get, rt_array_len, rt_string_data, rt_string_len};
    use std::ffi::c_void;
    use std::net::Ipv4Addr;
    use std::ptr::{null, null_mut};
    use std::cell::UnsafeCell;
    use std::sync::{Arc, Condvar, Mutex};
    use std::time::{Duration, Instant};

    type Handle = *mut c_void;
    type StatusCallback = unsafe extern "system" fn(Handle, usize, u32, *mut c_void, u32);
    #[link(name = "winhttp")]
    extern "system" {
        fn WinHttpOpen(agent: *const u16, access: u32, proxy: *const u16, bypass: *const u16, flags: u32) -> Handle;
        fn WinHttpConnect(session: Handle, host: *const u16, port: u16, reserved: u32) -> Handle;
        fn WinHttpOpenRequest(
            connection: Handle,
            method: *const u16,
            path: *const u16,
            version: *const u16,
            referer: *const u16,
            accept: *const *const u16,
            flags: u32,
        ) -> Handle;
        fn WinHttpCloseHandle(handle: Handle) -> i32;
        fn WinHttpSetStatusCallback(
            handle: Handle,
            callback: Option<StatusCallback>,
            flags: u32,
            reserved: usize,
        ) -> isize;
        fn WinHttpSetTimeouts(handle: Handle, resolve: i32, connect: i32, send: i32, receive: i32) -> i32;
        fn WinHttpSetOption(handle: Handle, option: u32, value: *const c_void, size: u32) -> i32;
        fn WinHttpSendRequest(
            handle: Handle,
            headers: *const u16,
            header_len: u32,
            data: *const c_void,
            length: u32,
            total: u32,
            context: usize,
        ) -> i32;
        fn WinHttpReceiveResponse(handle: Handle, reserved: *mut c_void) -> i32;
        fn WinHttpQueryHeaders(
            handle: Handle,
            level: u32,
            name: *const u16,
            buffer: *mut c_void,
            size: *mut u32,
            index: *mut u32,
        ) -> i32;
        fn WinHttpReadData(handle: Handle, buffer: *mut c_void, size: u32, read: *mut u32) -> i32;
    }
    #[link(name = "kernel32")]
    extern "system" {
        fn GetLastError() -> u32;
    }

    // Values are from Windows SDK winhttp.h, including the address-pinning
    // option absent in older SDKs/Windows versions. Failure remains explicit.
    const RESOLUTION_HOSTNAME: u32 = 165;
    const MAX_RESPONSE_HEADER_SIZE: u32 = 91;
    const REDIRECT_POLICY: u32 = 88;
    const DISABLE_FEATURE: u32 = 63;
    const DISABLE_COOKIES: u32 = 1;
    const DISABLE_AUTHENTICATION: u32 = 4;
    const MAX_RAW_HEADERS: u32 = 32770;
    const CONTEXT_VALUE: u32 = 45;
    const FLAG_ASYNC: u32 = 0x10000000;
    const HANDLE_CLOSING: u32 = 0x00000800;
    const HANDLE_CREATED: u32 = 0x00000400;
    const HEADERS_AVAILABLE: u32 = 0x00020000;
    const READ_COMPLETE: u32 = 0x00080000;
    const REQUEST_ERROR: u32 = 0x00200000;
    const SEND_COMPLETE: u32 = 0x00400000;
    const CALLBACK_FLAGS: u32 =
        HANDLE_CREATED | HANDLE_CLOSING | HEADERS_AVAILABLE | READ_COMPLETE | REQUEST_ERROR | SEND_COMPLETE;

    struct OwnedHandle(Handle);
    impl Drop for OwnedHandle {
        fn drop(&mut self) {
            if !self.0.is_null() {
                unsafe {
                    WinHttpCloseHandle(self.0);
                }
            }
        }
    }

    #[derive(Default)]
    struct Completion {
        expected: u32,
        requested: usize,
        complete: bool,
        read: usize,
        error: Option<u32>,
        closing: bool,
        closed: bool,
    }
    /// WinHTTP holds one raw Arc until HANDLE_CLOSING, its guaranteed last
    /// callback. Headers/read storage and both parent handles outlive pending
    /// operations even if the caller returns a timeout immediately after close.
    struct Context {
        state: Mutex<Completion>,
        wake: Condvar,
        buffer: UnsafeCell<[u8; 8192]>,
        headers: Vec<u16>,
        address: Vec<u16>,
        _connection: OwnedHandle,
        _session: OwnedHandle,
    }
    // One caller starts operations serially. Only WinHTTP writes the fixed
    // buffer while a read is pending; the caller reads it after READ_COMPLETE
    // and the API return. Callbacks only publish completion under the mutex.
    unsafe impl Send for Context {}
    unsafe impl Sync for Context {}

    #[repr(C)]
    struct AsyncError {
        operation: usize,
        error: u32,
    }

    unsafe extern "system" fn completion_callback(
        _handle: Handle,
        context: usize,
        status: u32,
        information: *mut c_void,
        information_len: u32,
    ) {
        if context == 0 {
            return;
        }
        let pointer = context as *const Context;
        let owner = &*pointer;
        if status == HANDLE_CLOSING {
            {
                let mut state = owner.state.lock().unwrap_or_else(|error| error.into_inner());
                state.closed = true;
                owner.wake.notify_all();
            }
            // No other callback for this request is running or can run after
            // HANDLE_CLOSING. No borrowed reference is used after this drop.
            drop(Arc::from_raw(pointer));
            return;
        }
        let mut state = owner.state.lock().unwrap_or_else(|error| error.into_inner());
        if state.closing {
            return;
        }
        if status == REQUEST_ERROR {
            let code = if !information.is_null() && information_len as usize >= std::mem::size_of::<AsyncError>() {
                std::ptr::read_unaligned(information as *const AsyncError).error
            } else {
                13
            };
            state.error = Some(code);
        } else if matches!(status, SEND_COMPLETE | HEADERS_AVAILABLE | READ_COMPLETE) {
            if state.expected != status {
                state.error = Some(13);
            } else if status == READ_COMPLETE
                && (information_len as usize > state.requested
                    || (information_len != 0 && information != owner.buffer.get().cast::<u8>().cast::<c_void>()))
            {
                state.error = Some(13);
            } else {
                state.read = information_len as usize;
                state.complete = true;
            }
        }
        owner.wake.notify_all();
    }

    /// !Send by its raw handle: only this caller invokes WinHTTP or closes it.
    /// A pending async operation may be cancelled after its initiating API has
    /// returned; a synchronous call is never raced by a watchdog thread.
    struct Request {
        handle: Handle,
        context: Arc<Context>,
        raw: *const Context,
        published: bool,
    }
    impl Request {
        fn new(
            handle: Handle,
            session: OwnedHandle,
            connection: OwnedHandle,
            headers: Vec<u16>,
            address: Vec<u16>,
            observed: &mut Option<std::sync::Weak<Context>>,
        ) -> Result<Self, String> {
            let context = Arc::new(Context {
                state: Mutex::new(Completion::default()),
                wake: Condvar::new(),
                buffer: UnsafeCell::new([0; 8192]),
                headers,
                address,
                _connection: connection,
                _session: session,
            });
            *observed = Some(Arc::downgrade(&context));
            let raw = Arc::into_raw(Arc::clone(&context));
            let mut request = Self {
                handle,
                context,
                raw,
                published: false,
            };
            if unsafe { WinHttpSetStatusCallback(handle, Some(completion_callback), CALLBACK_FLAGS, 0) } == -1 {
                return Err(error("HTTPS callback setup failed"));
            }
            let word = raw as usize;
            if unsafe {
                WinHttpSetOption(
                    handle,
                    CONTEXT_VALUE,
                    &word as *const usize as *const c_void,
                    std::mem::size_of::<usize>() as u32,
                )
            } == 0
            {
                return Err(error("HTTPS context setup failed"));
            }
            request.published = true;
            Ok(request)
        }

        fn operation(
            &mut self,
            expected: u32,
            requested: usize,
            deadline: Instant,
            start: impl FnOnce(Handle, &Context) -> i32,
        ) -> Result<usize, String> {
            remaining(deadline)?;
            {
                let mut state = self.context.state.lock().unwrap_or_else(|error| error.into_inner());
                if state.closing || state.closed || state.expected != 0 {
                    return Err("invalid HTTPS operation state".into());
                }
                state.expected = expected;
                state.requested = requested;
                state.complete = false;
                state.read = 0;
                state.error = None;
            }
            // The callback may run before this API returns. No next operation
            // or close is permitted until BOTH this return and completion.
            if start(self.handle, &self.context) == 0 {
                return Err(error("HTTPS asynchronous request failed"));
            }
            let mut state = self.context.state.lock().unwrap_or_else(|error| error.into_inner());
            loop {
                if let Some(code) = state.error {
                    return Err(error_code(code, "HTTPS asynchronous request failed"));
                }
                if state.complete {
                    state.expected = 0;
                    return Ok(state.read);
                }
                if state.closed {
                    return Err("HTTPS request closed before completion".into());
                }
                let left = deadline.saturating_duration_since(Instant::now());
                if left.is_zero() {
                    return Err("HTTP request timed out".into());
                }
                state = self
                    .context
                    .wake
                    .wait_timeout(state, left)
                    .unwrap_or_else(|error| error.into_inner())
                    .0;
            }
        }

        fn send(&mut self, deadline: Instant) -> Result<usize, String> {
            self.operation(SEND_COMPLETE, 0, deadline, |handle, context| unsafe {
                WinHttpSendRequest(
                    handle,
                    context.headers.as_ptr(),
                    (context.headers.len() - 1) as u32,
                    null(),
                    0,
                    0,
                    context as *const Context as usize,
                )
            })
        }
        fn receive(&mut self, deadline: Instant) -> Result<usize, String> {
            self.operation(HEADERS_AVAILABLE, 0, deadline, |handle, _| unsafe {
                WinHttpReceiveResponse(handle, null_mut())
            })
        }
        fn read(&mut self, count: usize, deadline: Instant) -> Result<usize, String> {
            self.operation(READ_COMPLETE, count, deadline, |handle, context| unsafe {
                // Async WinHTTP requires a NULL out-count; the callback owns
                // the completion length, while the context owns this buffer.
                WinHttpReadData(
                    handle,
                    context.buffer.get().cast::<u8>().cast::<c_void>(),
                    count as u32,
                    null_mut(),
                )
            })
        }
    }
    impl Request {
        fn close_once(&mut self) -> bool {
            if self.handle.is_null() {
                return false;
            }
            self.context
                .state
                .lock()
                .unwrap_or_else(|error| error.into_inner())
                .closing = true;
            let handle = std::mem::replace(&mut self.handle, null_mut());
            let closed = unsafe { WinHttpCloseHandle(handle) } != 0;
            if closed && !self.published {
                // Context setup failed, so callbacks have only context 0.
                unsafe {
                    drop(Arc::from_raw(self.raw));
                }
            }
            // Published contexts are released ONLY by HANDLE_CLOSING. If
            // close fails, deliberately retain the raw Arc and parents rather
            // than freeing buffers still reachable by Windows.
            closed
        }
    }
    impl Drop for Request {
        fn drop(&mut self) { self.close_once(); }
    }

    fn text(value: RuntimeValue, maximum: usize) -> Result<String, String> {
        let length = rt_string_len(value);
        let data = rt_string_data(value);
        if length < 0 || length as u64 > maximum as u64 || (data.is_null() && length != 0) {
            return Err("invalid bounded Windows HTTPS text argument".into());
        }
        let bytes = if length == 0 {
            &[][..]
        } else {
            unsafe { std::slice::from_raw_parts(data, length as usize) }
        };
        if bytes.contains(&0) {
            return Err("invalid bounded Windows HTTPS text argument".into());
        }
        std::str::from_utf8(bytes)
            .map(str::to_owned)
            .map_err(|_| "invalid UTF-8 HTTPS argument".into())
    }
    fn wide(value: &str) -> Vec<u16> {
        value.encode_utf16().chain(Some(0)).collect()
    }
    fn error(operation: &str) -> String {
        error_code(unsafe { GetLastError() }, operation)
    }
    fn error_code(code: u32, operation: &str) -> String {
        match code {
            12002 => "HTTP request timed out".into(),
            12175 => "HTTPS certificate validation failed".into(),
            code => format!("{operation} (winhttp error {code})"),
        }
    }
    fn remaining(deadline: Instant) -> Result<i32, String> {
        let left = deadline.saturating_duration_since(Instant::now()).as_millis();
        if left == 0 {
            Err("HTTP request timed out".into())
        } else {
            Ok(left.min(i32::MAX as u128) as i32)
        }
    }
    fn set_number(handle: Handle, option: u32, value: u32) -> Result<(), String> {
        if unsafe { WinHttpSetOption(handle, option, &value as *const u32 as *const c_void, 4) } == 0 {
            Err(error("HTTPS request policy setup failed"))
        } else {
            Ok(())
        }
    }
    fn authority(url: &str) -> Result<(&str, u16, &str), String> {
        if url.bytes().any(|b| b <= 32 || b == 127) || url.contains('#') {
            return Err("invalid HTTPS URL".into());
        }
        let rest = url.strip_prefix("https://").ok_or("HTTPS URL is required")?;
        let at = rest.find(['/', '?']).unwrap_or(rest.len());
        let authority = &rest[..at];
        let (host, port) = match authority.rsplit_once(':') {
            Some((host, port)) => (host, port.parse::<u16>().map_err(|_| "invalid HTTPS port")?),
            None => (authority, 443),
        };
        if host.is_empty()
            || host.len() > 253
            || port == 0
            || !host
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-'))
        {
            return Err("invalid HTTPS host".into());
        }
        Ok((host, port, &rest[at..]))
    }
    fn request_headers(headers: RuntimeValue) -> Result<String, String> {
        let count = rt_array_len(headers);
        if !(0..=1024).contains(&count) {
            return Err("invalid HTTPS request headers".into());
        }
        let mut block = String::new();
        for index in 0..count {
            // The actual Simple ABI is [text] header lines, not tuple pairs.
            let line = text(rt_array_get(headers, index), 1024 * 1024)?;
            append_request_header(&mut block, &line)?;
        }
        Ok(block)
    }

    fn append_request_header(block: &mut String, line: &str) -> Result<(), String> {
        let (name, value) = line.split_once(':').ok_or("invalid HTTPS request header")?;
        if name.is_empty()
            || !name
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b"!#$%&'*+-.^_`|~".contains(&b))
            || value
                .bytes()
                .any(|b| b == 0 || b == 10 || b == 13 || (b < 32 && b != 9) || b == 127)
        {
            return Err("invalid HTTPS request header".into());
        }
        if block.len().saturating_add(line.len()).saturating_add(2) > 1024 * 1024 {
            return Err("HTTPS request headers exceed their limit".into());
        }
        block.push_str(line);
        block.push_str("\r\n");
        Ok(())
    }

    pub(super) fn get(
        url: RuntimeValue,
        address: RuntimeValue,
        headers: RuntimeValue,
        timeout_ms: i64,
        max_body: i64,
    ) -> Result<Reply, String> {
        if !(1..=60000).contains(&timeout_ms) || !(0..=3 * 1024 * 1024).contains(&max_body) {
            return Err("invalid bounded Windows HTTPS request".into());
        }
        let url = text(url, 65536)?;
        let address = text(address, 15)?;
        let headers = request_headers(headers)?;
        perform(&url, &address, &headers, timeout_ms, max_body)
    }

    fn open_request(url: &str, address: &str, headers: &str, deadline: Instant) -> Result<Request, String> {
        open_request_observed(url, address, headers, deadline, &mut None)
    }

    fn open_request_observed(url: &str, address: &str, headers: &str, deadline: Instant,
        observed: &mut Option<std::sync::Weak<Context>>) -> Result<Request, String> {
        address
            .parse::<Ipv4Addr>()
            .map_err(|_| "invalid HTTPS connection address")?;
        let (host, port, suffix) = authority(url)?;
        let path = if suffix.is_empty() {
            "/".into()
        } else if suffix.starts_with('?') {
            format!("/{suffix}")
        } else {
            suffix.to_owned()
        };
        let agent = wide("simple-runtime/1");
        let session = OwnedHandle(unsafe { WinHttpOpen(agent.as_ptr(), 1, null(), null(), FLAG_ASYNC) }); // NO_PROXY
        if session.0.is_null() {
            return Err(error("HTTP session failed"));
        }
        let timeout = remaining(deadline)?;
        if unsafe { WinHttpSetTimeouts(session.0, timeout, timeout, timeout, timeout) } == 0 {
            return Err(error("HTTP timeout setup failed"));
        }
        let host_wide = wide(host);
        let connection = OwnedHandle(unsafe { WinHttpConnect(session.0, host_wide.as_ptr(), port, 0) });
        if connection.0.is_null() {
            return Err(error("HTTP connection failed"));
        }
        let verb = wide("GET");
        let path = wide(&path);
        let raw = unsafe {
            WinHttpOpenRequest(
                connection.0,
                verb.as_ptr(),
                path.as_ptr(),
                null(),
                null(),
                null(),
                0x00800000,
            )
        };
        if raw.is_null() {
            return Err(error("HTTP request setup failed"));
        }
        let request = Request::new(raw, session, connection, wide(headers), wide(address), observed)?;
        if host != address {
            if unsafe {
                WinHttpSetOption(
                    request.handle,
                    RESOLUTION_HOSTNAME,
                    request.context.address.as_ptr() as *const c_void,
                    (request.context.address.len() * 2) as u32,
                )
            } == 0
            {
                return Err(error("HTTPS connection address setup failed"));
            }
        }
        set_number(request.handle, MAX_RESPONSE_HEADER_SIZE, 16384)?;
        set_number(request.handle, REDIRECT_POLICY, 0)?; // NEVER
        set_number(
            request.handle,
            DISABLE_FEATURE,
            DISABLE_COOKIES | DISABLE_AUTHENTICATION,
        )?;
        let timeout = remaining(deadline)?;
        if unsafe { WinHttpSetTimeouts(request.handle, timeout, timeout, timeout, timeout) } == 0 {
            return Err(error("HTTP timeout setup failed"));
        }
        Ok(request)
    }

    fn perform(url: &str, address: &str, headers: &str, timeout_ms: i64, max_body: i64) -> Result<Reply, String> {
        if !(1..=60000).contains(&timeout_ms) || !(0..=3 * 1024 * 1024).contains(&max_body) {
            return Err("invalid bounded Windows HTTPS request".into());
        }
        let deadline = Instant::now() + Duration::from_millis(timeout_ms as u64);
        let mut request = open_request(url, address, headers, deadline)?;
        request.send(deadline)?;
        request.receive(deadline)?;
        let mut status: u32 = 0;
        let mut size: u32 = 4;
        if unsafe {
            WinHttpQueryHeaders(
                request.handle,
                19 | 0x20000000,
                null(),
                &mut status as *mut u32 as *mut c_void,
                &mut size,
                null_mut(),
            )
        } == 0
            || !(100..=999).contains(&status)
        {
            return Err("invalid HTTP status".into());
        }
        let mut needed: u32 = 0;
        unsafe {
            WinHttpQueryHeaders(request.handle, 22, null(), null_mut(), &mut needed, null_mut());
        }
        if needed == 0 || needed > MAX_RAW_HEADERS || needed % 2 != 0 {
            return Err("HTTP response metadata too large or invalid".into());
        }
        let mut raw = vec![0u16; needed as usize / 2 + 1];
        if unsafe {
            WinHttpQueryHeaders(
                request.handle,
                22,
                null(),
                raw.as_mut_ptr() as *mut c_void,
                &mut needed,
                null_mut(),
            )
        } == 0
            || needed as usize / 2 >= raw.len()
        {
            return Err(error("HTTP response headers failed"));
        }
        let raw = String::from_utf16(&raw[..needed as usize / 2]).map_err(|_| "invalid UTF-16 response headers")?;
        let (_, headers) = raw.split_once("\r\n").ok_or("invalid HTTP response status line")?;
        let headers = headers.trim_end_matches(['\r', '\n', '\0']).to_owned();
        let mut body = Vec::new();
        loop {
            remaining(deadline)?;
            let want = (max_body as usize - body.len()).saturating_add(1).min(8192);
            let got = request.read(want, deadline)?;
            if got > want {
                return Err("invalid HTTP provider read length".into());
            }
            if got == 0 {
                break;
            }
            if body.len() + got > max_body as usize {
                return Err("HTTP response too large".into());
            }
            // The previous read's API returned AND READ_COMPLETE arrived.
            // No read is outstanding and no callback accesses this buffer.
            let bytes = unsafe { std::slice::from_raw_parts(request.context.buffer.get().cast::<u8>(), got) };
            body.extend_from_slice(bytes);
        }
        remaining(deadline)?;
        Ok(Reply {
            status: status as i64,
            headers,
            body,
        })
    }

    struct Stream {
        request: Option<Request>,
        deadline: Instant,
        failed: bool,
        eof: bool,
    }
    // WinHTTP has no caller-thread affinity. The per-lease mutex serializes
    // initiation, completion wait, read-buffer copy and close across callers.
    // Request/Context keep callback-owned storage alive through HANDLE_CLOSING.
    unsafe impl Send for Stream {}

    #[derive(Default)]
    struct StreamSlot {
        generation: u32,
        opening: bool,
        lease: Option<Arc<Mutex<Stream>>>,
        retiring: Option<std::sync::Weak<Context>>,
    }
    fn stream_slots() -> &'static Mutex<Vec<StreamSlot>> {
        static SLOTS: std::sync::OnceLock<Mutex<Vec<StreamSlot>>> = std::sync::OnceLock::new();
        SLOTS.get_or_init(|| Mutex::new((0..32).map(|_| StreamSlot::default()).collect()))
    }
    fn stream_token(token: i64) -> Option<(usize, u32)> {
        if token <= 0 || token > ((u32::MAX as i64) << 6) + 32 { return None; }
        let low = (token & 63) as usize;
        let generation = (token >> 6) as u32;
        if low == 0 || low > 32 || generation == 0 { return None; }
        Some((low - 1, generation))
    }
    fn stream_lookup(token: i64) -> Result<Arc<Mutex<Stream>>, String> {
        let (index, generation) = stream_token(token).ok_or("invalid HTTPS stream handle")?;
        let slots = stream_slots().lock().unwrap_or_else(|e| e.into_inner());
        let slot = &slots[index];
        if slot.generation != generation { return Err("stale HTTPS stream handle".into()); }
        slot.lease.clone().ok_or_else(|| "closed HTTPS stream handle".into())
    }
    fn stream_headers(request: &Request) -> Result<Vec<u8>, String> {
        let mut needed = 0u32;
        unsafe { WinHttpQueryHeaders(request.handle, 22, null(), null_mut(), &mut needed, null_mut()); }
        if needed == 0 || needed > 32770 || needed % 2 != 0 { return Err("invalid HTTPS stream header size".into()); }
        let mut raw = vec![0u16; needed as usize / 2 + 1];
        if unsafe { WinHttpQueryHeaders(request.handle, 22, null(), raw.as_mut_ptr().cast(), &mut needed, null_mut()) } == 0
            || needed as usize / 2 >= raw.len() { return Err(error("HTTPS stream headers failed")); }
        let raw = String::from_utf16(&raw[..needed as usize / 2]).map_err(|_| "invalid HTTPS stream headers")?;
        let raw = raw.trim_end_matches('\0');
        if raw.len() > 16384 || !raw.is_ascii() || !raw.ends_with("\r\n\r\n") {
            return Err("invalid HTTPS stream headers".into());
        }
        Ok(raw.as_bytes().to_vec())
    }
    pub(super) fn stream_open(url: RuntimeValue, address: RuntimeValue, headers: RuntimeValue,
        timeout_ms: i64) -> Result<(i64, Vec<u8>), String> {
        if !(1..=i32::MAX as i64).contains(&timeout_ms) { return Err("invalid HTTPS stream timeout".into()); }
        let url = text(url, 65536)?;
        let address = text(address, 15)?;
        let headers = request_headers(headers)?;
        let (index, token) = {
            let mut slots = stream_slots().lock().unwrap_or_else(|e| e.into_inner());
            let index = slots.iter().position(|slot| !slot.opening && slot.lease.is_none()
                && slot.retiring.as_ref().map_or(true, |weak| weak.strong_count() == 0)
                && slot.generation < u32::MAX).ok_or("HTTPS stream lease limit")?;
            let slot = &mut slots[index];
            slot.generation += 1;
            slot.opening = true;
            slot.retiring = None;
            (index, ((slot.generation as i64) << 6) | (index as i64 + 1))
        };
        let deadline = Instant::now() + Duration::from_millis(timeout_ms as u64);
        let mut observed = None;
        // No network operation executes while holding the global slot mutex.
        let result = (|| {
            let mut request = open_request_observed(&url, &address, &headers, deadline, &mut observed)?;
            request.send(deadline)?;
            request.receive(deadline)?;
            let raw = stream_headers(&request)?;
            remaining(deadline)?;
            Ok((request, raw))
        })();
        let mut slots = stream_slots().lock().unwrap_or_else(|e| e.into_inner());
        let slot = &mut slots[index];
        slot.opening = false;
        slot.retiring = observed;
        match result {
            Ok((request, raw)) => {
                slot.lease = Some(Arc::new(Mutex::new(Stream { request: Some(request), deadline, failed: false, eof: false })));
                Ok((token, raw))
            }
            Err(error) => Err(error),
        }
    }
    pub(super) fn stream_read(token: i64, maximum: i64, remaining_ms: i64) -> Result<Vec<u8>, String> {
        if !(1..=8192).contains(&maximum) || !(1..=i32::MAX as i64).contains(&remaining_ms) {
            return Err("invalid HTTPS stream read bounds".into());
        }
        let lease = stream_lookup(token)?;
        let mut stream = lease.try_lock().map_err(|_| "HTTPS stream is busy")?;
        if stream.failed { return Err("HTTPS stream has failed".into()); }
        let deadline = stream.deadline.min(Instant::now() + Duration::from_millis(remaining_ms as u64));
        if let Err(error) = remaining(deadline) { stream.failed = true; return Err(error); }
        if stream.eof { return Ok(Vec::new()); }
        let result = (|| {
            let request = stream.request.as_mut().ok_or("HTTPS stream is closed")?;
            let count = request.read(maximum as usize, deadline)?;
            remaining(deadline)?;
            if count > maximum as usize { return Err("invalid HTTPS stream read count".into()); }
            let bytes = unsafe { std::slice::from_raw_parts(request.context.buffer.get().cast::<u8>(), count) };
            Ok(bytes.to_vec())
        })();
        match result {
            Ok(bytes) => { if bytes.is_empty() { stream.eof = true; } Ok(bytes) }
            Err(error) => { stream.failed = true; Err(error) }
        }
    }
    pub(super) fn stream_close(token: i64) -> bool {
        let Ok(lease) = stream_lookup(token) else { return false; };
        let Ok(mut stream) = lease.try_lock() else { return false; };
        let Some((index, generation)) = stream_token(token) else { return false; };
        {
            let mut slots = stream_slots().lock().unwrap_or_else(|e| e.into_inner());
            let slot = &mut slots[index];
            if slot.generation != generation || !slot.lease.as_ref().is_some_and(|live| Arc::ptr_eq(live, &lease)) {
                return false;
            }
            slot.lease = None;
        }
        // Slot remains retiring while callback ownership is live. Drop outside
        // global lock; close consumes the public token even if cancellation lags.
        stream.request.take().map_or(false, |mut request| request.close_once())
    }

    #[cfg(test)]
    mod tests {
        #[test]
        fn stream_tokens_and_invalid_reads_refuse_without_network() {
            assert!(super::stream_token(-1).is_none());
            assert!(super::stream_token(64).is_none());
            assert!(super::stream_token(97).is_none());
            assert_eq!(super::stream_token(65), Some((0, 1)));
            assert!(super::stream_read(65, 8193, 1).is_err());
            assert!(super::stream_read(-1, 1, 1).is_err());
            assert!(!super::stream_close(-1));
        }

        use super::*;
        #[test]
        fn https_authority_rejects_credentials_fragments_and_control_injection() {
            for url in [
                "http://example.org/a",
                "https://user@example.org/a",
                "https://example.org/a#frag",
                "https://example.org/a\r\nInjected: yes",
                "https://example.org:0/",
            ] {
                assert!(authority(url).is_err(), "{url:?}");
            }
        }
        #[test]
        fn https_authority_preserves_explicit_port_and_query() {
            assert_eq!(
                authority("https://example.org:8443/?a=1").unwrap(),
                ("example.org", 8443, "/?a=1")
            );
            assert_eq!(authority("https://127.0.0.1").unwrap(), ("127.0.0.1", 443, ""));
        }

        #[test]
        fn flat_header_lines_keep_the_production_text_array_shape() {
            let mut block = String::new();
            append_request_header(&mut block, "Accept: application/sdn").unwrap();
            append_request_header(&mut block, "X-Fixture:one:two").unwrap();
            assert_eq!(block, "Accept: application/sdn\r\nX-Fixture:one:two\r\n");
            let saved = block.clone();
            for bad in [
                "not-a-header",
                ":empty-name",
                "Bad Name: x",
                "X:ok\r\nInjected:yes",
                "X:\0bad",
            ] {
                assert!(append_request_header(&mut block, bad).is_err());
                assert_eq!(block, saved);
            }
        }

        #[test]
        fn unused_async_request_retires_context_only_after_final_callback() {
            let request = open_request(
                "https://127.0.0.1/",
                "127.0.0.1",
                "",
                Instant::now() + Duration::from_secs(2),
            )
            .unwrap();
            let retained = Arc::downgrade(&request.context);
            drop(request);
            assert!(
                wait_retired(&retained),
                "the OS Arc and parents must retire after HANDLE_CLOSING"
            );
        }

        #[test]
        fn silent_tls_peer_times_out_without_closing_an_in_progress_api_call() {
            use std::sync::atomic::{AtomicBool, Ordering};
            let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
            listener.set_nonblocking(true).unwrap();
            let url = format!("https://127.0.0.1:{}/", listener.local_addr().unwrap().port());
            let accepted = Arc::new(AtomicBool::new(false));
            let stop = Arc::new(AtomicBool::new(false));
            let seen = Arc::clone(&accepted);
            let stopped = Arc::clone(&stop);
            let server = std::thread::spawn(move || {
                let until = Instant::now() + Duration::from_secs(3);
                while !stopped.load(Ordering::Acquire) && Instant::now() < until {
                    match listener.accept() {
                        Ok((stream, _)) => {
                            seen.store(true, Ordering::Release);
                            while !stopped.load(Ordering::Acquire) && Instant::now() < until {
                                std::thread::sleep(Duration::from_millis(1));
                            }
                            drop(stream);
                            return;
                        }
                        Err(error) if error.kind() == std::io::ErrorKind::WouldBlock => {
                            std::thread::sleep(Duration::from_millis(1));
                        }
                        Err(error) => panic!("loopback accept failed: {error}"),
                    }
                }
            });
            let started = Instant::now();
            let deadline = started + Duration::from_millis(250);
            let mut request = open_request(&url, "127.0.0.1", "", deadline).unwrap();
            let retained = Arc::downgrade(&request.context);
            let result = request.send(deadline);
            let elapsed = started.elapsed();
            drop(request); // caller is outside SendRequest: cancel a pending async operation.
            stop.store(true, Ordering::Release);
            server.join().unwrap();
            let retired = wait_retired(&retained);
            assert!(
                accepted.load(Ordering::Acquire),
                "a real WinHTTP connection must reach the silent peer"
            );
            assert_eq!(result.unwrap_err(), "HTTP request timed out");
            assert!(elapsed < Duration::from_secs(2));
            assert!(
                retired,
                "the fixed read buffer and parents must survive until HANDLE_CLOSING, then retire"
            );
        }

        fn wait_retired(context: &std::sync::Weak<Context>) -> bool {
            let until = Instant::now() + Duration::from_secs(2);
            while context.strong_count() != 0 && Instant::now() < until {
                std::thread::sleep(Duration::from_millis(1));
            }
            context.strong_count() == 0
        }
    }
}
