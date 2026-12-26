//! Native networking implementations for the interpreter
//!
//! This module provides implementations for extern functions declared in:
//! - simple/std_lib/src/host/async_nogc_mut/net/tcp.spl
//! - simple/std_lib/src/host/async_nogc_mut/net/udp.spl
//! - simple/std_lib/src/host/async_nogc_mut/net/http.spl

use crate::error::{codes, CompileError, ErrorContext};
use crate::value::Value;

use std::collections::HashMap;
use std::collections::HashMap as StdHashMap;
use std::io::{ErrorKind, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream, ToSocketAddrs, UdpSocket};
use std::time::Duration;

// Import shared helper functions from interpreter_native_io
use super::interpreter_native_io::extract_bytes;

//==============================================================================
// Socket Handle Pool
//==============================================================================

use std::sync::atomic::{AtomicI64 as NetAtomicI64, AtomicUsize as NetAtomicUsize, Ordering as NetOrdering};
use std::sync::Arc;

static NEXT_SOCKET_HANDLE_ID: NetAtomicI64 = NetAtomicI64::new(1000); // Start at 1000 to avoid conflicts
const DNS_LOOKUP_TIMEOUT: Duration = Duration::from_secs(5);
const DNS_MAX_IN_FLIGHT: usize = 8;
static DNS_IN_FLIGHT: NetAtomicUsize = NetAtomicUsize::new(0);

fn resolve_socket_addrs_with_timeout(address: String, timeout: Duration) -> std::io::Result<Vec<SocketAddr>> {
    if DNS_IN_FLIGHT.fetch_add(1, NetOrdering::AcqRel) >= DNS_MAX_IN_FLIGHT {
        DNS_IN_FLIGHT.fetch_sub(1, NetOrdering::AcqRel);
        return Err(std::io::Error::new(
            ErrorKind::WouldBlock,
            "too many DNS lookups in flight",
        ));
    }
    let (sender, receiver) = std::sync::mpsc::sync_channel(1);
    let spawned = std::thread::Builder::new()
        .name("simple-interpreter-dns".to_owned())
        .spawn(move || {
            let result = address.to_socket_addrs().map(|iter| iter.collect::<Vec<SocketAddr>>());
            DNS_IN_FLIGHT.fetch_sub(1, NetOrdering::AcqRel);
            let _ = sender.send(result);
        });
    if let Err(error) = spawned {
        DNS_IN_FLIGHT.fetch_sub(1, NetOrdering::AcqRel);
        return Err(error);
    }
    receiver.recv_timeout(timeout).map_err(|error| match error {
        std::sync::mpsc::RecvTimeoutError::Timeout => {
            std::io::Error::new(ErrorKind::TimedOut, "DNS lookup deadline exceeded")
        }
        std::sync::mpsc::RecvTimeoutError::Disconnected => {
            std::io::Error::new(ErrorKind::Other, "DNS lookup worker disconnected")
        }
    })?
}

enum SocketHandle {
    TcpListener(TcpListener),
    TcpStream(TcpStream),
    UdpSocket(UdpSocket),
    /// Pre-bind raw socket created by rt_io_tcp_socket_create.
    /// Holds a socket2::Socket that can have options set before bind/listen.
    RawSocket(socket2::Socket),
}

// Process-global registry. Handle ids come from a process-global counter and
// interpreter `thread_spawn*` closures run on real OS threads, so a socket
// accepted on one thread (e.g. SimpleHttpServer.serve_loop) must stay
// reachable from the worker thread that serves it. A thread_local map made the
// id dangle there ("invalid socket handle"), so the worker could neither read,
// write nor close the connection and the client hung.
// doc/08_tracking/bug/seed_http_server_handle_connection_dispatch_2026-09-04.md
// Entries are Arc'd and cloned out of the map before any socket call, so no
// map shard lock is ever held across blocking accept/read/write.
static SOCKET_HANDLES: std::sync::LazyLock<dashmap::DashMap<i64, Arc<SocketHandle>>> =
    std::sync::LazyLock::new(dashmap::DashMap::new);

#[cfg(test)]
static NET_TEST_REGISTRY_LOCK: std::sync::LazyLock<std::sync::RwLock<()>> =
    std::sync::LazyLock::new(|| std::sync::RwLock::new(()));

#[cfg(test)]
pub(crate) fn lock_net_test_registry_shared() -> std::sync::RwLockReadGuard<'static, ()> {
    NET_TEST_REGISTRY_LOCK.read().unwrap_or_else(|e| e.into_inner())
}

/// Clear all socket handles (call between test runs to prevent resource leaks).
pub(crate) fn clear_socket_handles() {
    #[cfg(test)]
    let _guard = NET_TEST_REGISTRY_LOCK.write().unwrap_or_else(|e| e.into_inner());
    SOCKET_HANDLES.clear();
}

/// Raw OS fd behind an interpreter socket handle (1000+), for the event-loop
/// backends: they must hand the kernel the real descriptor, not the handle id
/// (same mapping the Rust runtime's rt_event_loop_poll does via SOCKET_REGISTRY).
#[cfg(unix)]
pub(crate) fn socket_handle_raw_fd(id: i64) -> Option<i32> {
    use std::os::unix::io::AsRawFd;
    socket_entry(id).map(|entry| match entry.as_ref() {
        SocketHandle::TcpListener(s) => s.as_raw_fd(),
        SocketHandle::TcpStream(s) => s.as_raw_fd(),
        SocketHandle::UdpSocket(s) => s.as_raw_fd(),
        SocketHandle::RawSocket(s) => s.as_raw_fd(),
    })
}

/// Raw OS SOCKET behind an interpreter socket handle (1000+) on Windows.
#[cfg(windows)]
pub(crate) fn socket_handle_raw_socket(id: i64) -> Option<usize> {
    use std::os::windows::io::AsRawSocket;
    socket_entry(id).map(|entry| match entry.as_ref() {
        SocketHandle::TcpListener(s) => s.as_raw_socket() as usize,
        SocketHandle::TcpStream(s) => s.as_raw_socket() as usize,
        SocketHandle::UdpSocket(s) => s.as_raw_socket() as usize,
        SocketHandle::RawSocket(s) => s.as_raw_socket() as usize,
    })
}

fn allocate_socket(socket: SocketHandle) -> i64 {
    let id = NEXT_SOCKET_HANDLE_ID.fetch_add(1, NetOrdering::SeqCst);
    SOCKET_HANDLES.insert(id, Arc::new(socket));
    id
}

fn socket_entry(id: i64) -> Option<Arc<SocketHandle>> {
    SOCKET_HANDLES.get(&id).map(|entry| Arc::clone(entry.value()))
}

fn with_tcp_listener<F, R>(id: i64, f: F) -> Result<R, std::io::Error>
where
    F: FnOnce(&TcpListener) -> std::io::Result<R>,
{
    match socket_entry(id).as_deref() {
        Some(SocketHandle::TcpListener(listener)) => f(listener),
        Some(_) => Err(std::io::Error::new(ErrorKind::InvalidInput, "not a TCP listener")),
        None => Err(std::io::Error::new(ErrorKind::InvalidInput, "invalid socket handle")),
    }
}

fn with_tcp_stream<F, R>(id: i64, f: F) -> Result<R, std::io::Error>
where
    F: FnOnce(&TcpStream) -> std::io::Result<R>,
{
    match socket_entry(id).as_deref() {
        Some(SocketHandle::TcpStream(stream)) => f(stream),
        Some(_) => Err(std::io::Error::new(ErrorKind::InvalidInput, "not a TCP stream")),
        None => Err(std::io::Error::new(ErrorKind::InvalidInput, "invalid socket handle")),
    }
}

/// `&TcpStream` implements Read + Write, so shared handles still read/write.
fn with_tcp_stream_mut<F, R>(id: i64, f: F) -> Result<R, std::io::Error>
where
    F: FnOnce(&mut &TcpStream) -> std::io::Result<R>,
{
    match socket_entry(id).as_deref() {
        Some(SocketHandle::TcpStream(stream)) => {
            let mut shared: &TcpStream = stream;
            f(&mut shared)
        }
        Some(_) => Err(std::io::Error::new(ErrorKind::InvalidInput, "not a TCP stream")),
        None => Err(std::io::Error::new(ErrorKind::InvalidInput, "invalid socket handle")),
    }
}

fn with_udp_socket<F, R>(id: i64, f: F) -> Result<R, std::io::Error>
where
    F: FnOnce(&UdpSocket) -> std::io::Result<R>,
{
    match socket_entry(id).as_deref() {
        Some(SocketHandle::UdpSocket(socket)) => f(socket),
        Some(_) => Err(std::io::Error::new(ErrorKind::InvalidInput, "not a UDP socket")),
        None => Err(std::io::Error::new(ErrorKind::InvalidInput, "invalid socket handle")),
    }
}

fn with_raw_socket<F>(id: i64, f: F) -> bool
where
    F: FnOnce(&socket2::Socket) -> bool,
{
    match socket_entry(id).as_deref() {
        Some(SocketHandle::RawSocket(socket)) => f(socket),
        _ => false,
    }
}

fn release_socket(id: i64) -> bool {
    SOCKET_HANDLES.remove(&id).is_some()
}

//==============================================================================
// Helper Macros for Reducing Duplication
//==============================================================================

/// Wrap operation result with net_ok/net_err
macro_rules! net_result {
    ($expr:expr) => {
        match $expr {
            Ok(v) => Ok(net_ok(v)),
            Err(e) => Ok(net_err(e)),
        }
    };
}

/// Extract handle, call with_tcp_stream, wrap result with net_ok/net_err
macro_rules! with_tcp_stream_op {
    ($args:expr, $idx:expr, $op:expr) => {{
        let handle = extract_handle($args, $idx)?;
        net_result!(with_tcp_stream(handle, $op))
    }};
}

/// Extract handle, call with_tcp_stream_mut, wrap result with net_ok/net_err
macro_rules! with_tcp_stream_mut_op {
    ($args:expr, $idx:expr, $op:expr) => {{
        let handle = extract_handle($args, $idx)?;
        net_result!(with_tcp_stream_mut(handle, $op))
    }};
}

/// Extract handle, call with_udp_socket, wrap result with net_ok/net_err
macro_rules! with_udp_socket_op {
    ($args:expr, $idx:expr, $op:expr) => {{
        let handle = extract_handle($args, $idx)?;
        net_result!(with_udp_socket(handle, $op))
    }};
}

/// Extract handle + timeout, call setter, wrap result (for nil-returning operations)
macro_rules! set_timeout_op {
    ($args:expr, $with_fn:ident, $setter:ident) => {{
        let handle = extract_handle($args, 0)?;
        let timeout = extract_timeout($args, 1);
        net_result!($with_fn(handle, |socket| socket.$setter(timeout).map(|_| Value::Nil)))
    }};
}

/// Extract handle + bool, call setter, wrap result (for nil-returning operations)
macro_rules! set_bool_op {
    ($args:expr, $with_fn:ident, $setter:ident, $default:expr) => {{
        let handle = extract_handle($args, 0)?;
        let flag = $args.get(1).map(|v| v.truthy()).unwrap_or($default);
        net_result!($with_fn(handle, |socket| socket.$setter(flag).map(|_| Value::Nil)))
    }};
}

/// Read into buffer and convert to Value::Array (for operations returning (size, data))
macro_rules! read_to_array {
    ($args:expr, $buf_len_idx:expr, $default_len:expr, $with_fn:ident, $read_fn:ident) => {{
        let handle = extract_handle($args, 0)?;
        let buf_len = $args
            .get($buf_len_idx)
            .and_then(|v| v.as_int().ok())
            .unwrap_or($default_len) as usize;

        let mut buf = vec![0u8; buf_len];
        match $with_fn(handle, |socket| socket.$read_fn(&mut buf)) {
            Ok(n) => {
                buf.truncate(n);
                let arr: Vec<Value> = buf.into_iter().map(|b| Value::Int(b as i64)).collect();
                let arr_len = arr.len();
                Ok(net_ok(Value::array(vec![
                    Value::Int(arr_len as i64),
                    Value::array(arr),
                ])))
            }
            Err(e) => Ok(net_err(e)),
        }
    }};
}

/// Read into buffer from address and convert to Value::Array (for operations returning (size, addr, data))
macro_rules! read_from_to_array {
    ($args:expr, $buf_len_idx:expr, $default_len:expr, $read_fn:ident) => {{
        let handle = extract_handle($args, 0)?;
        let buf_len = $args
            .get($buf_len_idx)
            .and_then(|v| v.as_int().ok())
            .unwrap_or($default_len) as usize;

        let mut buf = vec![0u8; buf_len];
        match with_udp_socket(handle, |socket| socket.$read_fn(&mut buf)) {
            Ok((n, addr)) => {
                buf.truncate(n);
                let arr: Vec<Value> = buf.into_iter().map(|b| Value::Int(b as i64)).collect();
                let arr_len = arr.len();
                Ok(net_ok(Value::array(vec![
                    Value::Int(arr_len as i64),
                    Value::text(addr.to_string()),
                    Value::array(arr),
                ])))
            }
            Err(e) => Ok(net_err(e)),
        }
    }};
}

//==============================================================================
// Network Error Helpers
//==============================================================================

fn make_net_error(err: std::io::Error) -> Value {
    let variant = match err.kind() {
        ErrorKind::AddrInUse => "AddrInUse",
        ErrorKind::AddrNotAvailable => "AddrNotAvailable",
        ErrorKind::ConnectionRefused => "ConnectionRefused",
        ErrorKind::ConnectionReset => "ConnectionReset",
        ErrorKind::ConnectionAborted => "ConnectionAborted",
        ErrorKind::NetworkUnreachable => "NetworkUnreachable",
        ErrorKind::HostUnreachable => "HostUnreachable",
        ErrorKind::TimedOut => "TimedOut",
        ErrorKind::WouldBlock => "WouldBlock",
        ErrorKind::PermissionDenied => "PermissionDenied",
        ErrorKind::InvalidInput => "InvalidInput",
        ErrorKind::NotConnected => "NotConnected",
        ErrorKind::AlreadyExists => "AlreadyConnected",
        ErrorKind::BrokenPipe => "BrokenPipe",
        ErrorKind::UnexpectedEof => "UnexpectedEof",
        _ => {
            return Value::Enum {
                enum_name: "IoError".to_string(),
                variant: "Other".to_string(),
                payload: Some(Box::new(Value::text(err.to_string()))),
            };
        }
    };

    Value::Enum {
        enum_name: "IoError".to_string(),
        variant: variant.to_string(),
        payload: None,
    }
}

fn net_ok(val: Value) -> Value {
    Value::Enum {
        enum_name: "Result".to_string(),
        variant: "Ok".to_string(),
        payload: Some(Box::new(val)),
    }
}

fn net_err(err: std::io::Error) -> Value {
    Value::Enum {
        enum_name: "Result".to_string(),
        variant: "Err".to_string(),
        payload: Some(Box::new(make_net_error(err))),
    }
}

fn net_err_msg(msg: &str) -> Value {
    Value::Enum {
        enum_name: "Result".to_string(),
        variant: "Err".to_string(),
        payload: Some(Box::new(Value::Enum {
            enum_name: "IoError".to_string(),
            variant: "Other".to_string(),
            payload: Some(Box::new(Value::text(msg.to_string()))),
        })),
    }
}

/// Convert an io::Error to a numeric error code for SFFI return values.
/// Returns 0 for success (never called for Ok cases), non-zero for errors.
fn io_error_to_code(err: &std::io::Error) -> i64 {
    match err.kind() {
        ErrorKind::NotFound => 1,
        ErrorKind::PermissionDenied => 2,
        ErrorKind::ConnectionRefused => 3,
        ErrorKind::ConnectionReset => 4,
        ErrorKind::ConnectionAborted => 5,
        ErrorKind::NotConnected => 6,
        ErrorKind::AddrInUse => 7,
        ErrorKind::AddrNotAvailable => 8,
        ErrorKind::NetworkUnreachable => 9,
        ErrorKind::HostUnreachable => 10,
        ErrorKind::BrokenPipe => 11,
        ErrorKind::AlreadyExists => 12,
        ErrorKind::WouldBlock => 13,
        ErrorKind::InvalidInput => 14,
        ErrorKind::InvalidData => 15,
        ErrorKind::TimedOut => 16,
        ErrorKind::WriteZero => 17,
        ErrorKind::Interrupted => 18,
        ErrorKind::UnexpectedEof => 19,
        _ => 255, // Unknown error
    }
}

//==============================================================================
// Value Extraction Helpers for Networking
//==============================================================================

fn extract_socket_addr(args: &[Value], idx: usize) -> Result<SocketAddr, CompileError> {
    let addr_str = match args.get(idx) {
        Some(Value::Str(s)) => s.as_ref().clone(),
        Some(Value::Object { fields, .. }) => {
            // Handle SocketAddr object
            let ip = fields.get("ip").and_then(|v| match v {
                Value::Str(s) => Some(s.as_ref().clone()),
                _ => None,
            });
            let port = fields.get("port").and_then(|v| v.as_int().ok());
            match (ip, port) {
                (Some(ip), Some(port)) => format!("{}:{}", ip, port),
                _ => {
                    let ctx = ErrorContext::new()
                        .with_code(codes::INVALID_OPERATION)
                        .with_help("SocketAddr object must contain valid ip (string) and port (integer) fields");
                    return Err(CompileError::semantic_with_context(
                        "invalid SocketAddr object".to_string(),
                        ctx,
                    ));
                }
            }
        }
        _ => return Err(crate::error::factory::argument_must_be_socket_address(idx)),
    };

    addr_str
        .parse()
        .map_err(|_| crate::error::factory::invalid_socket_address(&addr_str))
}

fn extract_handle(args: &[Value], idx: usize) -> Result<i64, CompileError> {
    args.get(idx)
        .and_then(|v| v.as_int().ok())
        .ok_or_else(|| crate::error::factory::expected_handle(idx))
}

fn extract_bool(args: &[Value], idx: usize) -> Result<bool, CompileError> {
    match args.get(idx) {
        Some(Value::Bool(value)) => Ok(*value),
        _ => Err(crate::error::factory::argument_must_be(idx, "bool")),
    }
}

fn extract_timeout(args: &[Value], idx: usize) -> Option<Duration> {
    args.get(idx)
        .and_then(|v| v.as_int().ok())
        .filter(|&ns| ns > 0)
        .map(|ns| Duration::from_nanos(ns as u64))
}

fn extract_shutdown_how(args: &[Value], idx: usize) -> std::net::Shutdown {
    match args.get(idx) {
        Some(Value::Enum { variant, .. }) => match variant.as_str() {
            "Read" => std::net::Shutdown::Read,
            "Write" => std::net::Shutdown::Write,
            _ => std::net::Shutdown::Both,
        },
        Some(Value::Int(i)) => match i {
            0 => std::net::Shutdown::Read,
            1 => std::net::Shutdown::Write,
            _ => std::net::Shutdown::Both,
        },
        _ => std::net::Shutdown::Both,
    }
}

//==============================================================================
// TCP Functions
//==============================================================================

pub fn native_tcp_bind_interp(args: &[Value]) -> Result<Value, CompileError> {
    let addr = extract_socket_addr(args, 0)?;

    match TcpListener::bind(addr) {
        Ok(listener) => {
            let handle = allocate_socket(SocketHandle::TcpListener(listener));
            // Return tuple (handle, error_code) - 0 means success
            Ok(Value::Tuple(vec![Value::Int(handle), Value::Int(0)]))
        }
        Err(e) => Ok(Value::Tuple(vec![Value::Int(-1), Value::Int(io_error_to_code(&e))])),
    }
}

pub fn native_tcp_accept_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;

    match with_tcp_listener(handle, |listener| listener.accept()) {
        Ok((stream, peer_addr)) => {
            let stream_handle = allocate_socket(SocketHandle::TcpStream(stream));
            // Return tuple (stream_handle, peer_addr_string)
            Ok(net_ok(Value::array(vec![
                Value::Int(stream_handle),
                Value::text(peer_addr.to_string()),
            ])))
        }
        Err(e) => Ok(net_err(e)),
    }
}

pub fn native_tcp_connect_interp(args: &[Value]) -> Result<Value, CompileError> {
    let addr = extract_socket_addr(args, 0)?;

    match TcpStream::connect(addr) {
        Ok(stream) => {
            let local_addr = stream.local_addr().map(|a| a.to_string()).unwrap_or_default();
            let handle = allocate_socket(SocketHandle::TcpStream(stream));
            // Return tuple (handle, local_addr, error_code) - 0 means success
            Ok(Value::Tuple(vec![
                Value::Int(handle),
                Value::text(local_addr),
                Value::Int(0),
            ]))
        }
        Err(e) => Ok(Value::Tuple(vec![
            Value::Int(-1),
            Value::text(String::new()),
            Value::Int(io_error_to_code(&e)),
        ])),
    }
}

pub fn native_tcp_connect_timeout_interp(args: &[Value]) -> Result<Value, CompileError> {
    let addr = extract_socket_addr(args, 0)?;
    let timeout = extract_timeout(args, 1).unwrap_or(Duration::from_secs(30));

    net_result!(TcpStream::connect_timeout(&addr, timeout).map(|stream| {
        let local_addr = stream.local_addr().map(|a| a.to_string()).unwrap_or_default();
        let handle = allocate_socket(SocketHandle::TcpStream(stream));
        Value::array(vec![Value::Int(handle), Value::text(local_addr)])
    }))
}

pub fn native_tcp_read_interp(args: &[Value]) -> Result<Value, CompileError> {
    read_to_array!(args, 1, 4096, with_tcp_stream_mut, read)
}

pub fn native_tcp_write_interp(args: &[Value]) -> Result<Value, CompileError> {
    let data = extract_bytes(args, 1)?;
    with_tcp_stream_mut_op!(args, 0, |stream| stream.write(&data).map(|n| Value::Int(n as i64)))
}

pub fn native_tcp_flush_interp(args: &[Value]) -> Result<Value, CompileError> {
    with_tcp_stream_mut_op!(args, 0, |stream| stream.flush().map(|_| Value::Nil))
}

pub fn native_tcp_shutdown_interp(args: &[Value]) -> Result<Value, CompileError> {
    let how = extract_shutdown_how(args, 1);
    with_tcp_stream_op!(args, 0, |stream| stream.shutdown(how).map(|_| Value::Nil))
}

pub fn native_tcp_close_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;

    if release_socket(handle) {
        Ok(Value::Int(0)) // Success
    } else {
        Ok(Value::Int(14)) // InvalidInput error code
    }
}

pub fn rt_io_tcp_bind_interp(args: &[Value]) -> Result<Value, CompileError> {
    let addr = extract_socket_addr(args, 0)?;
    match TcpListener::bind(addr) {
        Ok(listener) => Ok(Value::Int(allocate_socket(SocketHandle::TcpListener(listener)))),
        Err(_) => Ok(Value::Int(-1)),
    }
}

pub fn rt_io_tcp_socket_create_interp(args: &[Value]) -> Result<Value, CompileError> {
    use socket2::{Domain, Protocol, Type};
    // family: 0 = IPv4, 1 = IPv6. Unknown values are contract failures and
    // must not silently select a provider family.
    let family = match args.first() {
        Some(Value::Int(family)) => *family,
        _ => return Err(crate::error::factory::argument_must_be(0, "i64")),
    };
    if family != 0 && family != 1 {
        return Ok(Value::Int(-1));
    }
    let domain = if family == 1 { Domain::IPV6 } else { Domain::IPV4 };
    match socket2::Socket::new(domain, Type::STREAM, Some(Protocol::TCP)) {
        Ok(socket) => Ok(Value::Int(allocate_socket(SocketHandle::RawSocket(socket)))),
        Err(_) => Ok(Value::Int(-1)),
    }
}

pub fn rt_io_tcp_bind_fd_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    let addr = extract_socket_addr(args, 1)?;
    let addr2: socket2::SockAddr = addr.into();
    let ok = with_raw_socket(handle, |socket| socket.bind(&addr2).is_ok());
    Ok(Value::Bool(ok))
}

pub fn rt_io_tcp_listen_interp(args: &[Value]) -> Result<Value, CompileError> {
    #[cfg(unix)]
    use std::os::unix::io::{FromRawFd, IntoRawFd};
    #[cfg(windows)]
    use std::os::windows::io::{FromRawSocket, IntoRawSocket};

    let handle = extract_handle(args, 0)?;
    let backlog = args.get(1).and_then(|v| v.as_int().ok()).unwrap_or(128) as i32;

    // Take the RawSocket out, listen, convert to TcpListener, reinsert.
    if !matches!(socket_entry(handle).as_deref(), Some(SocketHandle::RawSocket(_))) {
        return Ok(Value::Bool(false));
    }
    let Some((_, entry)) = SOCKET_HANDLES.remove(&handle) else {
        return Ok(Value::Bool(false));
    };
    // Another thread may still hold a clone of the entry mid-call; then the
    // socket cannot be consumed, so put it back and report failure.
    let socket = match Arc::try_unwrap(entry) {
        Ok(SocketHandle::RawSocket(socket)) => socket,
        Ok(other) => {
            SOCKET_HANDLES.insert(handle, Arc::new(other));
            return Ok(Value::Bool(false));
        }
        Err(shared) => {
            SOCKET_HANDLES.insert(handle, shared);
            return Ok(Value::Bool(false));
        }
    };
    if socket.listen(backlog).is_ok() {
        // Convert socket2::Socket → std::net::TcpListener via raw fd
        #[cfg(unix)]
        let listener = unsafe { TcpListener::from_raw_fd(socket.into_raw_fd()) };
        #[cfg(windows)]
        let listener = unsafe { TcpListener::from_raw_socket(socket.into_raw_socket()) };
        SOCKET_HANDLES.insert(handle, Arc::new(SocketHandle::TcpListener(listener)));
        return Ok(Value::Bool(true));
    }
    // listen failed — put socket back
    SOCKET_HANDLES.insert(handle, Arc::new(SocketHandle::RawSocket(socket)));
    Ok(Value::Bool(false))
}

pub fn rt_io_tcp_accept_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    match with_tcp_listener(handle, |listener| listener.accept()) {
        Ok((stream, _)) => Ok(Value::Int(allocate_socket(SocketHandle::TcpStream(stream)))),
        Err(_) => Ok(Value::Int(-1)),
    }
}

/// `rt_tls_server_upgrade_tcp(server, tcp_fd) -> i64`: interpreter TCP handles
/// live in `SOCKET_HANDLES`, not the runtime socket registry, so the stream is
/// handed to the runtime's rustls server here. The TCP handle is released only
/// when the runtime accepted the stream.
pub fn rt_tls_server_upgrade_tcp_interp(args: &[Value]) -> Result<Value, CompileError> {
    let server = extract_handle(args, 0)?;
    let tcp = extract_handle(args, 1)?;
    let Ok(stream) = with_tcp_stream(tcp, |stream| stream.try_clone()) else {
        return Ok(Value::Int(-1));
    };
    let conn = simple_runtime::value::net::tls_server_upgrade_stream(server, stream);
    if conn >= 0 {
        release_socket(tcp);
    }
    Ok(Value::Int(conn))
}

/// `rt_tls_client_upgrade_tcp(tcp_fd, server_name) -> i64`: STARTTLS client
/// upgrade of an interpreter TCP handle. The returned handle is a runtime
/// rustls client connection, so the existing `rt_tls_client_*` delegates read,
/// write and close it. The TCP handle is released only on success.
pub fn rt_tls_client_upgrade_tcp_interp(args: &[Value]) -> Result<Value, CompileError> {
    let tcp = extract_handle(args, 0)?;
    let Some(Value::Str(server_name)) = args.get(1) else {
        return Err(crate::error::factory::argument_must_be(1, "text"));
    };
    let Ok(stream) = with_tcp_stream(tcp, |stream| stream.try_clone()) else {
        return Ok(Value::Int(-1));
    };
    let conn = simple_runtime::value::net::tls_client_upgrade_stream(stream, server_name.as_str());
    if conn >= 0 {
        release_socket(tcp);
    }
    Ok(Value::Int(conn))
}

/// `rt_io_tcp_probe_peer(fd) -> i64`: non-consuming peer probe,
/// 0=Alive 1=Closed 2=DataPending 3=Unsupported (unknown handle).
pub fn rt_io_tcp_probe_peer_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    let code = with_tcp_stream(handle, |stream| Ok(simple_runtime::value::net::tcp_probe_peer_stream(stream)))
        .unwrap_or(3);
    Ok(Value::Int(code))
}

pub fn rt_io_tcp_accept_timeout_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    let timeout_ms = args
        .get(1)
        .and_then(|v| v.as_int().ok())
        .ok_or_else(|| crate::error::factory::argument_must_be(1, "i64"))?;
    if timeout_ms <= 0 {
        return Ok(Value::Int(-1));
    }
    let bounded_ms = timeout_ms.min(i32::MAX as i64) as u64;
    let deadline = std::time::Instant::now() + Duration::from_millis(bounded_ms);
    loop {
        let accept_result = with_tcp_listener(handle, |listener| {
            listener.set_nonblocking(true).ok();
            let result = listener.accept();
            listener.set_nonblocking(false).ok();
            result
        });
        match accept_result {
            Ok((stream, _)) => return Ok(Value::Int(allocate_socket(SocketHandle::TcpStream(stream)))),
            Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                if std::time::Instant::now() >= deadline {
                    return Ok(Value::Int(-1));
                }
                std::thread::sleep(Duration::from_millis(1));
            }
            Err(_) => return Ok(Value::Int(-1)),
        }
    }
}

pub fn rt_io_tcp_connect_interp(args: &[Value]) -> Result<Value, CompileError> {
    let addr = extract_socket_addr(args, 0)?;
    match TcpStream::connect(addr) {
        Ok(stream) => Ok(Value::Int(allocate_socket(SocketHandle::TcpStream(stream)))),
        Err(_) => Ok(Value::Int(-1)),
    }
}

pub fn rt_io_tcp_connect_timeout_interp(args: &[Value]) -> Result<Value, CompileError> {
    let addr = extract_socket_addr(args, 0)?;
    let timeout_ms = args
        .get(1)
        .and_then(|v| v.as_int().ok())
        .ok_or_else(|| crate::error::factory::argument_must_be(1, "i64"))?;
    if timeout_ms <= 0 {
        return Ok(Value::Int(-1));
    }
    let timeout = Duration::from_millis(timeout_ms as u64);
    match TcpStream::connect_timeout(&addr, timeout) {
        Ok(stream) => Ok(Value::Int(allocate_socket(SocketHandle::TcpStream(stream)))),
        Err(_) => Ok(Value::Int(-1)),
    }
}

pub fn rt_io_tcp_connect_start_interp(args: &[Value]) -> Result<Value, CompileError> {
    let addr = match extract_socket_addr(args, 0) {
        Ok(a) => a,
        Err(_) => return Ok(Value::Int(-1)),
    };
    match simple_runtime::value::net::tcp_connect_start_addr(addr) {
        Ok(stream) => Ok(Value::Int(allocate_socket(SocketHandle::TcpStream(stream)))),
        Err(_) => Ok(Value::Int(-1)),
    }
}

pub fn rt_io_tcp_connect_poll_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    let state = with_tcp_stream(handle, |stream| {
        Ok(simple_runtime::value::net::tcp_connect_poll_stream(stream))
    })
    .unwrap_or(-1);
    Ok(Value::Int(state))
}

pub fn rt_dns_lookup_start_interp(args: &[Value]) -> Result<Value, CompileError> {
    let host = match args.first() {
        Some(Value::Str(s)) => s.as_str(),
        _ => return Ok(Value::Int(-1)),
    };
    Ok(Value::Int(simple_runtime::value::net::dns_lookup_start_host(host)))
}

pub fn rt_dns_lookup_poll_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    match simple_runtime::value::net::dns_lookup_poll_handle(handle) {
        None => Ok(Value::Nil),
        Some(joined) => Ok(Value::text(joined)),
    }
}

pub fn rt_dns_lookup_cancel_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    Ok(Value::Bool(simple_runtime::value::net::dns_lookup_cancel_handle(handle)))
}

pub fn rt_dns_lookup_interp(args: &[Value]) -> Result<Value, CompileError> {
    let host = match args.first() {
        Some(Value::Str(s)) => s.as_str(),
        _ => return Ok(Value::text(String::new())),
    };
    let iter = match resolve_socket_addrs_with_timeout(format!("{host}:0"), DNS_LOOKUP_TIMEOUT) {
        Ok(iter) => iter,
        Err(_) => return Ok(Value::text(String::new())),
    };
    let mut addresses: Vec<String> = Vec::new();
    for addr in iter {
        let ip = addr.ip().to_string();
        if !addresses.iter().any(|existing| existing == &ip) {
            addresses.push(ip);
        }
    }
    Ok(Value::text(addresses.join(",")))
}

pub fn rt_io_tcp_read_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    let requested_size = args.get(1).and_then(|v| v.as_int().ok()).unwrap_or(4096);
    if requested_size < 0 {
        return Ok(Value::Nil);
    }
    let size = requested_size as usize;
    let mut buf = vec![0u8; size];
    match with_tcp_stream_mut(handle, |stream| stream.read(&mut buf)) {
        Ok(n) => {
            buf.truncate(n);
            Ok(Value::array(
                buf.into_iter().map(|b| Value::Int(b as i64)).collect::<Vec<Value>>(),
            ))
        }
        Err(_) => Ok(Value::Nil),
    }
}

pub fn rt_io_tcp_read_exact_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    let size = args.get(1).and_then(|v| v.as_int().ok()).unwrap_or(4096).max(0) as usize;
    let mut buf = vec![0u8; size];
    match with_tcp_stream_mut(handle, |stream| stream.read_exact(&mut buf)) {
        Ok(()) => Ok(Value::array(
            buf.into_iter().map(|b| Value::Int(b as i64)).collect::<Vec<Value>>(),
        )),
        Err(_) => Ok(Value::array(Vec::new())),
    }
}

pub fn rt_io_tcp_read_exact_len_interp(args: &[Value]) -> Result<Value, CompileError> {
    let bytes = rt_io_tcp_read_exact_interp(args)?;
    match bytes {
        Value::Array(items) => Ok(Value::Int(items.len() as i64)),
        _ => Ok(Value::Int(-1)),
    }
}

fn read_line_chunked_interp(stream: &mut &TcpStream, mut out: Option<&mut Vec<u8>>) -> std::io::Result<i64> {
    let mut total = 0i64;
    let mut chunk = [0u8; 1024];
    loop {
        match stream.peek(&mut chunk) {
            Ok(0) => return Ok(total),
            Ok(n) => {
                let read = &chunk[..n];
                let newline_at = read.iter().position(|&byte| byte == b'\n');
                let take_len = match newline_at {
                    Some(newline) => newline + 1,
                    None => n,
                };
                stream.read_exact(&mut chunk[..take_len])?;
                if let Some(buf) = out.as_deref_mut() {
                    buf.extend_from_slice(&chunk[..take_len]);
                }
                total += take_len as i64;
                if newline_at.is_some() || total >= 8192 {
                    return Ok(total);
                }
            }
            Err(err) if err.kind() == std::io::ErrorKind::WouldBlock => return Ok(total),
            Err(err) => return Err(err),
        }
    }
}

pub fn rt_io_tcp_read_line_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    let mut out: Vec<u8> = Vec::new();
    let result = with_tcp_stream_mut(handle, |stream| read_line_chunked_interp(stream, Some(&mut out)));
    match result {
        Ok(_) => {
            if out.is_empty() {
                Ok(Value::Nil)
            } else {
                Ok(Value::text(String::from_utf8_lossy(&out).into_owned()))
            }
        }
        Err(_) => Ok(Value::Nil),
    }
}

pub fn rt_io_tcp_drain_line_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    match with_tcp_stream_mut(handle, |stream| read_line_chunked_interp(stream, None)) {
        Ok(0) => Ok(Value::Int(-1)),
        Ok(n) => Ok(Value::Int(n)),
        Err(_) => Ok(Value::Int(-1)),
    }
}

pub fn rt_io_tcp_write_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    let data = extract_bytes(args, 1)?;
    match with_tcp_stream_mut(handle, |stream| stream.write(&data)) {
        Ok(n) => Ok(Value::Int(n as i64)),
        Err(_) => Ok(Value::Int(-1)),
    }
}

pub fn rt_io_tcp_write_text_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    let text = match args.get(1) {
        Some(Value::Str(s)) => s.as_bytes().to_vec(),
        None => Vec::new(),
        _ => Vec::new(),
    };
    let text_len = text.len() as i64;
    match with_tcp_stream_mut(handle, |stream| stream.write_all(&text)) {
        Ok(()) => Ok(Value::Int(text_len)),
        Err(_) => Ok(Value::Int(-1)),
    }
}

pub fn rt_io_tcp_write_http_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    let parts = match args.get(1) {
        Some(Value::Array(arr)) => arr.clone(),
        _ => Arc::new(crate::value::ArrayData::default()),
    };
    match with_tcp_stream_mut(handle, |stream| {
        for part in parts.iter() {
            if let Value::Str(s) = part {
                stream.write_all(s.as_bytes())?;
            }
        }
        Ok(())
    }) {
        Ok(()) => Ok(Value::Bool(true)),
        Err(_) => Ok(Value::Bool(false)),
    }
}

pub fn rt_io_tcp_write_all_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    let data = extract_bytes(args, 1)?;
    eprintln!("[rt_io_tcp_write_all] len={}", data.len());
    match with_tcp_stream_mut(handle, |stream| stream.write_all(&data)) {
        Ok(()) => Ok(Value::Bool(true)),
        Err(_) => Ok(Value::Bool(false)),
    }
}

pub fn rt_io_tcp_write_text_read_exact_len_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    let text = match args.get(1) {
        Some(Value::Str(s)) => s.as_bytes().to_vec(),
        _ => Vec::new(),
    };
    let text_len = text.len();
    match with_tcp_stream_mut(handle, |stream| {
        stream.write_all(&text)?;
        let mut buffer = vec![0u8; text_len];
        stream.read_exact(&mut buffer)?;
        Ok(text_len)
    }) {
        Ok(n) => Ok(Value::Int(n as i64)),
        Err(_) => Ok(Value::Int(-1)),
    }
}

pub fn rt_io_tcp_flush_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    Ok(Value::Bool(
        with_tcp_stream_mut(handle, |stream| stream.flush()).is_ok(),
    ))
}

pub fn rt_io_tcp_close_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    Ok(Value::Bool(release_socket(handle)))
}

pub fn rt_io_tcp_local_addr_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    match with_tcp_listener(handle, |listener| listener.local_addr()) {
        Ok(addr) => Ok(Value::text(addr.to_string())),
        Err(_) => match with_tcp_stream(handle, |stream| stream.local_addr()) {
            Ok(addr) => Ok(Value::text(addr.to_string())),
            Err(_) => Ok(Value::Nil),
        },
    }
}

pub fn rt_io_tcp_peer_addr_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    match with_tcp_stream(handle, |stream| stream.peer_addr()) {
        Ok(addr) => Ok(Value::text(addr.to_string())),
        Err(_) => Ok(Value::Nil),
    }
}

pub fn native_tcp_set_nodelay_interp(args: &[Value]) -> Result<Value, CompileError> {
    set_bool_op!(args, with_tcp_stream, set_nodelay, true)
}

pub fn rt_io_tcp_set_nodelay_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    let enabled = args.get(1).map(|v| v.truthy()).unwrap_or(true);
    Ok(Value::Bool(
        with_tcp_stream(handle, |stream| stream.set_nodelay(enabled)).is_ok(),
    ))
}

pub fn rt_io_tcp_set_nonblocking_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    let flag = args.get(1).map(|v| v.truthy()).unwrap_or(true);
    let stream_ok = with_tcp_stream(handle, |stream| stream.set_nonblocking(flag)).is_ok();
    if stream_ok {
        return Ok(Value::Bool(true));
    }
    Ok(Value::Bool(
        with_tcp_listener(handle, |listener| listener.set_nonblocking(flag)).is_ok(),
    ))
}

#[cfg(unix)]
pub fn rt_io_tcp_set_reuseport_interp(args: &[Value]) -> Result<Value, CompileError> {
    use std::os::unix::io::{AsRawFd, FromRawFd, IntoRawFd};
    let handle = extract_handle(args, 0)?;
    let enabled = args.get(1).map(|v| v.truthy()).unwrap_or(true);
    // Try RawSocket first — pre-bind path needs this
    let raw_ok = with_raw_socket(handle, |socket| socket.set_reuse_port(enabled).is_ok());
    if raw_ok {
        return Ok(Value::Bool(true));
    }
    // Try listener — SO_REUSEPORT is primarily for listeners
    let listener_ok = with_tcp_listener(handle, |listener| {
        let fd = listener.as_raw_fd();
        let socket = unsafe { socket2::Socket::from_raw_fd(fd) };
        let result = socket.set_reuse_port(enabled);
        // into_raw_fd() prevents Socket::drop from closing the fd
        let _ = socket.into_raw_fd();
        result
    })
    .is_ok();
    if listener_ok {
        return Ok(Value::Bool(true));
    }
    Ok(Value::Bool(
        with_tcp_stream(handle, |stream| {
            let fd = stream.as_raw_fd();
            let socket = unsafe { socket2::Socket::from_raw_fd(fd) };
            let result = socket.set_reuse_port(enabled);
            let _ = socket.into_raw_fd();
            result
        })
        .is_ok(),
    ))
}

#[cfg(not(unix))]
pub fn rt_io_tcp_set_reuseport_interp(_args: &[Value]) -> Result<Value, CompileError> {
    // SO_REUSEPORT is not available on non-Unix platforms
    Ok(Value::Bool(false))
}

pub fn rt_io_tcp_set_reuseaddr_interp(args: &[Value]) -> Result<Value, CompileError> {
    #[cfg(unix)]
    use std::os::unix::io::{AsRawFd, FromRawFd, IntoRawFd};
    #[cfg(windows)]
    use std::os::windows::io::{AsRawSocket, FromRawSocket, IntoRawSocket};

    let handle = extract_handle(args, 0)?;
    let enabled = args.get(1).map(|v| v.truthy()).unwrap_or(true);
    // Try RawSocket first — pre-bind path needs this
    let raw_ok = with_raw_socket(handle, |socket| socket.set_reuse_address(enabled).is_ok());
    if raw_ok {
        return Ok(Value::Bool(true));
    }
    // Try listener — SO_REUSEADDR is primarily for listeners
    let listener_ok = with_tcp_listener(handle, |listener| {
        #[cfg(unix)]
        let socket = unsafe { socket2::Socket::from_raw_fd(listener.as_raw_fd()) };
        #[cfg(windows)]
        let socket = unsafe { socket2::Socket::from_raw_socket(listener.as_raw_socket()) };
        let result = socket.set_reuse_address(enabled);
        #[cfg(unix)]
        let _ = socket.into_raw_fd();
        #[cfg(windows)]
        let _ = socket.into_raw_socket();
        result
    })
    .is_ok();
    if listener_ok {
        return Ok(Value::Bool(true));
    }
    Ok(Value::Bool(
        with_tcp_stream(handle, |stream| {
            #[cfg(unix)]
            let socket = unsafe { socket2::Socket::from_raw_fd(stream.as_raw_fd()) };
            #[cfg(windows)]
            let socket = unsafe { socket2::Socket::from_raw_socket(stream.as_raw_socket()) };
            let result = socket.set_reuse_address(enabled);
            #[cfg(unix)]
            let _ = socket.into_raw_fd();
            #[cfg(windows)]
            let _ = socket.into_raw_socket();
            result
        })
        .is_ok(),
    ))
}

pub fn native_tcp_set_read_timeout_interp(args: &[Value]) -> Result<Value, CompileError> {
    set_timeout_op!(args, with_tcp_stream, set_read_timeout)
}

pub fn rt_io_tcp_set_read_timeout_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    let timeout_ms = args
        .get(1)
        .and_then(|v| v.as_int().ok())
        .ok_or_else(|| crate::error::factory::argument_must_be(1, "i64"))?;
    let timeout = if timeout_ms <= 0 {
        None
    } else {
        Some(Duration::from_millis(timeout_ms as u64))
    };
    Ok(Value::Bool(
        with_tcp_stream(handle, |stream| stream.set_read_timeout(timeout)).is_ok(),
    ))
}

pub fn native_tcp_set_write_timeout_interp(args: &[Value]) -> Result<Value, CompileError> {
    set_timeout_op!(args, with_tcp_stream, set_write_timeout)
}

pub fn rt_io_tcp_set_write_timeout_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    let timeout_ms = args
        .get(1)
        .and_then(|v| v.as_int().ok())
        .ok_or_else(|| crate::error::factory::argument_must_be(1, "i64"))?;
    let timeout = if timeout_ms <= 0 {
        None
    } else {
        Some(Duration::from_millis(timeout_ms as u64))
    };
    Ok(Value::Bool(
        with_tcp_stream(handle, |stream| stream.set_write_timeout(timeout)).is_ok(),
    ))
}

pub fn native_tcp_get_nodelay_interp(args: &[Value]) -> Result<Value, CompileError> {
    with_tcp_stream_op!(args, 0, |stream| stream.nodelay().map(Value::Bool))
}

pub fn rt_io_tcp_shutdown_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    let how = extract_shutdown_how(args, 1);
    Ok(Value::Bool(
        with_tcp_stream(handle, |stream| stream.shutdown(how)).is_ok(),
    ))
}

pub fn native_tcp_peek_interp(args: &[Value]) -> Result<Value, CompileError> {
    read_to_array!(args, 1, 4096, with_tcp_stream, peek)
}

//==============================================================================
// UDP Functions
//==============================================================================

pub fn native_udp_bind_interp(args: &[Value]) -> Result<Value, CompileError> {
    let addr = extract_socket_addr(args, 0)?;

    match UdpSocket::bind(addr) {
        Ok(socket) => {
            let handle = allocate_socket(SocketHandle::UdpSocket(socket));
            // Return tuple (handle, error_code) - 0 means success
            Ok(Value::Tuple(vec![Value::Int(handle), Value::Int(0)]))
        }
        Err(e) => Ok(Value::Tuple(vec![Value::Int(-1), Value::Int(io_error_to_code(&e))])),
    }
}

pub fn rt_io_udp_bind_interp(args: &[Value]) -> Result<Value, CompileError> {
    let addr = extract_socket_addr(args, 0)?;
    match UdpSocket::bind(addr) {
        Ok(socket) => Ok(Value::Int(allocate_socket(SocketHandle::UdpSocket(socket)))),
        Err(_) => Ok(Value::Int(-1)),
    }
}

pub fn rt_io_udp_close_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    Ok(Value::Bool(release_socket(handle)))
}

pub fn rt_io_udp_connect_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    let addr = extract_socket_addr(args, 1)?;
    Ok(Value::Bool(
        with_udp_socket(handle, |socket| socket.connect(addr)).is_ok(),
    ))
}

pub fn rt_io_udp_set_broadcast_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    let enabled = extract_bool(args, 1)?;
    Ok(Value::Bool(
        with_udp_socket(handle, |socket| socket.set_broadcast(enabled)).is_ok(),
    ))
}

pub fn rt_io_udp_set_read_timeout_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    let timeout_ms = args
        .get(1)
        .and_then(|value| value.as_int().ok())
        .ok_or_else(|| crate::error::factory::argument_must_be(1, "i64"))?;
    let timeout = if timeout_ms <= 0 {
        None
    } else {
        Some(Duration::from_millis(timeout_ms as u64))
    };
    Ok(Value::Bool(
        with_udp_socket(handle, |socket| socket.set_read_timeout(timeout)).is_ok(),
    ))
}

pub fn rt_io_udp_set_nonblocking_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    let enabled = extract_bool(args, 1)?;
    Ok(Value::Bool(
        with_udp_socket(handle, |socket| socket.set_nonblocking(enabled)).is_ok(),
    ))
}

pub fn rt_io_udp_set_multicast_loop_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    let enabled = extract_bool(args, 1)?;
    Ok(Value::Bool(
        with_udp_socket(handle, |socket| match socket.local_addr()?.ip() {
            std::net::IpAddr::V4(_) => socket.set_multicast_loop_v4(enabled),
            std::net::IpAddr::V6(_) => socket.set_multicast_loop_v6(enabled),
        })
        .is_ok(),
    ))
}

fn rt_io_udp_multicast_membership_interp(args: &[Value], join: bool) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    let address = match args.get(1) {
        Some(Value::Str(address)) => address.parse::<std::net::IpAddr>().ok(),
        _ => None,
    };
    let Some(address) = address else {
        return Ok(Value::Bool(false));
    };
    Ok(Value::Bool(
        with_udp_socket(handle, |socket| match address {
            std::net::IpAddr::V4(address) => {
                if join {
                    socket.join_multicast_v4(&address, &std::net::Ipv4Addr::UNSPECIFIED)
                } else {
                    socket.leave_multicast_v4(&address, &std::net::Ipv4Addr::UNSPECIFIED)
                }
            }
            std::net::IpAddr::V6(address) => {
                if join {
                    socket.join_multicast_v6(&address, 0)
                } else {
                    socket.leave_multicast_v6(&address, 0)
                }
            }
        })
        .is_ok(),
    ))
}

pub fn rt_io_udp_join_multicast_interp(args: &[Value]) -> Result<Value, CompileError> {
    rt_io_udp_multicast_membership_interp(args, true)
}

pub fn rt_io_udp_leave_multicast_interp(args: &[Value]) -> Result<Value, CompileError> {
    rt_io_udp_multicast_membership_interp(args, false)
}

fn extract_udp_payload_size(args: &[Value], idx: usize) -> Result<Option<usize>, CompileError> {
    let size = args
        .get(idx)
        .and_then(|value| value.as_int().ok())
        .ok_or_else(|| crate::error::factory::argument_must_be(idx, "i64"))?;
    if !(0..=65_535).contains(&size) {
        return Ok(None);
    }
    Ok(Some(size as usize))
}

pub fn rt_io_udp_recv_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    let Some(size) = extract_udp_payload_size(args, 1)? else {
        return Ok(Value::Nil);
    };
    let mut bytes = vec![0u8; size];
    match with_udp_socket(handle, |socket| socket.recv(&mut bytes)) {
        Ok(received) => {
            bytes.truncate(received);
            Ok(Value::byte_array(bytes))
        }
        Err(_) => Ok(Value::Nil),
    }
}

pub fn rt_io_udp_recv_from_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    let Some(size) = extract_udp_payload_size(args, 1)? else {
        return Ok(Value::Nil);
    };
    let mut bytes = vec![0u8; size];
    match with_udp_socket(handle, |socket| socket.recv_from(&mut bytes)) {
        Ok((received, peer)) => {
            bytes.truncate(received);
            let data = Value::byte_array(bytes);
            Ok(Value::Tuple(vec![data, Value::text(peer.to_string())]))
        }
        Err(_) => Ok(Value::Nil),
    }
}

pub fn rt_io_udp_send_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    let bytes = extract_bytes(args, 1)?;
    Ok(Value::Int(
        with_udp_socket(handle, |socket| socket.send(&bytes))
            .map(|sent| sent as i64)
            .unwrap_or(-1),
    ))
}

pub fn rt_io_udp_send_to_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    let bytes = extract_bytes(args, 1)?;
    let address = extract_socket_addr(args, 2)?;
    Ok(Value::Int(
        with_udp_socket(handle, |socket| socket.send_to(&bytes, address))
            .map(|sent| sent as i64)
            .unwrap_or(-1),
    ))
}

pub fn rt_io_udp_local_addr_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    Ok(match with_udp_socket(handle, |socket| socket.local_addr()) {
        Ok(address) => Value::text(address.to_string()),
        Err(_) => Value::Nil,
    })
}

pub fn native_udp_connect_interp(args: &[Value]) -> Result<Value, CompileError> {
    let addr = extract_socket_addr(args, 1)?;
    with_udp_socket_op!(args, 0, |socket| socket.connect(addr).map(|_| Value::Nil))
}

pub fn native_udp_recv_from_interp(args: &[Value]) -> Result<Value, CompileError> {
    read_from_to_array!(args, 1, 65535, recv_from)
}

pub fn native_udp_recv_interp(args: &[Value]) -> Result<Value, CompileError> {
    read_to_array!(args, 1, 65535, with_udp_socket, recv)
}

pub fn native_udp_send_to_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    let data = extract_bytes(args, 1)?;
    // args[2] is len, which we skip since we get length from the array
    let addr = extract_socket_addr(args, 3)?;

    match with_udp_socket(handle, |socket| socket.send_to(&data, addr)) {
        // Return tuple (bytes_sent, error_code) - error_code 0 means success
        Ok(n) => Ok(Value::Tuple(vec![Value::Int(n as i64), Value::Int(0)])),
        Err(e) => Ok(Value::Tuple(vec![Value::Int(0), Value::Int(io_error_to_code(&e))])),
    }
}

pub fn native_udp_send_interp(args: &[Value]) -> Result<Value, CompileError> {
    let data = extract_bytes(args, 1)?;
    with_udp_socket_op!(args, 0, |socket| socket.send(&data).map(|n| Value::Int(n as i64)))
}

pub fn native_udp_set_broadcast_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    let broadcast = args.get(1).map(|v| v.truthy()).unwrap_or(true);

    match with_udp_socket(handle, |socket| socket.set_broadcast(broadcast)) {
        Ok(()) => Ok(Value::Int(0)), // Success
        Err(e) => Ok(Value::Int(io_error_to_code(&e))),
    }
}

pub fn native_udp_set_ttl_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;
    let ttl = args.get(1).and_then(|v| v.as_int().ok()).unwrap_or(64) as u32;

    match with_udp_socket(handle, |socket| socket.set_ttl(ttl)) {
        Ok(()) => Ok(Value::Int(0)), // Success
        Err(e) => Ok(Value::Int(io_error_to_code(&e))),
    }
}

pub fn native_udp_close_interp(args: &[Value]) -> Result<Value, CompileError> {
    let handle = extract_handle(args, 0)?;

    if release_socket(handle) {
        Ok(Value::Int(0)) // Success
    } else {
        Ok(Value::Int(14)) // InvalidInput error code
    }
}

pub fn native_udp_peek_from_interp(args: &[Value]) -> Result<Value, CompileError> {
    read_from_to_array!(args, 1, 65535, peek_from)
}

pub fn native_udp_peek_interp(args: &[Value]) -> Result<Value, CompileError> {
    read_to_array!(args, 1, 65535, with_udp_socket, peek)
}

pub fn native_udp_peer_addr_interp(args: &[Value]) -> Result<Value, CompileError> {
    with_udp_socket_op!(args, 0, |socket| socket
        .peer_addr()
        .map(|addr| Value::text(addr.to_string())))
}

pub fn native_udp_set_multicast_loop_interp(args: &[Value]) -> Result<Value, CompileError> {
    let on = args.get(1).map(|v| v.truthy()).unwrap_or(true);
    with_udp_socket_op!(args, 0, |socket| {
        socket
            .set_multicast_loop_v4(on)
            .or_else(|_| socket.set_multicast_loop_v6(on))
            .map(|_| Value::Nil)
    })
}

pub fn native_udp_set_multicast_ttl_interp(args: &[Value]) -> Result<Value, CompileError> {
    let ttl = args.get(1).and_then(|v| v.as_int().ok()).unwrap_or(1) as u32;
    with_udp_socket_op!(args, 0, |socket| socket.set_multicast_ttl_v4(ttl).map(|_| Value::Nil))
}

pub fn native_udp_set_read_timeout_interp(args: &[Value]) -> Result<Value, CompileError> {
    set_timeout_op!(args, with_udp_socket, set_read_timeout)
}

pub fn native_udp_set_write_timeout_interp(args: &[Value]) -> Result<Value, CompileError> {
    set_timeout_op!(args, with_udp_socket, set_write_timeout)
}

pub fn native_udp_get_broadcast_interp(args: &[Value]) -> Result<Value, CompileError> {
    with_udp_socket_op!(args, 0, |socket| socket.broadcast().map(Value::Bool))
}

pub fn native_udp_get_ttl_interp(args: &[Value]) -> Result<Value, CompileError> {
    with_udp_socket_op!(args, 0, |socket| socket.ttl().map(|ttl| Value::Int(ttl as i64)))
}

pub fn native_udp_join_multicast_v4_interp(args: &[Value]) -> Result<Value, CompileError> {
    let multiaddr = args.get(1).and_then(|v| v.as_int().ok()).unwrap_or(0) as u32;
    let interface = args.get(2).and_then(|v| v.as_int().ok()).unwrap_or(0) as u32;
    let multi = std::net::Ipv4Addr::from(multiaddr.to_be_bytes());
    let iface = std::net::Ipv4Addr::from(interface.to_be_bytes());

    with_udp_socket_op!(args, 0, |socket| socket
        .join_multicast_v4(&multi, &iface)
        .map(|_| Value::Nil))
}

pub fn native_udp_leave_multicast_v4_interp(args: &[Value]) -> Result<Value, CompileError> {
    let multiaddr = args.get(1).and_then(|v| v.as_int().ok()).unwrap_or(0) as u32;
    let interface = args.get(2).and_then(|v| v.as_int().ok()).unwrap_or(0) as u32;
    let multi = std::net::Ipv4Addr::from(multiaddr.to_be_bytes());
    let iface = std::net::Ipv4Addr::from(interface.to_be_bytes());

    with_udp_socket_op!(args, 0, |socket| socket
        .leave_multicast_v4(&multi, &iface)
        .map(|_| Value::Nil))
}

pub fn native_udp_join_multicast_v6_interp(args: &[Value]) -> Result<Value, CompileError> {
    let interface = args.get(2).and_then(|v| v.as_int().ok()).unwrap_or(0) as u32;
    let multi = match args.get(1) {
        Some(Value::Array(arr)) if arr.len() >= 16 => {
            let mut bytes = [0u8; 16];
            for (i, v) in arr.iter().take(16).enumerate() {
                bytes[i] = v.as_int().unwrap_or(0) as u8;
            }
            std::net::Ipv6Addr::from(bytes)
        }
        _ => std::net::Ipv6Addr::UNSPECIFIED,
    };

    with_udp_socket_op!(args, 0, |socket| socket
        .join_multicast_v6(&multi, interface)
        .map(|_| Value::Nil))
}

pub fn native_udp_leave_multicast_v6_interp(args: &[Value]) -> Result<Value, CompileError> {
    let interface = args.get(2).and_then(|v| v.as_int().ok()).unwrap_or(0) as u32;
    let multi = match args.get(1) {
        Some(Value::Array(arr)) if arr.len() >= 16 => {
            let mut bytes = [0u8; 16];
            for (i, v) in arr.iter().take(16).enumerate() {
                bytes[i] = v.as_int().unwrap_or(0) as u8;
            }
            std::net::Ipv6Addr::from(bytes)
        }
        _ => std::net::Ipv6Addr::UNSPECIFIED,
    };

    with_udp_socket_op!(args, 0, |socket| socket
        .leave_multicast_v6(&multi, interface)
        .map(|_| Value::Nil))
}

//==============================================================================
// HTTP Functions
//==============================================================================

pub fn native_http_send_interp(args: &[Value]) -> Result<Value, CompileError> {
    // Extract request details
    let method = match args.first() {
        Some(Value::Enum { variant, .. }) => variant.clone(),
        Some(Value::Str(s)) => s.as_ref().clone(),
        _ => "GET".to_string(),
    };

    let url = match args.get(1) {
        Some(Value::Str(s)) => s.as_ref().clone(),
        Some(Value::Object { fields, .. }) => {
            // Handle HttpUrl object
            fields
                .get("url")
                .and_then(|v| match v {
                    Value::Str(s) => Some(s.as_ref().clone()),
                    _ => None,
                })
                .unwrap_or_default()
        }
        _ => return Ok(net_err_msg("invalid URL")),
    };

    let body = match args.get(2) {
        Some(Value::Array(arr)) => Some(
            arr.iter()
                .filter_map(|v| v.as_int().ok().map(|i| i as u8))
                .collect::<Vec<_>>(),
        ),
        Some(Value::Str(s)) => Some(s.as_bytes().to_vec()),
        _ => None,
    };

    let timeout = extract_timeout(args, 3);

    // Build and send request using ureq
    let method_str = method.to_uppercase();
    let mut request = ureq::request(&method_str, &url);

    if let Some(t) = timeout {
        request = request.timeout(t);
    }

    let response = if let Some(body_data) = body {
        request.send_bytes(&body_data)
    } else {
        request.call()
    };

    match response {
        Ok(resp) => {
            let status = resp.status();
            let body_str = resp.into_string().unwrap_or_default();

            // Return response object
            let mut fields = HashMap::new();
            fields.insert("status".to_string(), Value::Int(status as i64));
            fields.insert("body".to_string(), Value::text(body_str));

            Ok(net_ok(Value::Object {
                class: "HttpResponse".to_string(),
                fields: Arc::new(fields),
            }))
        }
        Err(e) => {
            let error_msg = match e {
                ureq::Error::Status(code, _) => format!("HTTP status {}", code),
                ureq::Error::Transport(t) => format!("Transport error: {:?}", t.kind()),
            };
            Ok(net_err_msg(&error_msg))
        }
    }
}

/// Clear all socket handles and network state.
///
/// This should be called between test runs to prevent memory leaks
/// from unclosed sockets.
pub fn clear_net_state() {
    #[cfg(test)]
    let _guard = NET_TEST_REGISTRY_LOCK.write().unwrap_or_else(|e| e.into_inner());
    // Drop all socket handles (this closes them)
    SOCKET_HANDLES.clear();
}

#[cfg(test)]
mod tcp_read_contract_tests {
    use super::*;

    /// seed_http_server_handle_connection_dispatch_2026-09-04: a stream
    /// accepted on one thread (serve_loop) must be usable and closable from
    /// the worker thread that serves it. With a thread_local registry the
    /// worker saw "invalid socket handle" and the client hung forever.
    #[test]
    fn tcp_handle_accepted_on_one_thread_is_served_from_another() {
        let _net_guard = lock_net_test_registry_shared();
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind loopback");
        let addr = listener.local_addr().expect("local addr");
        let mut client = TcpStream::connect(addr).expect("connect");
        let (accepted, _) = listener.accept().expect("accept");
        let id = allocate_socket(SocketHandle::TcpStream(accepted));
        let worker = std::thread::spawn(move || {
            let wrote = with_tcp_stream_mut(id, |stream| stream.write_all(b"served")).is_ok();
            (wrote, release_socket(id))
        });
        let (wrote, released) = worker.join().expect("worker thread");
        assert!(wrote, "worker thread could not write to a handle accepted elsewhere");
        assert!(released, "worker thread could not close a handle accepted elsewhere");
        let mut got = String::new();
        client.read_to_string(&mut got).expect("client read");
        assert_eq!(got, "served");
    }

    #[test]
    fn refused_tls_upgrade_keeps_the_interpreter_tcp_handle() {
        let _net_guard = lock_net_test_registry_shared();
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind loopback");
        let _client = TcpStream::connect(listener.local_addr().expect("local addr")).expect("connect");
        let (accepted, _) = listener.accept().expect("accept");
        let id = allocate_socket(SocketHandle::TcpStream(accepted));
        let unknown_server = rt_tls_server_upgrade_tcp_interp(&[Value::Int(-1), Value::Int(id)]);
        assert!(matches!(unknown_server, Ok(Value::Int(-1))));
        assert!(release_socket(id), "a refused upgrade must leave the plaintext handle open");
        let unknown_stream = rt_tls_server_upgrade_tcp_interp(&[Value::Int(-1), Value::Int(-1)]);
        assert!(matches!(unknown_stream, Ok(Value::Int(-1))));
    }

    #[test]
    fn tcp_read_failure_is_nil_not_empty_bytes() {
        let result = rt_io_tcp_read_interp(&[Value::Int(-1), Value::Int(16)])
            .expect("invalid descriptor is a provider result, not a bridge error");
        assert!(matches!(result, Value::Nil));
    }

    #[test]
    fn tcp_socket_family_rejects_unknown_or_non_scalar_values() {
        assert!(matches!(
            rt_io_tcp_socket_create_interp(&[Value::Int(4)]),
            Ok(Value::Int(-1))
        ));
        assert!(rt_io_tcp_socket_create_interp(&[Value::Bool(false)]).is_err());
    }

    #[test]
    fn tcp_timeout_rejects_non_scalar_bridge_values() {
        let args = [Value::Int(-1), Value::text("not milliseconds")];
        assert!(rt_io_tcp_set_read_timeout_interp(&args).is_err());
        assert!(rt_io_tcp_set_write_timeout_interp(&args).is_err());
    }

    #[test]
    fn tcp_connect_timeout_rejects_invalid_budget_before_connecting() {
        let address = Value::text("127.0.0.1:1");
        assert!(rt_io_tcp_connect_timeout_interp(&[address.clone(), Value::text("bad")]).is_err());
        assert!(matches!(
            rt_io_tcp_connect_timeout_interp(&[address, Value::Int(0)]),
            Ok(Value::Int(-1))
        ));
    }

    #[test]
    fn tcp_accept_timeout_rejects_invalid_budget_before_polling() {
        assert!(rt_io_tcp_accept_timeout_interp(&[Value::Int(-1), Value::text("bad"),]).is_err());
        assert!(matches!(
            rt_io_tcp_accept_timeout_interp(&[Value::Int(-1), Value::Int(0)]),
            Ok(Value::Int(-1))
        ));
    }

    #[test]
    fn invalid_udp_close_is_false() {
        assert!(matches!(
            rt_io_udp_close_interp(&[Value::Int(-1)]),
            Ok(Value::Bool(false))
        ));
    }

    #[test]
    fn invalid_udp_bind_is_bridge_error() {
        assert!(rt_io_udp_bind_interp(&[Value::Nil]).is_err());
    }

    #[test]
    fn udp_boolean_options_reject_non_boolean_bridge_values() {
        assert!(rt_io_udp_set_broadcast_interp(&[Value::Int(-1), Value::Int(1)]).is_err());
        assert!(rt_io_udp_set_nonblocking_interp(&[Value::Int(-1), Value::Int(1)]).is_err());
    }

    #[test]
    fn udp_timeout_rejects_non_scalar_bridge_values() {
        assert!(rt_io_udp_set_read_timeout_interp(&[Value::Int(-1), Value::text("not milliseconds"),]).is_err());
    }

    #[test]
    fn invalid_udp_option_handles_fail_closed() {
        assert!(matches!(
            rt_io_udp_connect_interp(&[Value::Int(-1), Value::text("127.0.0.1:1")]),
            Ok(Value::Bool(false))
        ));
        assert!(matches!(
            rt_io_udp_set_broadcast_interp(&[Value::Int(-1), Value::Bool(true)]),
            Ok(Value::Bool(false))
        ));
        assert!(matches!(
            rt_io_udp_set_read_timeout_interp(&[Value::Int(-1), Value::Int(-1)]),
            Ok(Value::Bool(false))
        ));
        assert!(matches!(
            rt_io_udp_set_nonblocking_interp(&[Value::Int(-1), Value::Bool(true)]),
            Ok(Value::Bool(false))
        ));
    }

    #[test]
    fn udp_receive_bounds_fail_as_nil_and_types_are_bridge_errors() {
        assert!(matches!(
            rt_io_udp_recv_interp(&[Value::Int(-1), Value::Int(-1)]),
            Ok(Value::Nil)
        ));
        assert!(matches!(
            rt_io_udp_recv_from_interp(&[Value::Int(-1), Value::Int(65_536)]),
            Ok(Value::Nil)
        ));
        assert!(rt_io_udp_recv_interp(&[Value::Int(-1), Value::text("bad")]).is_err());
    }

    #[test]
    fn invalid_udp_data_handles_do_not_fabricate_empty_success() {
        assert!(matches!(
            rt_io_udp_recv_interp(&[Value::Int(-1), Value::Int(1)]),
            Ok(Value::Nil)
        ));
        assert!(matches!(
            rt_io_udp_recv_from_interp(&[Value::Int(-1), Value::Int(1)]),
            Ok(Value::Nil)
        ));
        assert!(matches!(
            rt_io_udp_send_interp(&[Value::Int(-1), Value::array(Vec::new())]),
            Ok(Value::Int(-1))
        ));
        assert!(matches!(rt_io_udp_local_addr_interp(&[Value::Int(-1)]), Ok(Value::Nil)));
    }
}
