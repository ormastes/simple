//! Networking SFFI functions for TCP, UDP, and HTTP.
//!
//! This module provides the native implementations for the Simple language's
//! networking APIs. Sockets are managed via numeric handles stored in a
//! global registry.

use crate::value::collections::runtime_byte_array_to_vec;
use lazy_static::lazy_static;
use socket2::{Domain, Protocol, Socket, Type};
use std::collections::HashMap;
use std::io::{Read, Write};
use std::net::{Ipv4Addr, Ipv6Addr, SocketAddr, TcpListener, TcpStream, ToSocketAddrs, UdpSocket};
#[cfg(unix)]
use std::os::unix::io::AsRawFd;
#[cfg(unix)]
use std::os::unix::net::{UnixListener, UnixStream};
use std::sync::atomic::{AtomicI64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;

const NET_DNS_LOOKUP_TIMEOUT: Duration = Duration::from_secs(5);
const NET_DNS_MAX_IN_FLIGHT: usize = 8;
static NET_DNS_IN_FLIGHT: AtomicUsize = AtomicUsize::new(0);

fn run_bounded_net_lookup<F>(timeout: Duration, lookup: F) -> std::io::Result<Vec<SocketAddr>>
where
    F: FnOnce() -> std::io::Result<Vec<SocketAddr>> + Send + 'static,
{
    if timeout.is_zero() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::TimedOut,
            "DNS lookup deadline exceeded",
        ));
    }
    if NET_DNS_IN_FLIGHT.fetch_add(1, Ordering::AcqRel) >= NET_DNS_MAX_IN_FLIGHT {
        NET_DNS_IN_FLIGHT.fetch_sub(1, Ordering::AcqRel);
        return Err(std::io::Error::new(
            std::io::ErrorKind::WouldBlock,
            "too many DNS lookups in flight",
        ));
    }

    let (sender, receiver) = std::sync::mpsc::sync_channel(1);
    let spawned = std::thread::Builder::new()
        .name("simple-dns".to_owned())
        .spawn(move || {
            let result = lookup();
            NET_DNS_IN_FLIGHT.fetch_sub(1, Ordering::AcqRel);
            let _ = sender.send(result);
        });
    if let Err(error) = spawned {
        NET_DNS_IN_FLIGHT.fetch_sub(1, Ordering::AcqRel);
        return Err(error);
    }

    receiver.recv_timeout(timeout).map_err(|error| match error {
        std::sync::mpsc::RecvTimeoutError::Timeout => {
            std::io::Error::new(std::io::ErrorKind::TimedOut, "DNS lookup deadline exceeded")
        }
        std::sync::mpsc::RecvTimeoutError::Disconnected => {
            std::io::Error::new(std::io::ErrorKind::Other, "DNS lookup worker disconnected")
        }
    })?
}

fn resolve_socket_addrs_with_timeout(address: String, timeout: Duration) -> std::io::Result<Vec<SocketAddr>> {
    run_bounded_net_lookup(timeout, move || address.to_socket_addrs().map(|iter| iter.collect()))
}

// ============================================================================
// Error codes
// ============================================================================

/// Error codes returned by networking functions
#[repr(i64)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NetError {
    Success = 0,
    /// Address already in use
    AddrInUse = 1,
    /// Address not available
    AddrNotAvailable = 2,
    /// Connection refused
    ConnectionRefused = 3,
    /// Connection reset
    ConnectionReset = 4,
    /// Connection aborted
    ConnectionAborted = 5,
    /// Network unreachable
    NetworkUnreachable = 6,
    /// Host unreachable
    HostUnreachable = 7,
    /// Operation timed out
    TimedOut = 8,
    /// Operation would block
    WouldBlock = 9,
    /// Permission denied
    PermissionDenied = 10,
    /// Invalid input/argument
    InvalidInput = 11,
    /// Not connected
    NotConnected = 12,
    /// Already connected
    AlreadyConnected = 13,
    /// Broken pipe
    BrokenPipe = 14,
    /// Unexpected EOF
    UnexpectedEof = 15,
    /// Invalid handle
    InvalidHandle = 100,
    /// Invalid address format
    InvalidAddress = 101,
    /// HTTP error
    HttpError = 200,
    /// HTTP invalid URL
    HttpInvalidUrl = 201,
    /// HTTP too many redirects
    HttpTooManyRedirects = 202,
    /// HTTP invalid response
    HttpInvalidResponse = 203,
    /// TLS/SSL error
    TlsError = 204,
    /// Unknown error
    Unknown = 255,
}

impl From<std::io::Error> for NetError {
    fn from(err: std::io::Error) -> Self {
        use std::io::ErrorKind;
        match err.kind() {
            ErrorKind::AddrInUse => NetError::AddrInUse,
            ErrorKind::AddrNotAvailable => NetError::AddrNotAvailable,
            ErrorKind::ConnectionRefused => NetError::ConnectionRefused,
            ErrorKind::ConnectionReset => NetError::ConnectionReset,
            ErrorKind::ConnectionAborted => NetError::ConnectionAborted,
            ErrorKind::NetworkUnreachable => NetError::NetworkUnreachable,
            ErrorKind::HostUnreachable => NetError::HostUnreachable,
            ErrorKind::TimedOut => NetError::TimedOut,
            ErrorKind::WouldBlock => NetError::WouldBlock,
            ErrorKind::PermissionDenied => NetError::PermissionDenied,
            ErrorKind::InvalidInput => NetError::InvalidInput,
            ErrorKind::NotConnected => NetError::NotConnected,
            ErrorKind::AlreadyExists => NetError::AlreadyConnected,
            ErrorKind::BrokenPipe => NetError::BrokenPipe,
            ErrorKind::UnexpectedEof => NetError::UnexpectedEof,
            _ => NetError::Unknown,
        }
    }
}

// ============================================================================
// Socket handle registry
// ============================================================================

/// Type of socket stored in the registry.
///
/// Connected/listening sockets are shared `Arc`s: an operation clones the
/// `Arc` under `SOCKET_REGISTRY`, drops the lock, and only then does I/O.
/// The registry lock is therefore never held across a blocking syscall
/// (`accept`, `read`, `peek`, `recv`, `send`, ...), so a thread blocked on
/// one socket cannot stall any other socket operation. `Read`/`Write` are
/// implemented for `&TcpStream`, so no per-socket lock is needed; concurrent
/// I/O on one handle has plain fd semantics, as in the core-C runtime.
/// The pre-listen `TcpSocket` stays owned: `listen` consumes it, and its
/// operations (bind, setsockopt) do not block.
enum SocketEntry {
    TcpSocket(Socket),
    TcpListener(Arc<TcpListener>),
    TcpStream(Arc<TcpStream>),
    UdpSocket(Arc<UdpSocket>),
}

lazy_static! {
    /// Global socket registry mapping handles to socket objects.
    /// Lookup/insert/remove only — never held across socket I/O (see `SocketEntry`).
    static ref SOCKET_REGISTRY: Mutex<HashMap<i64, SocketEntry>> = Mutex::new(HashMap::new());
    /// Counter for generating unique handles
    static ref NEXT_HANDLE: AtomicI64 = AtomicI64::new(1);
    static ref EVENT_LOOP_REGISTRY: Mutex<HashMap<i64, Vec<EventLoopEntry>>> = Mutex::new(HashMap::new());
}

/// A handle registered with an event loop. `interest`: 0=Read, 1=Write, 2=ReadWrite
#[derive(Clone, Copy)]
struct EventLoopEntry {
    handle: i64,
    interest: i64,
    token: i64,
}

thread_local! {
    /// (handle, ready, token) per event of this thread's last rt_event_loop_poll;
    /// ready has the values of `interest`. Per thread, as in the core-C runtime:
    /// every worker polls its own loop and reads its own events back.
    static EVENT_LOOP_POLL_RESULTS: std::cell::RefCell<Vec<(i64, i64, i64)>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// Allocate a new handle for a socket
fn alloc_handle() -> i64 {
    NEXT_HANDLE.fetch_add(1, Ordering::SeqCst)
}

/// Register a TCP listener and return its handle
fn register_tcp_listener(listener: TcpListener) -> i64 {
    let handle = alloc_handle();
    SOCKET_REGISTRY
        .lock()
        .unwrap()
        .insert(handle, SocketEntry::TcpListener(Arc::new(listener)));
    handle
}

/// Register a TCP stream and return its handle
fn register_tcp_stream(stream: TcpStream) -> i64 {
    let handle = alloc_handle();
    SOCKET_REGISTRY
        .lock()
        .unwrap()
        .insert(handle, SocketEntry::TcpStream(Arc::new(stream)));
    handle
}

/// Register a UDP socket and return its handle
fn register_udp_socket(socket: UdpSocket) -> i64 {
    let handle = alloc_handle();
    SOCKET_REGISTRY
        .lock()
        .unwrap()
        .insert(handle, SocketEntry::UdpSocket(Arc::new(socket)));
    handle
}

/// Remove a socket from the registry
fn unregister_socket(handle: i64) -> Option<SocketEntry> {
    SOCKET_REGISTRY.lock().unwrap().remove(&handle)
}

/// Clone the shared socket of `handle` out of the registry. The registry lock
/// is released before this returns, so the caller may block on the socket.
macro_rules! socket_arc {
    ($handle:expr, $variant:ident) => {{
        // Named guard, dropped explicitly: a guard temporary in a block's tail
        // expression would live on through the caller's whole statement
        // (e.g. a `match socket_arc!(..) { .. }` body doing the I/O).
        let registry = SOCKET_REGISTRY.lock().unwrap();
        let found: Option<Arc<_>> = match registry.get(&$handle) {
            Some(SocketEntry::$variant(s)) => Some(Arc::clone(s)),
            _ => None,
        };
        drop(registry);
        found
    }};
}

// ============================================================================
// Address parsing utilities
// ============================================================================

/// Parse a socket address from raw pointer and length
/// Format: "ip:port" or "[ipv6]:port"
unsafe fn parse_socket_addr(addr_ptr: i64, addr_len: i64) -> Result<SocketAddr, NetError> {
    if addr_ptr == 0 || addr_len <= 0 {
        return Err(NetError::InvalidAddress);
    }
    let slice = std::slice::from_raw_parts(addr_ptr as *const u8, addr_len as usize);
    let addr_str = std::str::from_utf8(slice).map_err(|_| NetError::InvalidAddress)?;
    addr_str.parse().map_err(|_| NetError::InvalidAddress)
}

/// Allocate and return a string representation of a socket address
/// Returns a pointer to the string (caller must free via `rt_net_free_addr_string`)
fn addr_to_string_ptr(addr: &SocketAddr) -> i64 {
    let s = addr.to_string();
    let boxed = s.into_boxed_str();
    Box::into_raw(boxed) as *const str as *const u8 as i64
}

/// Free a string previously allocated by `addr_to_string_ptr`.
///
/// # Safety
/// `ptr` must be a value returned by a network function that allocates address strings,
/// and `len` must be the length of that string.
#[no_mangle]
pub extern "C" fn rt_net_free_addr_string(ptr: i64, len: i64) {
    if ptr == 0 || len <= 0 {
        return;
    }
    unsafe {
        let slice_ptr = std::ptr::slice_from_raw_parts_mut(ptr as *mut u8, len as usize);
        let _ = Box::from_raw(slice_ptr as *mut str);
    }
}

// ============================================================================
// Helper macros for reducing SFFI boilerplate
// ============================================================================

/// Run `$body` with `$socket: &T` for the socket of `handle`, or return
/// `$error_ret(InvalidHandle)`. The registry lock is NOT held while `$body`
/// or `$error_ret` runs (see `socket_arc!`), so `$body` may block.
/// Usage: with_socket!(handle, UdpSocket, error_fn, socket => { use socket here })
macro_rules! with_socket {
    ($handle:expr, $variant:ident, $error_ret:expr, $socket:ident => $body:expr) => {{
        let shared = match socket_arc!($handle, $variant) {
            Some(s) => s,
            None => return $error_ret(NetError::InvalidHandle),
        };
        let $socket = &*shared;
        $body
    }};
}

/// Like `with_socket!`, but binds `$socket` as a `mut` `&T` so `Read`/`Write`
/// (implemented for `&TcpStream`) can be called on it.
/// Usage: with_socket_mut!(handle, TcpStream, error_fn, socket => { use socket here })
macro_rules! with_socket_mut {
    ($handle:expr, $variant:ident, $error_ret:expr, $socket:ident => $body:expr) => {{
        let shared = match socket_arc!($handle, $variant) {
            Some(s) => s,
            None => return $error_ret(NetError::InvalidHandle),
        };
        let mut $socket = &*shared;
        $body
    }};
}

/// Macro to validate buffer pointer and length
/// Returns early with InvalidInput error if validation fails
macro_rules! validate_buffer {
    ($buf_ptr:expr, $buf_len:expr, $error_ret:expr) => {
        if $buf_ptr == 0 || $buf_len <= 0 {
            return $error_ret(NetError::InvalidInput);
        }
    };
}

/// Macro to parse socket address from SFFI parameters
/// Returns early with error if parsing fails
macro_rules! parse_addr {
    ($addr_ptr:expr, $addr_len:expr, $error_ret:expr) => {{
        match parse_socket_addr($addr_ptr, $addr_len) {
            Ok(a) => a,
            Err(e) => return $error_ret(e),
        }
    }};
}

/// Convert error code to i64
#[inline]
fn err_to_i64(e: NetError) -> i64 {
    e as i64
}

/// Convert error code to (0, error_code) tuple
#[inline]
fn err_to_tuple2(e: NetError) -> (i64, i64) {
    (0, e as i64)
}

/// Convert error code to (0, 0, error_code) tuple
#[inline]
fn err_to_tuple3(e: NetError) -> (i64, i64, i64) {
    (0, 0, e as i64)
}

/// Helper trait for sockets that support timeout configuration
trait TimeoutSocket {
    fn set_read_timeout(&self, timeout: Option<Duration>) -> std::io::Result<()>;
    fn set_write_timeout(&self, timeout: Option<Duration>) -> std::io::Result<()>;
}

impl TimeoutSocket for UdpSocket {
    fn set_read_timeout(&self, timeout: Option<Duration>) -> std::io::Result<()> {
        UdpSocket::set_read_timeout(self, timeout)
    }
    fn set_write_timeout(&self, timeout: Option<Duration>) -> std::io::Result<()> {
        UdpSocket::set_write_timeout(self, timeout)
    }
}

impl TimeoutSocket for TcpStream {
    fn set_read_timeout(&self, timeout: Option<Duration>) -> std::io::Result<()> {
        TcpStream::set_read_timeout(self, timeout)
    }
    fn set_write_timeout(&self, timeout: Option<Duration>) -> std::io::Result<()> {
        TcpStream::set_write_timeout(self, timeout)
    }
}

/// Unified close function for all socket types.
///
/// Removing the entry drops the registry's `Arc`. If another thread is still
/// inside an operation on this socket (it holds a clone, possibly blocked in
/// `read`/`accept`/`recv`), the fd stays open until that clone drops, so it is
/// never freed or reused under the reader; `shutdown` first wakes such a
/// blocked call. After removal no new clone can be taken, so the strong count
/// can only fall and the check below cannot miss a late arrival.
fn close_socket(handle: i64) -> i64 {
    let shutdown_if_shared = |sock: socket2::SockRef<'_>, shared: bool| {
        if shared {
            let _ = sock.shutdown(std::net::Shutdown::Both);
        }
    };
    match unregister_socket(handle) {
        Some(SocketEntry::TcpStream(s)) => shutdown_if_shared((&*s).into(), Arc::strong_count(&s) > 1),
        Some(SocketEntry::TcpListener(s)) => shutdown_if_shared((&*s).into(), Arc::strong_count(&s) > 1),
        Some(SocketEntry::UdpSocket(s)) => shutdown_if_shared((&*s).into(), Arc::strong_count(&s) > 1),
        Some(SocketEntry::TcpSocket(_)) => {}
        None => return NetError::InvalidHandle as i64,
    }
    NetError::Success as i64
}

/// Macro to create timeout setter functions (read/write)
/// Usage: impl_timeout_setters!(native_tcp_set_read_timeout, TcpStream, read)
macro_rules! impl_timeout_setter {
    ($fn_name:ident, $socket_type:ident, $timeout_method:ident) => {
        #[no_mangle]
        pub extern "C" fn $fn_name(handle: i64, timeout_ns: i64) -> i64 {
            with_socket!(handle, $socket_type, err_to_i64, socket => {
                let timeout = if timeout_ns > 0 {
                    Some(Duration::from_nanos(timeout_ns as u64))
                } else {
                    None
                };

                match socket.$timeout_method(timeout) {
                    Ok(_) => NetError::Success as i64,
                    Err(e) => NetError::from(e) as i64,
                }
            })
        }
    };
}

// ============================================================================
// TCP SFFI functions (extracted to net_tcp.rs)
// ============================================================================
include!("net_tcp.rs");

// ============================================================================
// TLS transport SFFI shims (extracted to net_tls.rs)
// ============================================================================
#[cfg(feature = "runtime-tls")]
include!("net_tls.rs");

// Runtime-owned browser HTTP worker jobs.
include!("net_http_job.rs");

// ============================================================================
// UDP SFFI functions (extracted to net_udp.rs)
// ============================================================================
include!("net_udp.rs");

// ============================================================================
// HTTP SFFI functions (extracted to net_http.rs)
// ============================================================================
#[cfg(feature = "runtime-http")]
include!("net_http.rs");
#[cfg(not(feature = "runtime-http"))]
include!("net_http_stub.rs");

// ============================================================================
// Unix-domain socket SFFI functions (extracted to net_uds.rs)
// Added 2026-04-26 for jj-wrapper-daemon (D-4 / SJ-UDS-001)
// ============================================================================
#[cfg(unix)]
include!("net_uds.rs");

#[cfg(windows)]
mod net_uds_windows {
    const NEG_ENOSYS: i64 = -38;
    const NEG_EINVAL: i64 = -22;

    #[no_mangle]
    pub unsafe extern "C" fn rt_unix_socket_listen(_path_ptr: i64, _path_len: i64, _backlog: i32) -> i64 {
        NEG_ENOSYS
    }

    #[no_mangle]
    pub extern "C" fn rt_unix_socket_accept(_fd: i64) -> i64 {
        NEG_ENOSYS
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_unix_socket_send(_fd: i64, data_ptr: i64, data_len: i64) -> i64 {
        if data_ptr == 0 || data_len < 0 {
            return NEG_EINVAL;
        }
        NEG_ENOSYS
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_unix_socket_recv(_fd: i64, _max_len: i64, out_len: *mut i64) -> i64 {
        if !out_len.is_null() {
            *out_len = NEG_ENOSYS;
        }
        0
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_unix_socket_free_buf(_ptr: i64, _len: i64) {}

    #[no_mangle]
    pub extern "C" fn rt_unix_socket_close(_fd: i64) -> i32 {
        NEG_ENOSYS as i32
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_unix_socket_connect(_path_ptr: i64, _path_len: i64) -> i64 {
        NEG_ENOSYS
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_unix_socket_connect_timeout(
        _path_ptr: i64, _path_len: i64, _timeout_ms: i64,
    ) -> i64 {
        NEG_ENOSYS
    }
}

/// Register a pre-bind TCP socket and return its handle
fn register_tcp_socket(socket: Socket) -> i64 {
    let handle = alloc_handle();
    SOCKET_REGISTRY
        .lock()
        .unwrap()
        .insert(handle, SocketEntry::TcpSocket(socket));
    handle
}

#[no_mangle]
pub extern "C" fn rt_event_loop_create() -> i64 {
    let handle = alloc_handle();
    EVENT_LOOP_REGISTRY.lock().unwrap().insert(handle, Vec::new());
    handle
}

#[no_mangle]
pub extern "C" fn rt_event_loop_register(loop_fd: i64, fd: i64, interest: i64, token: i64, _edge: bool) -> bool {
    // Refused as the kernel refuses a closed descriptor in the core-C runtime.
    if !SOCKET_REGISTRY.lock().unwrap().contains_key(&fd) {
        return false;
    }
    let mut registry = EVENT_LOOP_REGISTRY.lock().unwrap();
    let Some(entries) = registry.get_mut(&loop_fd) else {
        return false;
    };
    let entry = EventLoopEntry {
        handle: fd,
        interest,
        token,
    };
    if let Some(existing) = entries.iter_mut().find(|existing| existing.handle == fd) {
        *existing = entry;
    } else {
        entries.push(entry);
    }
    true
}

#[no_mangle]
pub extern "C" fn rt_event_loop_deregister(loop_fd: i64, fd: i64) -> bool {
    let mut registry = EVENT_LOOP_REGISTRY.lock().unwrap();
    let Some(entries) = registry.get_mut(&loop_fd) else {
        return false;
    };
    entries.retain(|entry| entry.handle != fd);
    true
}

/// `poll` of the operating system. `FAILED`: an error, a hangup or a bad socket.
#[cfg(unix)]
mod event_loop_sys {
    pub use libc::{pollfd as PollFd, POLLIN as READ, POLLOUT as WRITE};
    pub use std::os::unix::io::AsRawFd as AsRaw;

    pub const FAILED: i16 = libc::POLLERR | libc::POLLHUP | libc::POLLNVAL;

    pub fn raw(socket: &impl AsRaw) -> libc::c_int {
        socket.as_raw_fd()
    }

    pub fn wait(poll_fds: &mut [PollFd], timeout_ms: i32) -> i32 {
        unsafe { libc::poll(poll_fds.as_mut_ptr(), poll_fds.len() as libc::nfds_t, timeout_ms) }
    }
}

#[cfg(windows)]
mod event_loop_sys {
    pub use std::os::windows::io::AsRawSocket as AsRaw;
    use std::os::windows::io::RawSocket;

    /// WSAPOLLFD
    #[repr(C)]
    pub struct PollFd {
        pub fd: RawSocket,
        pub events: i16,
        pub revents: i16,
    }

    pub const READ: i16 = 0x0100; // POLLRDNORM
    pub const WRITE: i16 = 0x0010; // POLLWRNORM
    pub const FAILED: i16 = 0x0001 | 0x0002 | 0x0004; // POLLERR, POLLHUP, POLLNVAL

    #[link(name = "ws2_32")]
    extern "system" {
        fn WSAPoll(poll_fds: *mut PollFd, count: u32, timeout_ms: i32) -> i32;
    }

    pub fn raw(socket: &impl AsRaw) -> RawSocket {
        socket.as_raw_socket()
    }

    pub fn wait(poll_fds: &mut [PollFd], timeout_ms: i32) -> i32 {
        if poll_fds.is_empty() {
            // WSAPoll refuses an empty array. Without a limit, return now and
            // then: another thread may have registered a handle.
            let pause_ms = if timeout_ms < 0 { 100 } else { timeout_ms as u64 };
            std::thread::sleep(std::time::Duration::from_millis(pause_ms));
            return 0;
        }
        unsafe { WSAPoll(poll_fds.as_mut_ptr(), poll_fds.len() as u32, timeout_ms) }
    }
}

/// What an event is reported as: 0=Read, 1=Write, 2=ReadWrite. A failure is
/// ready for whatever the handle waits for, so that its owner tries and learns
/// of it; WSAPoll does not set `READ` or `WRITE` with it.
#[cfg(any(unix, windows))]
fn event_loop_ready(interest: i64, revents: i16) -> i64 {
    use event_loop_sys::{FAILED, READ, WRITE};
    let failed = revents & FAILED != 0;
    let readable = revents & READ != 0 || (failed && interest != 1);
    let writable = revents & WRITE != 0 || (failed && matches!(interest, 1 | 2));
    match (readable, writable) {
        (true, true) => 2,
        (false, true) => 1,
        _ => 0,
    }
}

/// Waits up to `timeout_ms` (-1: no limit) for a registered handle, also when
/// none is registered, and returns the number of events. A handle closed since
/// its registration leaves the loop.
#[no_mangle]
pub extern "C" fn rt_event_loop_poll(loop_fd: i64, max_events: i64, timeout_ms: i64) -> i64 {
    EVENT_LOOP_POLL_RESULTS.with(|results| results.borrow_mut().clear());

    #[cfg(any(unix, windows))]
    {
        use event_loop_sys::{raw, wait, PollFd, READ, WRITE};

        if max_events <= 0 {
            return 0;
        }

        // `poll` needs a plain array of pollfd: the entries go beside it.
        let (polled, mut poll_fds): (Vec<EventLoopEntry>, Vec<PollFd>) = {
            let mut loops = EVENT_LOOP_REGISTRY.lock().unwrap();
            let Some(entries) = loops.get_mut(&loop_fd) else {
                return 0;
            };
            let sockets = SOCKET_REGISTRY.lock().unwrap();
            entries.retain(|entry| sockets.contains_key(&entry.handle));
            entries
                .iter()
                .copied()
                .filter_map(|entry| {
                    let fd = match sockets.get(&entry.handle)? {
                        SocketEntry::TcpSocket(socket) => raw(socket),
                        SocketEntry::TcpListener(listener) => raw(listener.as_ref()),
                        SocketEntry::TcpStream(stream) => raw(stream.as_ref()),
                        SocketEntry::UdpSocket(socket) => raw(socket.as_ref()),
                    };
                    let events = match entry.interest {
                        1 => WRITE,
                        2 => READ | WRITE,
                        _ => READ,
                    };
                    Some((entry, PollFd { fd, events, revents: 0 }))
                })
                .unzip()
        };
        let timeout = timeout_ms.clamp(-1, i32::MAX as i64) as i32;
        let rc = wait(&mut poll_fds, timeout);
        if rc <= 0 {
            return 0;
        }

        let limit = max_events.min(256) as usize;
        let events: Vec<(i64, i64, i64)> = polled
            .iter()
            .zip(&poll_fds)
            .filter(|(_, poll_fd)| poll_fd.revents != 0)
            .take(limit)
            .map(|(entry, poll_fd)| {
                (entry.handle, event_loop_ready(entry.interest, poll_fd.revents), entry.token)
            })
            .collect();
        if (rc as usize) > limit {
            // The next poll begins behind the last event given, as epoll does:
            // otherwise the handles at the end would never have their turn.
            let last = events[limit - 1].0;
            if let Some(entries) = EVENT_LOOP_REGISTRY.lock().unwrap().get_mut(&loop_fd) {
                if let Some(at) = entries.iter().position(|entry| entry.handle == last) {
                    entries.rotate_left(at + 1);
                }
            }
        }
        let count = events.len() as i64;
        EVENT_LOOP_POLL_RESULTS.with(|results| *results.borrow_mut() = events);
        count
    }

    #[cfg(not(any(unix, windows)))]
    {
        let _ = loop_fd;
        let _ = max_events;
        let _ = timeout_ms;
        0
    }
}

/// Event `index` of this thread's last poll: (handle, ready, token), or -1s.
fn event_loop_poll_result(index: i64) -> (i64, i64, i64) {
    usize::try_from(index)
        .ok()
        .and_then(|index| EVENT_LOOP_POLL_RESULTS.with(|results| results.borrow().get(index).copied()))
        .unwrap_or((-1, -1, -1))
}

#[no_mangle]
pub extern "C" fn rt_event_loop_poll_get_fd(index: i64) -> i64 {
    event_loop_poll_result(index).0
}

#[no_mangle]
pub extern "C" fn rt_event_loop_poll_get_ready(index: i64) -> i64 {
    event_loop_poll_result(index).1
}

#[no_mangle]
pub extern "C" fn rt_event_loop_poll_get_token(index: i64) -> i64 {
    event_loop_poll_result(index).2
}

#[no_mangle]
pub extern "C" fn rt_event_loop_close(loop_fd: i64) -> bool {
    EVENT_LOOP_REGISTRY.lock().unwrap().remove(&loop_fd).is_some()
}

// ============================================================================
// Registry Cleanup (for test isolation)
// ============================================================================

/// Clear all socket handles (for test cleanup)
/// Note: This closes all open sockets
pub fn clear_socket_registry() {
    SOCKET_REGISTRY.lock().unwrap().clear();
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::value::collections::{rt_string_data, rt_string_len};

    #[test]
    fn bounded_dns_lookup_returns_at_its_deadline() {
        let result = run_bounded_net_lookup(Duration::from_millis(1), || {
            std::thread::sleep(Duration::from_millis(20));
            Ok(Vec::new())
        });
        assert_eq!(result.unwrap_err().kind(), std::io::ErrorKind::TimedOut);
    }

    #[test]
    fn browser_http_job_reads_one_raw_response() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let server = std::thread::spawn(move || {
            let (mut stream, _) = listener.accept().unwrap();
            let mut request = [0u8; 256];
            let _ = stream.read(&mut request).unwrap();
            stream
                .write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok")
                .unwrap();
        });
        let job = BrowserHttpJob {
            canceled: std::sync::atomic::AtomicBool::new(false),
            socket: std::sync::Mutex::new(None),
            outcome: std::sync::Mutex::new(None),
        };

        let response = browser_http_perform(
            "http",
            "127.0.0.1",
            addr.port() as i64,
            b"GET / HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n",
            1000,
            &job,
            BROWSER_HTTP_RAW_LIMIT,
            false,
        )
        .unwrap();

        assert!(response.ends_with(b"\r\n\r\nok"));
        server.join().unwrap();
    }

    unsafe fn runtime_string(value: crate::value::RuntimeValue) -> String {
        assert!(!value.is_nil());
        let len = rt_string_len(value);
        let ptr = rt_string_data(value);
        let slice = std::slice::from_raw_parts(ptr, len as usize);
        String::from_utf8_lossy(slice).to_string()
    }

    #[test]
    fn test_socket_registry_basic() {
        // Create a UDP socket to test registry
        let socket = UdpSocket::bind("127.0.0.1:0").unwrap();
        let handle = register_udp_socket(socket);
        assert!(handle > 0);

        // Verify it's in the registry
        {
            let registry = SOCKET_REGISTRY.lock().unwrap();
            assert!(registry.contains_key(&handle));
        }

        // Remove it
        let removed = unregister_socket(handle);
        assert!(removed.is_some());

        // Verify it's gone
        {
            let registry = SOCKET_REGISTRY.lock().unwrap();
            assert!(!registry.contains_key(&handle));
        }
    }

    #[test]
    fn test_error_conversion() {
        use std::io::{Error, ErrorKind};

        assert_eq!(NetError::from(Error::from(ErrorKind::AddrInUse)), NetError::AddrInUse);
        assert_eq!(
            NetError::from(Error::from(ErrorKind::ConnectionRefused)),
            NetError::ConnectionRefused
        );
        assert_eq!(NetError::from(Error::from(ErrorKind::TimedOut)), NetError::TimedOut);
    }

    #[test]
    fn test_parse_socket_addr_ipv4() {
        let addr_str = "127.0.0.1:8080";
        unsafe {
            let result = parse_socket_addr(addr_str.as_ptr() as i64, addr_str.len() as i64);
            assert!(result.is_ok());
            let addr = result.unwrap();
            assert_eq!(addr.port(), 8080);
        }
    }

    #[test]
    fn test_parse_socket_addr_ipv6() {
        let addr_str = "[::1]:9000";
        unsafe {
            let result = parse_socket_addr(addr_str.as_ptr() as i64, addr_str.len() as i64);
            assert!(result.is_ok());
            let addr = result.unwrap();
            assert_eq!(addr.port(), 9000);
        }
    }

    #[test]
    fn test_tcp_bind_and_close() {
        let addr = "127.0.0.1:0";
        unsafe {
            let (handle, err) = native_tcp_bind(addr.as_ptr() as i64, addr.len() as i64);
            assert_eq!(err, NetError::Success as i64);
            assert!(handle > 0);

            let close_err = native_tcp_close(handle);
            assert_eq!(close_err, NetError::Success as i64);
        }
    }

    #[test]
    fn test_tcp_read_line_consumes_only_through_newline() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let client = std::thread::spawn(move || {
            let mut stream = TcpStream::connect(addr).unwrap();
            stream.write_all(b"GET / HTTP/1.1\r\nHost: example\r\n\r\n").unwrap();
        });

        let (stream, _) = listener.accept().unwrap();
        let handle = register_tcp_stream(stream);

        unsafe {
            assert_eq!(runtime_string(rt_io_tcp_read_line(handle)), "GET / HTTP/1.1\r\n");
            assert_eq!(runtime_string(rt_io_tcp_read_line(handle)), "Host: example\r\n");
        }

        assert_eq!(native_tcp_close(handle), NetError::Success as i64);
        client.join().unwrap();
    }

    #[cfg(feature = "runtime-tls")]
    #[test]
    // REQ-WEB-BROWSER-011, REQ-WEB-BROWSER-017
    fn test_tls_client_socket_has_bounded_io_deadlines() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let acceptor = std::thread::spawn(move || listener.accept().unwrap());

        // `connect_tls_client_socket` gained an explicit `connect_timeout`
        // parameter; this loopback connect is instant, so the same bounded
        // budget the assertions below check against is the right argument.
        let stream = connect_tls_client_socket(&addr.to_string(), TLS_CLIENT_IO_TIMEOUT).unwrap();
        let read_timeout = stream.read_timeout().unwrap().unwrap();
        let write_timeout = stream.write_timeout().unwrap().unwrap();
        assert!(read_timeout > Duration::ZERO);
        assert!(read_timeout <= TLS_CLIENT_IO_TIMEOUT);
        assert!(write_timeout > Duration::ZERO);
        assert!(write_timeout <= TLS_CLIENT_IO_TIMEOUT);

        drop(stream);
        let _ = acceptor.join().unwrap();
    }

    #[test]
    fn test_tcp_drain_line_consumes_without_allocating_text() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let client = std::thread::spawn(move || {
            let mut stream = TcpStream::connect(addr).unwrap();
            stream.write_all(b"GET / HTTP/1.1\r\nHost: example\r\n\r\n").unwrap();
        });

        let (stream, _) = listener.accept().unwrap();
        let handle = register_tcp_stream(stream);

        assert_eq!(rt_io_tcp_drain_line(handle), 16);
        unsafe {
            assert_eq!(runtime_string(rt_io_tcp_read_line(handle)), "Host: example\r\n");
        }

        assert_eq!(native_tcp_close(handle), NetError::Success as i64);
        client.join().unwrap();
    }

    #[test]
    fn test_udp_bind_and_close() {
        let addr = "127.0.0.1:0";
        unsafe {
            let (handle, err) = native_udp_bind(addr.as_ptr() as i64, addr.len() as i64);
            assert_eq!(err, NetError::Success as i64);
            assert!(handle > 0);

            let close_err = native_udp_close(handle);
            assert_eq!(close_err, NetError::Success as i64);
        }
    }

    /// The events of one poll of `event_loop`: (handle, ready, token).
    #[cfg(any(unix, windows))]
    fn poll_events(event_loop: i64, max_events: i64, timeout_ms: i64) -> Vec<(i64, i64, i64)> {
        (0..rt_event_loop_poll(event_loop, max_events, timeout_ms))
            .map(|index| {
                (
                    rt_event_loop_poll_get_fd(index),
                    rt_event_loop_poll_get_ready(index),
                    rt_event_loop_poll_get_token(index),
                )
            })
            .collect()
    }

    /// A UDP socket with a datagram in it, so it stays readable.
    #[cfg(any(unix, windows))]
    fn readable_udp() -> i64 {
        let socket = UdpSocket::bind("127.0.0.1:0").unwrap();
        let sender = UdpSocket::bind("127.0.0.1:0").unwrap();
        sender.send_to(b"x", socket.local_addr().unwrap()).unwrap();
        register_udp_socket(socket)
    }

    #[cfg(any(unix, windows))]
    fn connected_pair() -> (i64, TcpStream) {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let peer = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        (register_tcp_stream(listener.accept().unwrap().0), peer)
    }

    #[cfg(any(unix, windows))]
    #[test]
    fn event_loop_reports_the_ready_handles_with_their_tokens() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let address = listener.local_addr().unwrap();
        let idle = register_udp_socket(UdpSocket::bind("127.0.0.1:0").unwrap());
        let waiting = register_tcp_listener(listener);
        let (stream, mut peer) = connected_pair();
        let event_loop = rt_event_loop_create();
        assert!(rt_event_loop_register(event_loop, idle, 0, 11, false));
        assert!(rt_event_loop_register(event_loop, waiting, 0, 22, false));
        assert!(rt_event_loop_register(event_loop, stream, 1, 33, false));

        let _client = TcpStream::connect(address).unwrap();
        assert_eq!(poll_events(event_loop, 64, 5000), [(waiting, 0, 22), (stream, 1, 33)]);

        // Registered again for both directions: one event, with the new token.
        peer.write_all(b"x").unwrap();
        assert!(rt_event_loop_register(event_loop, stream, 2, 44, false));
        assert!(rt_event_loop_deregister(event_loop, waiting));
        let deadline = std::time::Instant::now() + Duration::from_secs(5);
        while poll_events(event_loop, 64, 0) != [(stream, 2, 44)] {
            assert!(std::time::Instant::now() < deadline, "never readable and writable");
        }
        assert_eq!(rt_event_loop_poll_get_fd(1), -1);
        assert_eq!(rt_event_loop_poll_get_token(-1), -1);

        assert!(rt_event_loop_close(event_loop));
        assert!(poll_events(event_loop, 64, 0).is_empty());
        for handle in [idle, waiting, stream] {
            unregister_socket(handle);
        }
    }

    #[cfg(any(unix, windows))]
    #[test]
    fn event_loop_poll_waits_for_its_timeout() {
        let idle = register_udp_socket(UdpSocket::bind("127.0.0.1:0").unwrap());
        let event_loop = rt_event_loop_create();
        for registered in [false, true] {
            if registered {
                assert!(rt_event_loop_register(event_loop, idle, 0, 1, false));
            }
            let start = std::time::Instant::now();
            assert!(poll_events(event_loop, 64, 0).is_empty());
            assert!(poll_events(event_loop, 64, 60).is_empty());
            assert!(start.elapsed() >= Duration::from_millis(60), "registered={registered}");
        }
        assert_eq!(rt_event_loop_poll(event_loop, 0, 5000), 0);
        assert_eq!(rt_event_loop_poll(-1, 64, 5000), 0);
        rt_event_loop_close(event_loop);
        unregister_socket(idle);
    }

    #[cfg(any(unix, windows))]
    #[test]
    fn event_loop_skips_closed_handles_and_refuses_to_register_them() {
        let closed = readable_udp();
        let open = readable_udp();
        let event_loop = rt_event_loop_create();
        assert!(rt_event_loop_register(event_loop, closed, 0, 1, false));
        assert!(rt_event_loop_register(event_loop, open, 0, 2, false));
        unregister_socket(closed);
        assert_eq!(poll_events(event_loop, 64, 5000), [(open, 0, 2)]);
        assert_eq!(EVENT_LOOP_REGISTRY.lock().unwrap()[&event_loop].len(), 1);
        assert!(!rt_event_loop_register(event_loop, closed, 0, 3, false));
        assert!(!rt_event_loop_register(-1, open, 0, 3, false));
        rt_event_loop_close(event_loop);
        unregister_socket(open);
    }

    #[cfg(any(unix, windows))]
    #[test]
    fn event_loop_reports_a_hangup_and_an_error_as_readable() {
        let (stream, peer) = connected_pair();
        let event_loop = rt_event_loop_create();
        assert!(rt_event_loop_register(event_loop, stream, 0, 1, false));
        drop(peer);
        assert_eq!(poll_events(event_loop, 64, 5000), [(stream, 0, 1)]);
        rt_event_loop_deregister(event_loop, stream);
        unregister_socket(stream);

        #[cfg(target_os = "linux")]
        {
            // The refusal of a datagram sets POLLERR alone.
            let nobody = UdpSocket::bind("127.0.0.1:0").unwrap().local_addr().unwrap();
            let socket = UdpSocket::bind("127.0.0.1:0").unwrap();
            socket.connect(nobody).unwrap();
            socket.send(b"x").unwrap();
            let refused = register_udp_socket(socket);
            assert!(rt_event_loop_register(event_loop, refused, 0, 2, false));
            assert_eq!(poll_events(event_loop, 64, 5000), [(refused, 0, 2)]);
            unregister_socket(refused);
        }
        rt_event_loop_close(event_loop);
    }

    #[cfg(any(unix, windows))]
    #[test]
    fn event_loop_reports_a_failure_for_what_the_handle_waits_for() {
        use event_loop_sys::{FAILED, READ, WRITE};
        for bit in (0..15).map(|shift| 1i16 << shift).filter(|bit| FAILED & bit != 0) {
            assert_eq!([0, 1, 2].map(|interest| event_loop_ready(interest, bit)), [0, 1, 2]);
        }
        for interest in [0, 1, 2] {
            assert_eq!([READ, WRITE, READ | WRITE].map(|revents| event_loop_ready(interest, revents)), [0, 1, 2]);
        }
    }

    #[cfg(any(unix, windows))]
    #[test]
    fn event_loop_gives_every_ready_handle_its_turn() {
        let handles: Vec<i64> = (0..70).map(|_| readable_udp()).collect();
        let event_loop = rt_event_loop_create();
        for handle in &handles {
            assert!(rt_event_loop_register(event_loop, *handle, 0, *handle, false));
        }
        let first = poll_events(event_loop, 64, 5000);
        let second = poll_events(event_loop, 64, 5000);
        assert_eq!((first.len(), second.len()), (64, 64));
        let mut seen: Vec<i64> = first.iter().chain(&second).map(|event| event.0).collect();
        seen.sort();
        seen.dedup();
        assert_eq!(seen, handles);
        rt_event_loop_close(event_loop);
        for handle in handles {
            unregister_socket(handle);
        }
    }

    #[cfg(any(unix, windows))]
    #[test]
    fn event_loop_results_belong_to_the_polling_thread() {
        let handle = readable_udp();
        let event_loop = rt_event_loop_create();
        assert!(rt_event_loop_register(event_loop, handle, 0, 7, false));
        assert_eq!(rt_event_loop_poll(event_loop, 64, 5000), 1);
        std::thread::spawn(|| {
            let other = rt_event_loop_create();
            assert_eq!(rt_event_loop_poll(other, 64, 0), 0);
            rt_event_loop_close(other);
        })
        .join()
        .unwrap();
        assert_eq!(rt_event_loop_poll_get_fd(0), handle);
        assert_eq!(rt_event_loop_poll_get_token(0), 7);
        rt_event_loop_close(event_loop);
        unregister_socket(handle);
    }

    #[test]
    fn test_invalid_handle() {
        let result = native_tcp_close(99999);
        assert_eq!(result, NetError::InvalidHandle as i64);

        let result = native_udp_close(99999);
        assert_eq!(result, NetError::InvalidHandle as i64);
    }
}
