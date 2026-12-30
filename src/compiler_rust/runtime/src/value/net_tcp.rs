// ============================================================================
// TCP SFFI functions
// ============================================================================

/// Simple-facing raw TCP socket creation for pre-bind socket options.
#[no_mangle]
pub extern "C" fn rt_io_tcp_socket_create(family: i64) -> i64 {
    let domain = match family {
        0 => Domain::IPV4,
        1 => Domain::IPV6,
        _ => return -(NetError::InvalidInput as i64),
    };
    match Socket::new(domain, Type::STREAM, Some(Protocol::TCP)) {
        Ok(socket) => register_tcp_socket(socket),
        Err(e) => -(NetError::from(e) as i64),
    }
}

/// Simple-facing bind for a pre-created TCP socket handle.
#[no_mangle]
pub extern "C" fn rt_io_tcp_bind_fd(handle: i64, addr: crate::value::RuntimeValue) -> bool {
    let Some((ptr, len)) = runtime_text_ptr_len(addr) else {
        return false;
    };
    let addr = unsafe {
        match parse_socket_addr(ptr, len) {
            Ok(a) => a,
            Err(_) => return false,
        }
    };
    let mut registry = SOCKET_REGISTRY.lock().unwrap();
    let Some(SocketEntry::TcpSocket(socket)) = registry.get_mut(&handle) else {
        return false;
    };
    socket.bind(&addr.into()).is_ok()
}

/// Simple-facing listen for a pre-created and bound TCP socket handle.
#[no_mangle]
pub extern "C" fn rt_io_tcp_listen(handle: i64, backlog: i64) -> bool {
    let mut registry = SOCKET_REGISTRY.lock().unwrap();
    let Some(entry) = registry.remove(&handle) else {
        return false;
    };
    match entry {
        SocketEntry::TcpSocket(socket) => {
            let backlog_i32 = if backlog <= 0 { 128 } else { backlog.min(i32::MAX as i64) as i32 };
            match socket.listen(backlog_i32) {
                Ok(()) => {
                    let listener: TcpListener = socket.into();
                    registry.insert(handle, SocketEntry::TcpListener(Arc::new(listener)));
                    true
                }
                Err(_) => false,
            }
        }
        other => {
            registry.insert(handle, other);
            false
        }
    }
}

/// Simple-facing nonblocking setter for TCP sockets, listeners, and streams.
#[no_mangle]
pub extern "C" fn rt_io_tcp_set_nonblocking(handle: i64, enabled: bool) -> bool {
    let registry = SOCKET_REGISTRY.lock().unwrap();
    let Some(entry) = registry.get(&handle) else {
        return false;
    };
    match entry {
        SocketEntry::TcpSocket(socket) => socket.set_nonblocking(enabled).is_ok(),
        SocketEntry::TcpListener(listener) => listener.set_nonblocking(enabled).is_ok(),
        SocketEntry::TcpStream(stream) => stream.set_nonblocking(enabled).is_ok(),
        _ => false,
    }
}

/// Simple-facing SO_REUSEADDR setter for pre-bind TCP sockets.
#[no_mangle]
pub extern "C" fn rt_io_tcp_set_reuseaddr(handle: i64, enabled: bool) -> bool {
    let registry = SOCKET_REGISTRY.lock().unwrap();
    let Some(SocketEntry::TcpSocket(socket)) = registry.get(&handle) else {
        return false;
    };
    socket.set_reuse_address(enabled).is_ok()
}

/// Simple-facing SO_REUSEPORT setter for pre-bind TCP sockets.
#[no_mangle]
pub extern "C" fn rt_io_tcp_set_reuseport(handle: i64, enabled: bool) -> bool {
    #[cfg(unix)]
    {
        use std::os::fd::AsRawFd;
        let registry = SOCKET_REGISTRY.lock().unwrap();
        let Some(SocketEntry::TcpSocket(socket)) = registry.get(&handle) else {
            return false;
        };
        let value: libc::c_int = if enabled { 1 } else { 0 };
        let rc = unsafe {
            libc::setsockopt(
                socket.as_raw_fd(),
                libc::SOL_SOCKET,
                libc::SO_REUSEPORT,
                &value as *const _ as *const libc::c_void,
                std::mem::size_of_val(&value) as libc::socklen_t,
            )
        };
        rc == 0
    }
    #[cfg(not(unix))]
    {
        let _ = handle;
        let _ = enabled;
        true
    }
}

/// Bind a TCP listener to an address.
/// Returns (handle, error_code)
#[no_mangle]
pub unsafe extern "C" fn native_tcp_bind(addr_ptr: i64, addr_len: i64) -> (i64, i64) {
    let addr = parse_addr!(addr_ptr, addr_len, err_to_tuple2);

    match TcpListener::bind(addr) {
        Ok(listener) => {
            let handle = register_tcp_listener(listener);
            (handle, NetError::Success as i64)
        }
        Err(e) => (0, NetError::from(e) as i64),
    }
}

/// Accept an incoming TCP connection.
/// Returns (stream_handle, peer_addr_ptr, error_code)
#[no_mangle]
pub extern "C" fn native_tcp_accept(handle: i64) -> (i64, i64, i64) {
    // Blocking accept runs on a cloned Arc, never under SOCKET_REGISTRY.
    let Some(listener) = socket_arc!(handle, TcpListener) else {
        return (0, 0, NetError::InvalidHandle as i64);
    };

    match listener.accept() {
        Ok((stream, peer_addr)) => {
            let stream_handle = register_tcp_stream(stream);
            let addr_ptr = addr_to_string_ptr(&peer_addr);
            (stream_handle, addr_ptr, NetError::Success as i64)
        }
        Err(e) => (0, 0, NetError::from(e) as i64),
    }
}

/// Connect to a remote TCP address.
/// Returns (handle, local_addr_ptr, error_code)
#[no_mangle]
pub unsafe extern "C" fn native_tcp_connect(addr_ptr: i64, addr_len: i64) -> (i64, i64, i64) {
    let addr = parse_addr!(addr_ptr, addr_len, err_to_tuple3);

    match TcpStream::connect(addr) {
        Ok(stream) => {
            let local_addr = stream.local_addr().ok();
            let handle = register_tcp_stream(stream);
            let local_ptr = local_addr.map(|a| addr_to_string_ptr(&a)).unwrap_or(0);
            (handle, local_ptr, NetError::Success as i64)
        }
        Err(e) => (0, 0, NetError::from(e) as i64),
    }
}

/// Connect to a remote TCP address with timeout.
/// Returns (handle, local_addr_ptr, error_code)
#[no_mangle]
pub unsafe extern "C" fn native_tcp_connect_timeout(
    addr_ptr: i64,
    addr_len: i64,
    timeout_ns: i64,
) -> (i64, i64, i64) {
    let addr = parse_addr!(addr_ptr, addr_len, err_to_tuple3);

    let timeout = if timeout_ns > 0 {
        Duration::from_nanos(timeout_ns as u64)
    } else {
        Duration::from_secs(30) // Default 30 second timeout
    };

    match TcpStream::connect_timeout(&addr, timeout) {
        Ok(stream) => {
            let local_addr = stream.local_addr().ok();
            let handle = register_tcp_stream(stream);
            let local_ptr = local_addr.map(|a| addr_to_string_ptr(&a)).unwrap_or(0);
            (handle, local_ptr, NetError::Success as i64)
        }
        Err(e) => (0, 0, NetError::from(e) as i64),
    }
}

/// Read data from a TCP stream.
/// Returns (bytes_read, error_code)
#[no_mangle]
pub unsafe extern "C" fn native_tcp_read(handle: i64, buf_ptr: i64, buf_len: i64) -> (i64, i64) {
    validate_buffer!(buf_ptr, buf_len, err_to_tuple2);

    with_socket_mut!(handle, TcpStream, err_to_tuple2, stream => {
        let buf = std::slice::from_raw_parts_mut(buf_ptr as *mut u8, buf_len as usize);
        match stream.read(buf) {
            Ok(n) => (n as i64, NetError::Success as i64),
            Err(e) => (0, NetError::from(e) as i64),
        }
    })
}

/// Write data to a TCP stream.
/// Returns (bytes_written, error_code)
#[no_mangle]
pub unsafe extern "C" fn native_tcp_write(
    handle: i64,
    data_ptr: i64,
    data_len: i64,
) -> (i64, i64) {
    validate_buffer!(data_ptr, data_len, err_to_tuple2);

    with_socket_mut!(handle, TcpStream, err_to_tuple2, stream => {
        let data = std::slice::from_raw_parts(data_ptr as *const u8, data_len as usize);
        match stream.write(data) {
            Ok(n) => (n as i64, NetError::Success as i64),
            Err(e) => (0, NetError::from(e) as i64),
        }
    })
}

/// Flush a TCP stream's output buffer.
/// Returns error_code
#[no_mangle]
pub extern "C" fn native_tcp_flush(handle: i64) -> i64 {
    with_socket_mut!(handle, TcpStream, err_to_i64, stream => {
        match stream.flush() {
            Ok(_) => NetError::Success as i64,
            Err(e) => NetError::from(e) as i64,
        }
    })
}

/// Shutdown a TCP stream (0=read, 1=write, 2=both).
/// Returns error_code
#[no_mangle]
pub extern "C" fn native_tcp_shutdown(handle: i64, how: i64) -> i64 {
    with_socket!(handle, TcpStream, err_to_i64, stream => {
        let shutdown = match how {
            0 => std::net::Shutdown::Read,
            1 => std::net::Shutdown::Write,
            _ => std::net::Shutdown::Both,
        };

        match stream.shutdown(shutdown) {
            Ok(_) => NetError::Success as i64,
            Err(e) => NetError::from(e) as i64,
        }
    })
}

/// Close a TCP socket (listener or stream).
/// Returns error_code
#[no_mangle]
pub extern "C" fn native_tcp_close(handle: i64) -> i64 {
    close_socket(handle)
}

/// Set the connection backlog for a TCP listener.
/// Returns error_code
#[no_mangle]
pub extern "C" fn native_tcp_set_backlog(_handle: i64, _backlog: i64) -> i64 {
    // Note: Rust's TcpListener doesn't expose backlog setting after bind.
    // This would require using socket2 for more control.
    // For now, this is a no-op (backlog is set at bind time).
    NetError::Success as i64
}

/// Set TCP_NODELAY option.
/// Returns error_code
#[no_mangle]
pub extern "C" fn native_tcp_set_nodelay(handle: i64, nodelay: i64) -> i64 {
    with_socket!(handle, TcpStream, err_to_i64, stream => {
        match stream.set_nodelay(nodelay != 0) {
            Ok(_) => NetError::Success as i64,
            Err(e) => NetError::from(e) as i64,
        }
    })
}

/// Set keepalive option.
/// Returns error_code
#[no_mangle]
pub extern "C" fn native_tcp_set_keepalive(handle: i64, keepalive_ns: i64) -> i64 {
    with_socket!(handle, TcpStream, err_to_i64, stream => {
        // Convert to socket2 for keepalive control
        // keepalive_ns > 0 means enable, 0 means disable
        let socket = Socket::from(stream.try_clone().unwrap());
        let enable = keepalive_ns > 0;

        match socket.set_keepalive(enable) {
            Ok(_) => NetError::Success as i64,
            Err(e) => NetError::from(e) as i64,
        }
    })
}

// Use macro to generate timeout setters
impl_timeout_setter!(native_tcp_set_read_timeout, TcpStream, set_read_timeout);
impl_timeout_setter!(native_tcp_set_write_timeout, TcpStream, set_write_timeout);

/// Get TCP_NODELAY option.
/// Returns (nodelay, error_code)
#[no_mangle]
pub extern "C" fn native_tcp_get_nodelay(handle: i64) -> (i64, i64) {
    with_socket!(handle, TcpStream, err_to_tuple2, stream => {
        match stream.nodelay() {
            Ok(nodelay) => (if nodelay { 1 } else { 0 }, NetError::Success as i64),
            Err(e) => (0, NetError::from(e) as i64),
        }
    })
}

/// Peek data from a TCP stream without consuming it.
/// Returns (bytes_peeked, error_code)
#[no_mangle]
pub unsafe extern "C" fn native_tcp_peek(handle: i64, buf_ptr: i64, buf_len: i64) -> (i64, i64) {
    validate_buffer!(buf_ptr, buf_len, err_to_tuple2);

    with_socket!(handle, TcpStream, err_to_tuple2, stream => {
        let buf = std::slice::from_raw_parts_mut(buf_ptr as *mut u8, buf_len as usize);
        match stream.peek(buf) {
            Ok(n) => (n as i64, NetError::Success as i64),
            Err(e) => (0, NetError::from(e) as i64),
        }
    })
}

fn runtime_text_ptr_len(text: crate::value::RuntimeValue) -> Option<(i64, i64)> {
    let ptr = crate::value::collections::rt_string_data(text);
    if ptr.is_null() {
        return None;
    }
    let len = crate::value::collections::rt_string_len(text);
    if len < 0 {
        return None;
    }
    Some((ptr as i64, len))
}

fn timeout_nanos_from_ms(millis: i64) -> i64 {
    if millis <= 0 {
        -1
    } else {
        millis.saturating_mul(1_000_000)
    }
}

/// Simple-facing TCP bind wrapper.
#[no_mangle]
pub extern "C" fn rt_io_tcp_bind(addr: crate::value::RuntimeValue) -> i64 {
    let Some((ptr, len)) = runtime_text_ptr_len(addr) else {
        return -(NetError::InvalidAddress as i64);
    };
    let (handle, err) = unsafe { native_tcp_bind(ptr, len) };
    if err == NetError::Success as i64 { handle } else { -err }
}

/// Simple-facing TCP accept wrapper.
#[no_mangle]
pub extern "C" fn rt_io_tcp_accept(handle: i64) -> i64 {
    let (stream_handle, _peer_addr, err) = native_tcp_accept(handle);
    if err == NetError::Success as i64 {
        stream_handle
    } else {
        -err
    }
}

/// Simple-facing TCP accept with timeout wrapper.
#[no_mangle]
pub extern "C" fn rt_io_tcp_accept_timeout(handle: i64, ms: i64) -> i64 {
    if ms <= 0 {
        return -(NetError::InvalidInput as i64);
    }
    let bounded_ms = ms.min(i32::MAX as i64) as u64;
    let deadline = std::time::Instant::now() + Duration::from_millis(bounded_ms);

    loop {
        let accept_result = {
            let registry = SOCKET_REGISTRY.lock().unwrap();
            let entry = match registry.get(&handle) {
                Some(e) => e,
                None => return -(NetError::InvalidHandle as i64),
            };
            let listener = match entry {
                SocketEntry::TcpListener(l) => l,
                _ => return -(NetError::InvalidHandle as i64),
            };
            let _ = listener.set_nonblocking(true);
            let result = listener.accept();
            let _ = listener.set_nonblocking(false);
            result
        };

        match accept_result {
            Ok((stream, _peer)) => return register_tcp_stream(stream),
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                if std::time::Instant::now() >= deadline {
                    return -(NetError::TimedOut as i64);
                }
                std::thread::sleep(Duration::from_millis(1));
            }
            Err(e) => return -(NetError::from(e) as i64),
        }
    }
}

#[no_mangle]
pub extern "C" fn rt_io_tcp_connect(addr: crate::value::RuntimeValue) -> i64 {
    let Some((ptr, len)) = runtime_text_ptr_len(addr) else {
        return -(NetError::InvalidAddress as i64);
    };
    let (handle, _local_addr, err) = unsafe { native_tcp_connect(ptr, len) };
    if err == NetError::Success as i64 { handle } else { -err }
}

#[no_mangle]
pub extern "C" fn rt_io_tcp_connect_timeout(addr: crate::value::RuntimeValue, ms: i64) -> i64 {
    if ms <= 0 {
        return -(NetError::InvalidInput as i64);
    }
    let Some((ptr, len)) = runtime_text_ptr_len(addr) else {
        return -(NetError::InvalidAddress as i64);
    };
    let timeout_ns = ms.saturating_mul(1_000_000);
    let (handle, _local_addr, err) = unsafe { native_tcp_connect_timeout(ptr, len, timeout_ns) };
    if err == NetError::Success as i64 { handle } else { -err }
}

/// Start a non-blocking TCP connect to `addr`. Returns a connected or
/// in-progress `TcpStream` (always left in non-blocking mode).
pub fn tcp_connect_start_addr(addr: SocketAddr) -> std::io::Result<TcpStream> {
    let socket = Socket::new(Domain::for_address(addr), Type::STREAM, Some(Protocol::TCP))?;
    socket.set_nonblocking(true)?;
    match socket.connect(&addr.into()) {
        Ok(()) => Ok(socket.into()),
        Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => Ok(socket.into()),
        #[cfg(unix)]
        Err(e) if matches!(e.raw_os_error(), Some(libc::EINPROGRESS | libc::EINTR | libc::EALREADY)) => {
            Ok(socket.into())
        }
        #[cfg(windows)]
        Err(e) if matches!(e.raw_os_error(), Some(10035 | 10036 | 10037)) => Ok(socket.into()),
        Err(e) => Err(e),
    }
}

/// Poll a non-blocking TCP connect stream: 0=pending, 1=connected, -1=failed.
/// Never blocks and never closes the stream.
pub fn tcp_connect_poll_stream(stream: &TcpStream) -> i64 {
    #[cfg(unix)]
    {
        use std::os::unix::io::AsRawFd;
        let mut pfd = libc::pollfd {
            fd: stream.as_raw_fd(),
            events: libc::POLLOUT,
            revents: 0,
        };
        let ready = unsafe { libc::poll(&mut pfd, 1, 0) };
        if ready == 0 {
            return 0;
        }
        if ready < 0 {
            if std::io::Error::last_os_error().raw_os_error() == Some(libc::EINTR) {
                return 0;
            }
            return -1;
        }
        if (pfd.revents & libc::POLLNVAL) != 0 {
            return -1;
        }
        if (pfd.revents & (libc::POLLOUT | libc::POLLERR | libc::POLLHUP)) == 0 {
            return 0;
        }
        match stream.take_error() {
            Ok(None) => {
                if (pfd.revents & libc::POLLERR) != 0 {
                    -1
                } else {
                    1
                }
            }
            Ok(Some(_)) | Err(_) => -1,
        }
    }
    #[cfg(not(unix))]
    {
        match stream.take_error() {
            Ok(None) => {}
            Ok(Some(_)) | Err(_) => return -1,
        }
        match stream.peer_addr() {
            Ok(_) => 1,
            Err(e)
                if matches!(
                    e.kind(),
                    std::io::ErrorKind::NotConnected | std::io::ErrorKind::WouldBlock
                ) =>
            {
                0
            }
            Err(_) => -1,
        }
    }
}

#[no_mangle]
pub extern "C" fn rt_io_tcp_connect_start(addr: crate::value::RuntimeValue) -> i64 {
    let Some((ptr, len)) = runtime_text_ptr_len(addr) else {
        return -1;
    };
    let parsed = unsafe { parse_socket_addr(ptr, len) };
    let Ok(socket_addr) = parsed else {
        return -1;
    };
    match tcp_connect_start_addr(socket_addr) {
        Ok(stream) => register_tcp_stream(stream),
        Err(_) => -1,
    }
}

#[no_mangle]
pub extern "C" fn rt_io_tcp_connect_poll(handle: i64) -> i64 {
    with_socket!(handle, TcpStream, |_| -1, stream => tcp_connect_poll_stream(stream))
}

struct DnsPendingJob {
    handle: i64,
    receiver: std::sync::mpsc::Receiver<String>,
}

lazy_static! {
    static ref DNS_PENDING_SLOTS: Mutex<Vec<DnsPendingJob>> = Mutex::new(Vec::new());
}
static DNS_NEXT_HANDLE: AtomicI64 = AtomicI64::new(1);

fn join_unique_ips(iter: std::vec::IntoIter<SocketAddr>) -> String {
    let mut addresses: Vec<String> = Vec::new();
    for addr in iter {
        let ip = addr.ip().to_string();
        if !addresses.iter().any(|existing| existing == &ip) {
            addresses.push(ip);
        }
    }
    addresses.join(",")
}

/// Start a non-blocking DNS lookup; returns handle > 0 immediately, or -1 on
/// invalid hostname, pool exhaustion (`NET_DNS_MAX_IN_FLIGHT`), or spawn error.
pub fn dns_lookup_start_host(host: &str) -> i64 {
    if host.is_empty() || host.len() >= 1024 {
        return -1;
    }
    if NET_DNS_IN_FLIGHT.fetch_add(1, Ordering::AcqRel) >= NET_DNS_MAX_IN_FLIGHT {
        NET_DNS_IN_FLIGHT.fetch_sub(1, Ordering::AcqRel);
        return -1;
    }
    let query = format!("{host}:0");
    let (sender, receiver) = std::sync::mpsc::sync_channel::<String>(1);
    let spawned = std::thread::Builder::new()
        .name("simple-dns".to_owned())
        .spawn(move || {
            let joined = match query.to_socket_addrs() {
                Ok(iter) => join_unique_ips(iter.collect::<Vec<_>>().into_iter()),
                Err(_) => String::new(),
            };
            NET_DNS_IN_FLIGHT.fetch_sub(1, Ordering::AcqRel);
            let _ = sender.send(joined);
        });
    if spawned.is_err() {
        NET_DNS_IN_FLIGHT.fetch_sub(1, Ordering::AcqRel);
        return -1;
    }
    let mut slots = DNS_PENDING_SLOTS.lock().unwrap();
    if slots.len() >= NET_DNS_MAX_IN_FLIGHT {
        return -1;
    }
    let mut handle = DNS_NEXT_HANDLE.fetch_add(1, Ordering::AcqRel);
    if handle <= 0 {
        DNS_NEXT_HANDLE.store(1, Ordering::Release);
        handle = DNS_NEXT_HANDLE.fetch_add(1, Ordering::AcqRel);
    }
    slots.push(DnsPendingJob { handle, receiver });
    handle
}

/// Poll a non-blocking DNS handle without waiting. Returns `None` while pending;
/// `Some(joined)` (empty on failure / invalid / cancelled) once finished,
/// releasing the handle slot.
pub fn dns_lookup_poll_handle(handle: i64) -> Option<String> {
    if handle <= 0 {
        return Some(String::new());
    }
    let mut slots = DNS_PENDING_SLOTS.lock().unwrap();
    let Some(pos) = slots.iter().position(|job| job.handle == handle) else {
        return Some(String::new());
    };
    match slots[pos].receiver.try_recv() {
        Ok(joined) => {
            slots.remove(pos);
            Some(joined)
        }
        Err(std::sync::mpsc::TryRecvError::Disconnected) => {
            slots.remove(pos);
            Some(String::new())
        }
        Err(std::sync::mpsc::TryRecvError::Empty) => None,
    }
}

/// Cancel a non-blocking DNS handle without blocking on the resolver thread.
/// Returns `true` if the handle was active and released, `false` otherwise.
pub fn dns_lookup_cancel_handle(handle: i64) -> bool {
    if handle <= 0 {
        return false;
    }
    let mut slots = DNS_PENDING_SLOTS.lock().unwrap();
    let Some(pos) = slots.iter().position(|job| job.handle == handle) else {
        return false;
    };
    slots.remove(pos);
    true
}

#[no_mangle]
pub extern "C" fn rt_dns_lookup_start(hostname: crate::value::RuntimeValue) -> i64 {
    let Some((ptr, len)) = runtime_text_ptr_len(hostname) else {
        return -1;
    };
    let bytes = unsafe { std::slice::from_raw_parts(ptr as *const u8, len as usize) };
    let Ok(host) = std::str::from_utf8(bytes) else {
        return -1;
    };
    dns_lookup_start_host(host)
}

#[no_mangle]
pub extern "C" fn rt_dns_lookup_poll(handle: i64) -> crate::value::RuntimeValue {
    match dns_lookup_poll_handle(handle) {
        None => crate::value::RuntimeValue::NIL,
        Some(joined) => crate::value::collections::rt_string_new(joined.as_ptr(), joined.len() as u64),
    }
}

#[no_mangle]
pub extern "C" fn rt_dns_lookup_cancel(handle: i64) -> bool {
    dns_lookup_cancel_handle(handle)
}

#[no_mangle]
pub extern "C" fn rt_dns_lookup(hostname: crate::value::RuntimeValue) -> crate::value::RuntimeValue {
    rt_dns_lookup_timeout_ms(hostname, NET_DNS_LOOKUP_TIMEOUT.as_millis() as i64)
}

/// Resolve with an explicit budget in ms; a budget <= 0 answers empty without resolving.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_dns_lookup_timeout_ms(hostname: crate::value::RuntimeValue, timeout_ms: i64) -> crate::value::RuntimeValue {
    if timeout_ms <= 0 {
        return crate::value::collections::rt_string_new(std::ptr::null(), 0);
    }
    let Some((ptr, len)) = runtime_text_ptr_len(hostname) else {
        return crate::value::collections::rt_string_new(std::ptr::null(), 0);
    };
    let bytes = unsafe { std::slice::from_raw_parts(ptr as *const u8, len as usize) };
    let Ok(host) = std::str::from_utf8(bytes) else {
        return crate::value::collections::rt_string_new(std::ptr::null(), 0);
    };
    let Ok(iter) = resolve_socket_addrs_with_timeout(format!("{host}:0"), std::time::Duration::from_millis(timeout_ms as u64)) else {
        return crate::value::collections::rt_string_new(std::ptr::null(), 0);
    };

    let mut addresses: Vec<String> = Vec::new();
    for addr in iter {
        let ip = addr.ip().to_string();
        if !addresses.iter().any(|existing| existing == &ip) {
            addresses.push(ip);
        }
    }
    let joined = addresses.join(",");
    crate::value::collections::rt_string_new(joined.as_ptr(), joined.len() as u64)
}

#[no_mangle]
pub extern "C" fn rt_io_tcp_read(handle: i64, size: i64) -> crate::value::RuntimeValue {
    if size < 0 {
        return crate::value::RuntimeValue::NIL;
    }
    if size == 0 {
        return crate::value::collections::rt_array_new(0);
    }
    let mut buffer = vec![0u8; size as usize];
    let (read, err) = unsafe { native_tcp_read(handle, buffer.as_mut_ptr() as i64, size) };
    if err != NetError::Success as i64 {
        return crate::value::RuntimeValue::NIL;
    }
    if read <= 0 {
        return crate::value::collections::rt_array_new(0);
    }
    unsafe { crate::value::sffi::file_io::rt_bytes_from_raw(buffer.as_ptr() as i64, read) }
}

#[no_mangle]
pub extern "C" fn rt_io_tcp_read_exact(handle: i64, size: i64) -> crate::value::RuntimeValue {
    if size <= 0 {
        return crate::value::collections::rt_array_new(0);
    }
    let mut buffer = vec![0u8; size as usize];
    let mut offset = 0usize;
    while offset < buffer.len() {
        let remaining = buffer.len() - offset;
        let (read, err) =
            unsafe { native_tcp_read(handle, buffer[offset..].as_mut_ptr() as i64, remaining as i64) };
        if err != NetError::Success as i64 || read <= 0 {
            return crate::value::collections::rt_array_new(0);
        }
        offset += read as usize;
    }
    unsafe { crate::value::sffi::file_io::file_ops::bytes_to_runtime_array(&buffer) }
}

#[no_mangle]
pub extern "C" fn rt_io_tcp_read_exact_len(handle: i64, size: i64) -> i64 {
    if size <= 0 {
        return 0;
    }
    let mut buffer = vec![0u8; size as usize];
    let mut offset = 0usize;
    while offset < buffer.len() {
        let remaining = buffer.len() - offset;
        let (read, err) =
            unsafe { native_tcp_read(handle, buffer[offset..].as_mut_ptr() as i64, remaining as i64) };
        if err != NetError::Success as i64 || read <= 0 {
            return -1;
        }
        offset += read as usize;
    }
    offset as i64
}

fn read_line_chunked(mut stream: &TcpStream, bytes: Option<&mut Vec<u8>>) -> Result<i64, std::io::Error> {
    let mut bytes = bytes;
    let mut total = 0i64;
    let mut chunk = [0u8; 1024];
    loop {
        match stream.peek(&mut chunk) {
            Ok(0) => break,
            Ok(n) => {
                let read = &chunk[..n];
                let newline_at = read.iter().position(|&byte| byte == b'\n');
                let take_len = match newline_at {
                    Some(newline) => newline + 1,
                    None => n,
                };
                stream.read_exact(&mut chunk[..take_len])?;
                if let Some(out) = bytes.as_deref_mut() {
                    out.extend_from_slice(&chunk[..take_len]);
                }
                total += take_len as i64;
                if newline_at.is_some() || total >= 8192 {
                    break;
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => break,
            Err(e) => return Err(e),
        }
    }
    Ok(total)
}

#[no_mangle]
pub extern "C" fn rt_io_tcp_read_line(handle: i64) -> crate::value::RuntimeValue {
    let mut bytes = Vec::new();
    with_socket_mut!(handle, TcpStream, |_| crate::value::RuntimeValue::NIL, stream => {
        if read_line_chunked(stream, Some(&mut bytes)).is_err() {
            return crate::value::RuntimeValue::NIL;
        }
        if bytes.is_empty() {
            crate::value::RuntimeValue::NIL
        } else {
            unsafe { crate::value::collections::rt_string_new(bytes.as_ptr(), bytes.len() as u64) }
        }
    })
}

#[no_mangle]
pub extern "C" fn rt_io_tcp_drain_line(handle: i64) -> i64 {
    with_socket_mut!(handle, TcpStream, |_| -1, stream => {
        match read_line_chunked(stream, None) {
            Ok(0) => -1,
            Ok(n) => n,
            Err(_) => -1,
        }
    })
}

#[no_mangle]
pub extern "C" fn rt_io_tcp_write(handle: i64, data: crate::value::RuntimeValue) -> i64 {
    let Some(bytes) = runtime_byte_array_to_vec(data) else {
        return -1;
    };
    let (written, err) = unsafe { native_tcp_write(handle, bytes.as_ptr() as i64, bytes.len() as i64) };
    if err == NetError::Success as i64 { written } else { -err }
}

// The pure-Simple hosted runtime supplies a signal-safe Unix socket send.
// The Rust seed does not provide this Docker attach transport capability.
#[no_mangle]
pub extern "C" fn rt_io_socket_send_nosigpipe(
    _handle: i64,
    _data: crate::value::RuntimeValue,
) -> i64 {
    -1
}

#[no_mangle]
pub extern "C" fn rt_io_tcp_write_text(handle: i64, data: crate::value::RuntimeValue) -> i64 {
    let Some((ptr, len)) = runtime_text_ptr_len(data) else {
        return -1;
    };
    let (written, err) = unsafe { native_tcp_write(handle, ptr, len) };
    if err == NetError::Success as i64 { written } else { -err }
}

#[no_mangle]
pub extern "C" fn rt_io_tcp_write_text_read_exact_len(handle: i64, data: crate::value::RuntimeValue) -> i64 {
    let Some((ptr, len)) = runtime_text_ptr_len(data) else {
        return -1;
    };
    with_socket_mut!(handle, TcpStream, |_| -1, stream => {
        let bytes = unsafe { std::slice::from_raw_parts(ptr as *const u8, len as usize) };
        if stream.write_all(bytes).is_err() {
            return -1;
        }
        let mut buffer = vec![0u8; len as usize];
        if stream.read_exact(&mut buffer).is_err() {
            return -1;
        }
        len
    })
}

#[no_mangle]
pub extern "C" fn rt_io_tcp_flush(handle: i64) -> bool {
    native_tcp_flush(handle) == NetError::Success as i64
}

/// Non-consuming peer probe: 0=Alive 1=Closed 2=DataPending 3=Unsupported.
/// Never blocks and never consumes bytes. Unix peeks with `MSG_DONTWAIT`, so
/// the socket's blocking mode is untouched; elsewhere the probe briefly
/// switches the stream non-blocking and restores the runtime default
/// (blocking), since std cannot query the previous mode.
pub fn tcp_probe_peer_stream(stream: &TcpStream) -> i64 {
    let mut byte = [0u8; 1];
    #[cfg(unix)]
    let peeked: std::io::Result<usize> = {
        use std::os::unix::io::AsRawFd;
        let n = unsafe {
            libc::recv(
                stream.as_raw_fd(),
                byte.as_mut_ptr() as *mut libc::c_void,
                1,
                libc::MSG_PEEK | libc::MSG_DONTWAIT,
            )
        };
        if n < 0 { Err(std::io::Error::last_os_error()) } else { Ok(n as usize) }
    };
    #[cfg(not(unix))]
    let peeked: std::io::Result<usize> = {
        if stream.set_nonblocking(true).is_err() {
            return 3;
        }
        let result = stream.peek(&mut byte);
        if stream.set_nonblocking(false).is_err() {
            return 3;
        }
        result
    };
    match peeked {
        Ok(0) => 1,
        Ok(_) => 2,
        Err(e) if matches!(e.kind(), std::io::ErrorKind::WouldBlock | std::io::ErrorKind::Interrupted) => 0,
        Err(_) => 1,
    }
}

#[no_mangle]
pub extern "C" fn rt_io_tcp_probe_peer(handle: i64) -> i64 {
    with_socket!(handle, TcpStream, |_| 3, stream => tcp_probe_peer_stream(stream))
}

#[no_mangle]
pub extern "C" fn rt_io_tcp_close(handle: i64) -> bool {
    native_tcp_close(handle) == NetError::Success as i64
}

#[no_mangle]
pub extern "C" fn rt_io_tcp_local_addr(handle: i64) -> crate::value::RuntimeValue {
    with_socket!(handle, TcpListener, |_| {
        with_socket!(handle, TcpStream, |_| crate::value::RuntimeValue::NIL, stream => match stream.local_addr() {
            Ok(addr) => {
                let text = addr.to_string();
                unsafe { crate::value::collections::rt_string_new(text.as_ptr(), text.len() as u64) }
            }
            Err(_) => crate::value::RuntimeValue::NIL,
        })
    }, listener => match listener.local_addr() {
        Ok(addr) => {
            let text = addr.to_string();
            unsafe { crate::value::collections::rt_string_new(text.as_ptr(), text.len() as u64) }
        }
        Err(_) => crate::value::RuntimeValue::NIL,
    })
}

#[no_mangle]
pub extern "C" fn rt_io_tcp_peer_addr(handle: i64) -> crate::value::RuntimeValue {
    with_socket!(handle, TcpStream, |_| crate::value::RuntimeValue::NIL, stream => match stream.peer_addr() {
        Ok(addr) => {
            let text = addr.to_string();
            unsafe { crate::value::collections::rt_string_new(text.as_ptr(), text.len() as u64) }
        }
        Err(_) => crate::value::RuntimeValue::NIL,
    })
}

#[no_mangle]
pub extern "C" fn rt_io_tcp_set_nodelay(handle: i64, enabled: bool) -> bool {
    native_tcp_set_nodelay(handle, if enabled { 1 } else { 0 }) == NetError::Success as i64
}

#[no_mangle]
pub extern "C" fn rt_io_tcp_set_read_timeout(handle: i64, ms: i64) -> bool {
    native_tcp_set_read_timeout(handle, timeout_nanos_from_ms(ms))
        == NetError::Success as i64
}

#[no_mangle]
pub extern "C" fn rt_io_tcp_set_write_timeout(handle: i64, ms: i64) -> bool {
    native_tcp_set_write_timeout(handle, timeout_nanos_from_ms(ms))
        == NetError::Success as i64
}

#[no_mangle]
pub extern "C" fn rt_io_tcp_shutdown(handle: i64, how: i64) -> bool {
    native_tcp_shutdown(handle, how) == NetError::Success as i64
}

#[cfg(test)]
mod tcp_read_contract_tests {
    use super::*;

    #[test]
    fn socket_family_contract_rejects_unknown_values() {
        assert_eq!(
            rt_io_tcp_socket_create(4),
            -(NetError::InvalidInput as i64)
        );
    }

    #[test]
    fn scalar_timeout_sentinel_maps_without_runtime_value() {
        assert_eq!(timeout_nanos_from_ms(-1), -1);
        assert_eq!(timeout_nanos_from_ms(0), -1);
        assert_eq!(timeout_nanos_from_ms(25), 25_000_000);
        assert_eq!(timeout_nanos_from_ms(i64::MAX), i64::MAX);
    }

    #[test]
    fn connect_timeout_rejects_non_positive_budget_before_network_io() {
        assert_eq!(
            rt_io_tcp_connect_timeout(crate::value::RuntimeValue::NIL, 0),
            -(NetError::InvalidInput as i64)
        );
    }

    #[test]
    fn nonblocking_connect_and_dns_primitives_work() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();

        let stream = tcp_connect_start_addr(addr).unwrap();
        let deadline = std::time::Instant::now() + Duration::from_secs(2);
        let mut state = 0;
        while state == 0 && std::time::Instant::now() < deadline {
            state = tcp_connect_poll_stream(&stream);
            if state == 0 {
                std::thread::sleep(Duration::from_millis(1));
            }
        }
        assert_eq!(state, 1);
        let (_accepted, _) = listener.accept().unwrap();
        drop(stream);
        drop(listener);

        let closed_listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let closed_addr = closed_listener.local_addr().unwrap();
        drop(closed_listener);
        if let Ok(refused) = tcp_connect_start_addr(closed_addr) {
            let rdeadline = std::time::Instant::now() + Duration::from_secs(2);
            let mut rstate = 0;
            while rstate == 0 && std::time::Instant::now() < rdeadline {
                rstate = tcp_connect_poll_stream(&refused);
                if rstate == 0 {
                    std::thread::sleep(Duration::from_millis(1));
                }
            }
            assert_eq!(rstate, -1);
        }

        assert_eq!(rt_io_tcp_connect_poll(-1), -1);
        assert_eq!(dns_lookup_start_host(""), -1);
        assert!(!dns_lookup_cancel_handle(-1));
        assert_eq!(dns_lookup_poll_handle(-1), Some(String::new()));

        let h = dns_lookup_start_host("127.0.0.1");
        assert!(h > 0);
        let ddeadline = std::time::Instant::now() + Duration::from_secs(2);
        let mut res = None;
        while res.is_none() && std::time::Instant::now() < ddeadline {
            res = dns_lookup_poll_handle(h);
            if res.is_none() {
                std::thread::sleep(Duration::from_millis(1));
            }
        }
        assert_eq!(res, Some("127.0.0.1".to_string()));
        assert_eq!(dns_lookup_poll_handle(h), Some(String::new()));
        assert!(!dns_lookup_cancel_handle(h));

        let ch = dns_lookup_start_host("127.0.0.1");
        assert!(ch > 0);
        assert!(dns_lookup_cancel_handle(ch));
        assert!(!dns_lookup_cancel_handle(ch));
    }

    #[test]
    fn accept_timeout_rejects_non_positive_budget_before_polling() {
        assert_eq!(
            rt_io_tcp_accept_timeout(-1, 0),
            -(NetError::InvalidInput as i64)
        );
    }

    #[test]
    fn tcp_read_failure_is_nil_not_empty_bytes() {
        assert_eq!(rt_io_tcp_read(-1, 16), crate::value::RuntimeValue::NIL);
    }
}

/// Regression tests for the registry-lock-across-blocking-I/O deadlock
/// (doc/08_tracking/bug/rust_runtime_tcp_socket_registry_lock_held_across_blocking_read_2026-12-01.md).
/// Every registry-touching call runs on a worker thread; the test thread only
/// waits with a deadline, so a regression fails instead of hanging the suite.
#[cfg(test)]
mod registry_lock_not_held_across_blocking_io_tests {
    use super::*;
    use std::sync::mpsc;

    const DEADLINE: Duration = Duration::from_secs(5);
    const LET_IT_BLOCK: Duration = Duration::from_millis(200);

    /// Returns (listener_handle, listener_addr).
    fn listen() -> (i64, SocketAddr) {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        (register_tcp_listener(listener), addr)
    }

    /// Returns (client_handle, server_handle) of one loopback connection.
    fn connected_pair() -> (i64, i64) {
        let (listener, addr) = listen();
        let client = register_tcp_stream(TcpStream::connect(addr).unwrap());
        // The peer-address string is a few leaked bytes per test; not read here.
        let (server, _peer_addr, err) = native_tcp_accept(listener);
        assert_eq!(err, NetError::Success as i64);
        close_socket(listener);
        (client, server)
    }

    fn spawn_with_result<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> mpsc::Receiver<T> {
        let (tx, rx) = mpsc::channel();
        std::thread::spawn(move || {
            let _ = tx.send(f());
        });
        rx
    }

    fn write_line(handle: i64, text: &'static str) -> mpsc::Receiver<(i64, i64)> {
        spawn_with_result(move || unsafe { native_tcp_write(handle, text.as_ptr() as i64, text.len() as i64) })
    }

    #[test]
    fn read_line_blocked_does_not_block_peer_write() {
        let (client, server) = connected_pair();
        let reader = spawn_with_result(move || {
            let line = rt_io_tcp_read_line(server);
            if line.is_nil() { -1 } else { crate::value::collections::rt_string_len(line) }
        });
        std::thread::sleep(LET_IT_BLOCK);
        let writer = write_line(client, "hi\n");
        assert_eq!(writer.recv_timeout(DEADLINE).expect("write blocked behind read_line"), (3, 0));
        assert_eq!(reader.recv_timeout(DEADLINE).expect("read_line never returned"), 3);
        close_socket(client);
        close_socket(server);
    }

    #[test]
    fn read_line_blocked_does_not_block_unrelated_socket() {
        let (client, server) = connected_pair();
        let (other_client, other_server) = connected_pair();
        let reader = spawn_with_result(move || rt_io_tcp_drain_line(server));
        std::thread::sleep(LET_IT_BLOCK);
        let other = spawn_with_result(move || native_tcp_set_nodelay(other_client, 1));
        assert_eq!(other.recv_timeout(DEADLINE).expect("unrelated socket op blocked"), 0);
        let writer = write_line(client, "x\n");
        assert_eq!(writer.recv_timeout(DEADLINE).unwrap(), (2, 0));
        assert_eq!(reader.recv_timeout(DEADLINE).unwrap(), 2);
        for h in [client, server, other_client, other_server] {
            close_socket(h);
        }
    }

    #[test]
    fn blocked_accept_does_not_block_other_sockets() {
        let (listener, addr) = listen();
        let (client, server) = connected_pair();
        let acceptor = spawn_with_result(move || native_tcp_accept(listener).0);
        std::thread::sleep(LET_IT_BLOCK);
        let writer = write_line(client, "y\n");
        assert_eq!(writer.recv_timeout(DEADLINE).expect("write blocked behind accept"), (2, 0));
        let peer = TcpStream::connect(addr).unwrap();
        let accepted = acceptor.recv_timeout(DEADLINE).expect("accept never returned");
        assert!(accepted > 0);
        drop(peer);
        for h in [listener, client, server, accepted] {
            close_socket(h);
        }
    }

    #[test]
    fn blocked_udp_recv_does_not_block_sender() {
        let a = UdpSocket::bind("127.0.0.1:0").unwrap();
        let a_addr = a.local_addr().unwrap().to_string();
        let a = register_udp_socket(a);
        let b = register_udp_socket(UdpSocket::bind("127.0.0.1:0").unwrap());
        let receiver = spawn_with_result(move || {
            let mut buf = [0u8; 16];
            unsafe { native_udp_recv(a, buf.as_mut_ptr() as i64, buf.len() as i64) }
        });
        std::thread::sleep(LET_IT_BLOCK);
        let sender = spawn_with_result(move || unsafe {
            native_udp_send_to(b, b"ping".as_ptr() as i64, 4, a_addr.as_ptr() as i64, a_addr.len() as i64)
        });
        assert_eq!(sender.recv_timeout(DEADLINE).expect("send blocked behind recv"), (4, 0));
        assert_eq!(receiver.recv_timeout(DEADLINE).expect("recv never returned"), (4, 0));
        close_socket(a);
        close_socket(b);
    }

    #[test]
    fn close_wakes_a_reader_blocked_on_the_same_socket() {
        let (client, server) = connected_pair();
        let reader = spawn_with_result(move || rt_io_tcp_read_line(server).is_nil());
        std::thread::sleep(LET_IT_BLOCK);
        let closer = spawn_with_result(move || close_socket(server));
        assert_eq!(closer.recv_timeout(DEADLINE).expect("close blocked behind read_line"), 0);
        assert!(reader.recv_timeout(DEADLINE).expect("closed socket left its reader blocked"));
        close_socket(client);
    }

    #[test]
    fn local_addr_of_a_stream_handle_does_not_self_deadlock() {
        let (client, server) = connected_pair();
        let result = spawn_with_result(move || rt_io_tcp_local_addr(client).is_nil());
        assert!(!result.recv_timeout(DEADLINE).expect("rt_io_tcp_local_addr self-deadlocked"));
        close_socket(client);
        close_socket(server);
    }
}
