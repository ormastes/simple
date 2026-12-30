// ============================================================================
// TLS transport SFFI — rustls-backed server + client
// ============================================================================
//
// Both server and client paths use real TLS via rustls 0.23 (ring crypto
// provider; aws-lc-rs is not vendored).
//
// Server: `rt_tls_server_create/accept/upgrade_tcp/read/write/close/shutdown`.
// Listeners own a `std::net::TcpListener` + an `Arc<rustls::ServerConfig>`
// (immutable, shared without a lock, so a blocked accept never delays an
// `upgrade_tcp` on the same identity); per-connection state is a `(ServerConnection, TcpStream)` pair protected by
// a fine-grained mutex so the per-connection thread_spawn_with_args pattern in
// `src/app/ui.web/tls_serve_loop.spl` can serve multiple TLS clients in
// parallel.
//
// Client: `rt_tls_client_connect/read/write/close`.
// Uses a lazily-initialized `ClientConfig` with the platform verifier.
// Per-connection state is a `(ClientConnection, TcpStream)` pair in a separate
// handle table (`TLS_CLIENT_CONNS`).
//
// Handles live in a separate table from the TCP-native handles;
// `is_valid_handle(h)` only checks `h != 0` so the two namespaces coexist.

const TLS_CLIENT_IO_TIMEOUT: std::time::Duration = std::time::Duration::from_secs(5);
const TLS_CLIENT_WRITE_MAX: usize = 50 * 1024 * 1024;

fn tls_client_timeout_from_ms(timeout_ms: i64) -> Option<std::time::Duration> {
    if timeout_ms <= 0 {
        return None;
    }
    Some(std::time::Duration::from_millis(timeout_ms as u64))
}

fn apply_socket_timeout(
    stream: &std::net::TcpStream,
    timeout: std::time::Duration,
) -> std::io::Result<()> {
    stream.set_read_timeout(Some(timeout))?;
    stream.set_write_timeout(Some(timeout))?;
    Ok(())
}

fn connect_tls_client_socket(
    addr: &str,
    connect_timeout: std::time::Duration,
) -> std::io::Result<std::net::TcpStream> {
    let started = std::time::Instant::now();
    let mut last_error = None;
    let resolve_budget = connect_timeout
        .checked_sub(started.elapsed())
        .ok_or_else(|| std::io::Error::new(std::io::ErrorKind::TimedOut, "TLS DNS deadline exceeded"))?;
    for socket_addr in resolve_socket_addrs_with_timeout(addr.to_owned(), resolve_budget)? {
        let remaining = connect_timeout
            .checked_sub(started.elapsed())
            .ok_or_else(|| std::io::Error::new(std::io::ErrorKind::TimedOut, "TLS connect deadline exceeded"))?;
        match std::net::TcpStream::connect_timeout(&socket_addr, remaining) {
            Ok(stream) => {
                let io_budget = connect_timeout
                    .checked_sub(started.elapsed())
                    .ok_or_else(|| {
                    std::io::Error::new(std::io::ErrorKind::TimedOut, "TLS connect deadline exceeded")
                })?;
                stream.set_read_timeout(Some(io_budget))?;
                stream.set_write_timeout(Some(io_budget))?;
                return Ok(stream);
            }
            Err(error) => last_error = Some(error),
        }
    }
    Err(last_error.unwrap_or_else(|| {
        std::io::Error::new(
            std::io::ErrorKind::AddrNotAvailable,
            "TLS target resolved to no addresses",
        )
    }))
}

fn empty_text() -> crate::value::RuntimeValue {
    unsafe { crate::value::collections::rt_string_new(std::ptr::null(), 0) }
}

// ---------------------------------------------------------------------------
// rustls handle tables (server side)
// ---------------------------------------------------------------------------

struct TlsListenerEntry {
    listener: std::net::TcpListener,
    config: std::sync::Arc<rustls::ServerConfig>,
}

struct TlsConnEntry {
    conn: rustls::ServerConnection,
    stream: std::net::TcpStream,
}

lazy_static::lazy_static! {
    static ref TLS_LISTENERS: std::sync::Mutex<HashMap<i64, std::sync::Arc<TlsListenerEntry>>> =
        std::sync::Mutex::new(HashMap::new());
    static ref TLS_CONNS: std::sync::Mutex<HashMap<i64, std::sync::Arc<std::sync::Mutex<TlsConnEntry>>>> =
        std::sync::Mutex::new(HashMap::new());
}

struct TlsClientConnEntry {
    conn: rustls::ClientConnection,
    stream: std::net::TcpStream,
}

lazy_static::lazy_static! {
    static ref TLS_CLIENT_CONNS: std::sync::Mutex<HashMap<i64, std::sync::Arc<std::sync::Mutex<TlsClientConnEntry>>>> =
        std::sync::Mutex::new(HashMap::new());
    static ref TLS_CLIENT_CONFIG: Result<std::sync::Arc<rustls::ClientConfig>, String> = {
        use rustls_platform_verifier::BuilderVerifierExt;
        let provider = std::sync::Arc::new(rustls::crypto::ring::default_provider());
        rustls::ClientConfig::builder_with_provider(provider)
            .with_safe_default_protocol_versions()
            .map_err(|error| format!("TLS protocol configuration failed: {error}"))?
            .with_platform_verifier()
            .map(|builder| std::sync::Arc::new(builder.with_no_client_auth()))
            .map_err(|error| format!("platform TLS verifier unavailable: {error}"))
    };
}

fn platform_tls_client_config() -> Result<std::sync::Arc<rustls::ClientConfig>, String> {
    TLS_CLIENT_CONFIG.as_ref().cloned().map_err(Clone::clone)
}

const TLS_HANDLE_BIT: i64 = 0x4000_0000_0000_0000;

static NEXT_RUSTLS_HANDLE: std::sync::atomic::AtomicI64 = std::sync::atomic::AtomicI64::new(1);

fn next_rustls_listener_handle() -> i64 {
    TLS_HANDLE_BIT | (NEXT_RUSTLS_HANDLE.fetch_add(1, std::sync::atomic::Ordering::SeqCst) << 1)
}

fn next_rustls_conn_handle() -> i64 {
    TLS_HANDLE_BIT | (NEXT_RUSTLS_HANDLE.fetch_add(1, std::sync::atomic::Ordering::SeqCst) << 1) | 1
}

fn runtime_value_to_path_string(v: crate::value::RuntimeValue) -> Option<String> {
    let (ptr, len) = runtime_text_ptr_len(v)?;
    if ptr == 0 || len <= 0 {
        return Some(String::new());
    }
    let slice = unsafe { std::slice::from_raw_parts(ptr as *const u8, len as usize) };
    std::str::from_utf8(slice).ok().map(|s| s.to_string())
}

fn load_tls_certs(path: &std::path::Path) -> Result<Vec<rustls::pki_types::CertificateDer<'static>>, String> {
    let file = std::fs::File::open(path).map_err(|e| format!("cert open {:?}: {}", path, e))?;
    let mut rd = std::io::BufReader::new(file);
    let certs: Vec<_> = rustls_pemfile::certs(&mut rd)
        .collect::<Result<_, _>>()
        .map_err(|e| format!("cert parse {:?}: {}", path, e))?;
    if certs.is_empty() {
        return Err("no CERTIFICATE blocks found in PEM".into());
    }
    Ok(certs)
}

fn load_tls_key(path: &std::path::Path) -> Result<rustls::pki_types::PrivateKeyDer<'static>, String> {
    let file = std::fs::File::open(path).map_err(|e| format!("key open {:?}: {}", path, e))?;
    let mut rd = std::io::BufReader::new(file);
    rustls_pemfile::private_key(&mut rd)
        .map_err(|e| format!("key parse {:?}: {}", path, e))?
        .ok_or_else(|| "no PRIVATE KEY / RSA PRIVATE KEY / EC PRIVATE KEY block found".into())
}

fn read_text_from_stream(handle: i64, max_bytes: i64) -> crate::value::RuntimeValue {
    if max_bytes <= 0 {
        return empty_text();
    }
    let size = max_bytes.min(65_536);
    let mut buffer = vec![0u8; size as usize];
    let (read, err) = unsafe { native_tcp_read(handle, buffer.as_mut_ptr() as i64, size) };
    if err != NetError::Success as i64 || read <= 0 {
        return empty_text();
    }
    unsafe { crate::value::collections::rt_string_new(buffer.as_ptr(), read as u64) }
}

fn write_text_to_stream(handle: i64, data: crate::value::RuntimeValue) -> i64 {
    let Some((ptr, len)) = runtime_text_ptr_len(data) else {
        return -1;
    };
    let (written, err) = unsafe { native_tcp_write(handle, ptr, len) };
    if err == NetError::Success as i64 { written } else { -err }
}

fn write_bytes_to_stream(handle: i64, data: crate::value::RuntimeValue) -> i64 {
    let Some(bytes) = runtime_byte_array_to_vec(data) else {
        return -1;
    };
    let (written, err) = unsafe { native_tcp_write(handle, bytes.as_ptr() as i64, bytes.len() as i64) };
    if err == NetError::Success as i64 { written } else { -err }
}

fn tls_client_connect_impl_with_timeout(
    host_str: &str,
    port: i64,
    sni_name: &str,
    timeout: std::time::Duration,
) -> i64 {
    let config = match platform_tls_client_config() {
        Ok(config) => config,
        Err(error) => {
            eprintln!("rt_tls_client_connect: {error}");
            return -1;
        }
    };
    let server_name = match rustls::pki_types::ServerName::try_from(sni_name.to_string()) {
        Ok(sn) => sn,
        Err(e) => {
            eprintln!("rt_tls_client_connect: invalid server name '{}': {}", sni_name, e);
            return -1;
        }
    };
    let conn = match rustls::ClientConnection::new(config, server_name) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("rt_tls_client_connect: ClientConnection::new: {}", e);
            return -1;
        }
    };
    let addr = format!("{}:{}", host_str, port);
    let tcp_stream = match connect_tls_client_socket(&addr, timeout) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("rt_tls_client_connect: TCP connect {}: {}", addr, e);
            return -1;
        }
    };
    register_tls_client_and_handshake(conn, tcp_stream, timeout)
}

/// New client session for `sni_name` under `config`, or None with a diagnostic.
fn tls_client_session(
    config: std::sync::Arc<rustls::ClientConfig>,
    sni_name: &str,
) -> Option<rustls::ClientConnection> {
    let server_name = match rustls::pki_types::ServerName::try_from(sni_name.to_string()) {
        Ok(sn) => sn,
        Err(e) => {
            eprintln!("rt_tls_client_upgrade_tcp: invalid server name '{}': {}", sni_name, e);
            return None;
        }
    };
    match rustls::ClientConnection::new(config, server_name) {
        Ok(c) => Some(c),
        Err(e) => {
            eprintln!("rt_tls_client_upgrade_tcp: ClientConnection::new: {}", e);
            None
        }
    }
}

/// STARTTLS client upgrade for a stream owned outside the runtime socket
/// registry (the interpreter keeps its own TCP handle table). Runs the
/// handshake eagerly, like `rt_tls_client_connect`. Returns the client
/// connection handle, or -1 (dropping `stream`) on failure.
pub fn tls_client_upgrade_stream(stream: std::net::TcpStream, sni_name: &str) -> i64 {
    match platform_tls_client_config() {
        Ok(config) => tls_client_upgrade_stream_with(config, stream, sni_name),
        Err(error) => {
            eprintln!("rt_tls_client_upgrade_tcp: {error}");
            -1
        }
    }
}

fn tls_client_upgrade_stream_with(
    config: std::sync::Arc<rustls::ClientConfig>,
    stream: std::net::TcpStream,
    sni_name: &str,
) -> i64 {
    match tls_client_session(config, sni_name) {
        Some(conn) => register_tls_client_and_handshake(conn, stream, TLS_CLIENT_IO_TIMEOUT),
        None => -1,
    }
}

/// Registry-handle upgrade under an explicit trust config; the TCP handle is
/// consumed only on success.
fn tls_client_upgrade_registered(
    tcp_handle: i64,
    sni_name: &str,
    config: Option<std::sync::Arc<rustls::ClientConfig>>,
) -> i64 {
    let stream = {
        let registry = SOCKET_REGISTRY.lock().unwrap();
        match registry.get(&tcp_handle) {
            Some(SocketEntry::TcpStream(stream)) => match stream.try_clone() {
                Ok(clone) => clone,
                Err(_) => return -1,
            },
            _ => return -1,
        }
    };
    let conn = match config {
        Some(config) => tls_client_upgrade_stream_with(config, stream, sni_name),
        None => tls_client_upgrade_stream(stream, sni_name),
    };
    if conn >= 0 {
        SOCKET_REGISTRY.lock().unwrap().remove(&tcp_handle);
    }
    conn
}

fn runtime_text_utf8<'a>(val: crate::value::RuntimeValue) -> Option<&'a str> {
    let (ptr, len) = runtime_text_ptr_len(val)?;
    if len < 0 {
        return None;
    }
    if ptr == 0 {
        return if len == 0 { Some("") } else { None };
    }
    let bytes = unsafe { std::slice::from_raw_parts(ptr as *const u8, len as usize) };
    std::str::from_utf8(bytes).ok()
}

/// Wrap an already-connected plaintext TCP stream (`rt_io_tcp_connect*` handle)
/// in a TLS client session after a STARTTLS exchange. On success the TCP handle
/// is consumed and the result is a handle for `rt_tls_client_*`. Returns -1,
/// leaving the TCP handle open and caller-owned, when the handle is not an open
/// TCP stream or the handshake fails.
#[no_mangle]
pub extern "C" fn rt_tls_client_upgrade_tcp(tcp_handle: i64, server_name: crate::value::RuntimeValue) -> i64 {
    let Some(sni_str) = runtime_text_utf8(server_name) else { return -1; };
    tls_client_upgrade_registered(tcp_handle, sni_str, None)
}

fn register_tls_client_and_handshake(
    conn: rustls::ClientConnection,
    tcp_stream: std::net::TcpStream,
    timeout: std::time::Duration,
) -> i64 {
    let handle = next_rustls_conn_handle();
    TLS_CLIENT_CONNS.lock().unwrap().insert(
        handle,
        std::sync::Arc::new(std::sync::Mutex::new(TlsClientConnEntry { conn, stream: tcp_stream })),
    );
    // Complete the TLS handshake eagerly so callers can read/write immediately
    {
        let entry_arc = TLS_CLIENT_CONNS.lock().unwrap().get(&handle).cloned();
        if let Some(arc) = entry_arc {
            let mut entry_guard = arc.lock().unwrap();
            let entry = &mut *entry_guard;
            if apply_socket_timeout(&entry.stream, timeout).is_err() {
                drop(entry_guard);
                TLS_CLIENT_CONNS.lock().unwrap().remove(&handle);
                return -1;
            }
            let mut tls_stream = rustls::Stream::new(&mut entry.conn, &mut entry.stream);
            if let Err(e) = std::io::Write::flush(&mut tls_stream) {
                eprintln!("rt_tls_client_connect: TLS handshake flush: {}", e);
                drop(entry_guard);
                TLS_CLIENT_CONNS.lock().unwrap().remove(&handle);
                return -1;
            }
        }
    }
    handle
}

#[no_mangle]
pub extern "C" fn rt_tls_client_connect(host: crate::value::RuntimeValue, port: i64) -> i64 {
    let Some(host_str) = runtime_text_utf8(host) else {
        return -1;
    };
    tls_client_connect_impl_with_timeout(host_str, port, host_str, TLS_CLIENT_IO_TIMEOUT)
}

#[no_mangle]
pub extern "C" fn rt_tls_client_connect_with_sni(
    host: crate::value::RuntimeValue,
    port: i64,
    server_name: crate::value::RuntimeValue,
) -> i64 {
    let Some(host_str) = runtime_text_utf8(host) else { return -1; };
    let Some(sni_str) = runtime_text_utf8(server_name) else { return -1; };
    tls_client_connect_impl_with_timeout(host_str, port, sni_str, TLS_CLIENT_IO_TIMEOUT)
}

#[no_mangle]
pub extern "C" fn rt_tls_client_connect_address_with_sni_timeout(
    address: crate::value::RuntimeValue,
    port: i64,
    server_name: crate::value::RuntimeValue,
    timeout_ms: i64,
) -> i64 {
    let Some(address_str) = runtime_text_utf8(address) else { return -1; };
    let Some(sni_str) = runtime_text_utf8(server_name) else { return -1; };
    let timeout = match tls_client_timeout_from_ms(timeout_ms) {
        Some(t) => t.min(TLS_CLIENT_IO_TIMEOUT),
        None => return -1,
    };
    tls_client_connect_impl_with_timeout(address_str, port, sni_str, timeout)
}

#[no_mangle]
pub extern "C" fn rt_tls_client_write(conn: i64, data: crate::value::RuntimeValue) -> i64 {
    rt_tls_client_write_timeout(conn, data, TLS_CLIENT_IO_TIMEOUT.as_millis() as i64)
}

#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_tls_client_write_timeout(
    conn: i64,
    data: crate::value::RuntimeValue,
    timeout_ms: i64,
) -> i64 {
    let Some((ptr, len)) = runtime_text_ptr_len(data) else { return -1; };
    if ptr == 0 || len < 0 { return -1; }
    let timeout = match tls_client_timeout_from_ms(timeout_ms) {
        Some(t) => t.min(TLS_CLIENT_IO_TIMEOUT),
        None => return -1,
    };
    let write_len = len as usize;
    if write_len > TLS_CLIENT_WRITE_MAX {
        return -1;
    }
    let slice = unsafe { std::slice::from_raw_parts(ptr as *const u8, len as usize) };
    let entry_arc = {
        let guard = TLS_CLIENT_CONNS.lock().unwrap();
        match guard.get(&conn) { Some(a) => a.clone(), None => return -1 }
    };
    let mut entry_guard = entry_arc.lock().unwrap();
    let entry = &mut *entry_guard;
    if apply_socket_timeout(&entry.stream, timeout).is_err() {
        return -1;
    }
    let mut tls_stream = rustls::Stream::new(&mut entry.conn, &mut entry.stream);
    match tls_stream.write_all(slice) {
        Ok(()) => {
            if write_len > i64::MAX as usize { return -1; }
            write_len as i64
        }
        Err(_) => -1,
    }
}

/// Checked client read: NIL is an I/O/contract failure, empty text is clean EOF.
#[no_mangle]
pub extern "C" fn rt_tls_client_read_checked(
    conn: i64,
    max_bytes: i64,
) -> crate::value::RuntimeValue {
    tls_client_read_timeout_impl(
        conn,
        max_bytes,
        TLS_CLIENT_IO_TIMEOUT.as_millis() as i64,
        true,
    )
}

/// Checked timeout read: NIL is failure, empty text is clean EOF.
#[no_mangle]
pub extern "C" fn rt_tls_client_read_timeout_checked(
    conn: i64,
    max_bytes: i64,
    timeout_ms: i64,
) -> crate::value::RuntimeValue {
    tls_client_read_timeout_impl(conn, max_bytes, timeout_ms, true)
}

/// Checked timeout read returning the raw bytes: NIL is failure, an empty
/// array is clean EOF. Same read as `rt_tls_client_read_timeout_checked`
/// (both wrap `tls_client_read_bytes_timeout`); use this one for binary
/// bodies, since a text value cannot carry arbitrary bytes through every
/// consumer (the interpreter decodes text as UTF-8).
#[no_mangle]
pub extern "C" fn rt_tls_client_read_bytes_timeout_checked(
    conn: i64,
    max_bytes: i64,
    timeout_ms: i64,
) -> crate::value::RuntimeValue {
    match tls_client_read_bytes_timeout(conn, max_bytes, timeout_ms) {
        None => crate::value::RuntimeValue::NIL,
        Some(bytes) if bytes.is_empty() => crate::value::collections::rt_array_new(0),
        Some(bytes) => unsafe {
            crate::value::sffi::file_io::rt_bytes_from_raw(bytes.as_ptr() as i64, bytes.len() as i64)
        },
    }
}

#[inline]
fn tls_client_read_timeout_impl(
    conn: i64,
    max_bytes: i64,
    timeout_ms: i64,
    checked: bool,
) -> crate::value::RuntimeValue {
    match tls_client_read_bytes_timeout(conn, max_bytes, timeout_ms) {
        None => tls_client_read_failure(checked),
        Some(bytes) if bytes.is_empty() => empty_text(),
        Some(bytes) => unsafe { crate::value::collections::rt_string_new(bytes.as_ptr(), bytes.len() as u64) },
    }
}

/// The one TLS client read every `rt_tls_client_read*` entry point wraps.
/// `None` = contract, timeout, or I/O failure (the connection is dropped from
/// the table on an I/O error); `Some(empty)` = clean EOF; otherwise the bytes
/// exactly as received.
pub fn tls_client_read_bytes_timeout(conn: i64, max_bytes: i64, timeout_ms: i64) -> Option<Vec<u8>> {
    if max_bytes <= 0 {
        return None;
    }
    let timeout = tls_client_timeout_from_ms(timeout_ms)?.min(TLS_CLIENT_IO_TIMEOUT);
    let entry_arc = {
        let guard = TLS_CLIENT_CONNS.lock().unwrap();
        guard.get(&conn)?.clone()
    };
    let size = max_bytes.min(65_536) as usize;
    let mut buf = vec![0u8; size];
    let read_result = {
        let mut entry_guard = entry_arc.lock().unwrap();
        let entry = &mut *entry_guard;
        if apply_socket_timeout(&entry.stream, timeout).is_err() {
            return None;
        }
        let mut tls_stream = rustls::Stream::new(&mut entry.conn, &mut entry.stream);
        tls_stream.read(&mut buf)
    };
    match read_result {
        Ok(n) => {
            buf.truncate(n);
            Some(buf)
        }
        Err(_) => {
            TLS_CLIENT_CONNS.lock().unwrap().remove(&conn);
            None
        }
    }
}

#[inline]
fn tls_client_read_failure(checked: bool) -> crate::value::RuntimeValue {
    if checked { crate::value::RuntimeValue::NIL } else { empty_text() }
}

#[no_mangle]
pub extern "C" fn rt_tls_client_close(conn: i64) -> bool {
    let removed = TLS_CLIENT_CONNS.lock().unwrap().remove(&conn);
    if let Some(arc) = removed {
        let mut entry = arc.lock().unwrap();
        entry.conn.send_close_notify();
        let _ = entry.stream.shutdown(std::net::Shutdown::Both);
        true
    } else { false }
}

/// Parse concatenated DER-encoded certificates from a byte buffer.
///
/// Each DER certificate is a SEQUENCE (tag 0x30) followed by a BER/DER
/// length encoding.  We walk the buffer, carving out individual certs.
fn parse_der_cert_chain(bytes: &[u8]) -> Result<Vec<rustls::pki_types::CertificateDer<'static>>, String> {
    let mut certs = Vec::new();
    let mut pos = 0;
    while pos < bytes.len() {
        if bytes[pos] != 0x30 {
            return Err(format!("expected SEQUENCE tag (0x30) at offset {}, got 0x{:02x}", pos, bytes[pos]));
        }
        // Parse DER length (BER definite form)
        let (content_len, header_len) = parse_der_length(&bytes[pos + 1..])
            .ok_or_else(|| format!("invalid DER length at offset {}", pos + 1))?;
        let total = 1 + header_len + content_len; // tag + length-encoding + content
        if pos + total > bytes.len() {
            return Err(format!(
                "DER cert at offset {} claims {} bytes but only {} remain",
                pos, total, bytes.len() - pos
            ));
        }
        certs.push(rustls::pki_types::CertificateDer::from(bytes[pos..pos + total].to_vec()));
        pos += total;
    }
    if certs.is_empty() {
        return Err("no DER certificates found in buffer".into());
    }
    Ok(certs)
}

/// Parse a BER/DER definite-form length field.
/// Returns `(content_length, number_of_bytes_consumed_for_length)`.
fn parse_der_length(bytes: &[u8]) -> Option<(usize, usize)> {
    if bytes.is_empty() {
        return None;
    }
    let first = bytes[0];
    if first < 0x80 {
        // Short form: the byte itself is the length
        Some((first as usize, 1))
    } else if first == 0x80 {
        // Indefinite form — not valid in DER
        None
    } else {
        // Long form: low 7 bits = number of subsequent length bytes
        let num_bytes = (first & 0x7f) as usize;
        if num_bytes > 4 || num_bytes == 0 || 1 + num_bytes > bytes.len() {
            return None;
        }
        let mut len: usize = 0;
        for i in 0..num_bytes {
            len = len.checked_shl(8)?.checked_add(bytes[1 + i] as usize)?;
        }
        Some((len, 1 + num_bytes))
    }
}

/// Try to interpret raw DER key bytes as a private key.
/// Attempts PKCS8 first, then falls back to PKCS1 (RSA) and SEC1 (EC).
fn parse_der_private_key(bytes: &[u8]) -> Result<rustls::pki_types::PrivateKeyDer<'static>, String> {
    // Try PKCS8 (most common for modern tooling)
    let pkcs8 = rustls::pki_types::PrivatePkcs8KeyDer::from(bytes.to_vec());
    let key = rustls::pki_types::PrivateKeyDer::Pkcs8(pkcs8);
    // Validate by attempting to build a signing key — if that fails, try other formats.
    // rustls doesn't expose a cheap validation, so we try each variant and let
    // ServerConfig::with_single_cert reject bad keys later.  We prefer PKCS8.
    // Fallback order: PKCS1 (RSA), SEC1 (EC).
    //
    // For now, return PKCS8 and let rustls validate during config build.
    // If users hit issues with PKCS1/SEC1 DER keys, extend the fallback here.
    Ok(key)
}

#[no_mangle]
pub extern "C" fn rt_tls_server_create_from_der(
    port: i64,
    cert_der: crate::value::RuntimeValue,
    key_der: crate::value::RuntimeValue,
) -> i64 {
    let Some(cert_bytes) = runtime_byte_array_to_vec(cert_der) else {
        eprintln!("rt_tls_server_create_from_der: failed to read cert_der as [u8]");
        return -1;
    };
    let Some(key_bytes) = runtime_byte_array_to_vec(key_der) else {
        eprintln!("rt_tls_server_create_from_der: failed to read key_der as [u8]");
        return -1;
    };
    let key_bytes = zeroize::Zeroizing::new(key_bytes); // wiped on every return
    if cert_bytes.is_empty() || key_bytes.is_empty() {
        eprintln!("rt_tls_server_create_from_der: cert_der or key_der is empty");
        return -1;
    }
    let certs = match parse_der_cert_chain(&cert_bytes) {
        Ok(c) => c,
        Err(e) => { eprintln!("rt_tls_server_create_from_der: {}", e); return -1; }
    };
    let key = match parse_der_private_key(&key_bytes) {
        Ok(k) => k,
        Err(e) => { eprintln!("rt_tls_server_create_from_der: {}", e); return -1; }
    };
    let provider = std::sync::Arc::new(rustls::crypto::ring::default_provider());
    let config = match rustls::ServerConfig::builder_with_provider(provider)
        .with_safe_default_protocol_versions()
        .and_then(|b| b.with_no_client_auth().with_single_cert(certs, key)
            .map_err(|e| rustls::Error::General(format!("{}", e))))
    {
        Ok(c) => c,
        Err(e) => { eprintln!("rt_tls_server_create_from_der: build config: {}", e); return -1; }
    };
    let addr = format!("0.0.0.0:{}", port);
    let listener = match std::net::TcpListener::bind(&addr) {
        Ok(l) => l,
        Err(e) => { eprintln!("rt_tls_server_create_from_der: bind {}: {}", addr, e); return -1; }
    };
    let handle = next_rustls_listener_handle();
    TLS_LISTENERS.lock().unwrap().insert(
        handle,
        std::sync::Arc::new(TlsListenerEntry {
            listener,
            config: std::sync::Arc::new(config),
        }),
    );
    handle
}

#[no_mangle]
pub extern "C" fn rt_tls_server_create(
    port: i64,
    cert_path: crate::value::RuntimeValue,
    key_path: crate::value::RuntimeValue,
) -> i64 {
    tls_server_create_on_impl("0.0.0.0", port, cert_path, key_path)
}

#[no_mangle]
pub extern "C" fn rt_tls_server_create_on(
    host: crate::value::RuntimeValue,
    port: i64,
    cert_path: crate::value::RuntimeValue,
    key_path: crate::value::RuntimeValue,
) -> i64 {
    let Some(host_str) = runtime_text_utf8(host) else { return -1; };
    tls_server_create_on_impl(host_str, port, cert_path, key_path)
}

fn tls_server_create_on_impl(
    host_str: &str,
    port: i64,
    cert_path: crate::value::RuntimeValue,
    key_path: crate::value::RuntimeValue,
) -> i64 {
    if host_str.is_empty() || host_str.contains('/') || host_str.contains('\\') {
        eprintln!("rt_tls_server_create_on: invalid bind host");
        return -1;
    }
    let Some(cert_path_str) = runtime_value_to_path_string(cert_path) else { return -1; };
    let Some(key_path_str) = runtime_value_to_path_string(key_path) else { return -1; };
    if cert_path_str.is_empty() || key_path_str.is_empty() {
        eprintln!("rt_tls_server_create_on: cert_path or key_path is empty");
        return -1;
    }
    let certs = match load_tls_certs(std::path::Path::new(&cert_path_str)) {
        Ok(c) => c,
        Err(e) => { eprintln!("rt_tls_server_create_on: {}", e); return -1; }
    };
    let key = match load_tls_key(std::path::Path::new(&key_path_str)) {
        Ok(k) => k,
        Err(e) => { eprintln!("rt_tls_server_create_on: {}", e); return -1; }
    };
    let provider = std::sync::Arc::new(rustls::crypto::ring::default_provider());
    let config = match rustls::ServerConfig::builder_with_provider(provider)
        .with_safe_default_protocol_versions()
        .and_then(|b| b.with_no_client_auth().with_single_cert(certs, key)
            .map_err(|e| rustls::Error::General(format!("{}", e))))
    {
        Ok(c) => c,
        Err(e) => { eprintln!("rt_tls_server_create_on: build config: {}", e); return -1; }
    };
    let addr = format!("{}:{}", host_str, port);
    let listener = match std::net::TcpListener::bind(&addr) {
        Ok(l) => l,
        Err(e) => { eprintln!("rt_tls_server_create_on: bind {}: {}", addr, e); return -1; }
    };
    let handle = next_rustls_listener_handle();
    TLS_LISTENERS.lock().unwrap().insert(
        handle,
        std::sync::Arc::new(TlsListenerEntry {
            listener,
            config: std::sync::Arc::new(config),
        }),
    );
    handle
}

#[no_mangle]
pub extern "C" fn rt_tls_server_accept(server: i64) -> i64 {
    let entry_arc = {
        let guard = TLS_LISTENERS.lock().unwrap();
        match guard.get(&server) { Some(a) => a.clone(), None => return -1 }
    };
    let stream = match entry_arc.listener.accept() { Ok((s, _)) => s, Err(_) => return -1 };
    let conn = match rustls::ServerConnection::new(entry_arc.config.clone()) {
        Ok(c) => c,
        Err(_) => return -1,
    };
    register_tls_server_conn(conn, stream)
}

fn register_tls_server_conn(conn: rustls::ServerConnection, stream: std::net::TcpStream) -> i64 {
    let handle = next_rustls_conn_handle();
    TLS_CONNS.lock().unwrap().insert(
        handle,
        std::sync::Arc::new(std::sync::Mutex::new(TlsConnEntry { conn, stream })),
    );
    handle
}

/// New server-side TLS session using the identity of listener `server`.
fn tls_server_session(server: i64) -> Option<rustls::ServerConnection> {
    let config = TLS_LISTENERS.lock().unwrap().get(&server)?.config.clone();
    rustls::ServerConnection::new(config).ok()
}

/// STARTTLS-style upgrade for a stream owned outside the runtime socket
/// registry (the interpreter keeps its own TCP handle table). The handshake
/// runs on the first read/write of the returned connection, exactly as after
/// `rt_tls_server_accept`. Returns -1 and drops `stream` for an unknown server.
pub fn tls_server_upgrade_stream(server: i64, stream: std::net::TcpStream) -> i64 {
    match tls_server_session(server) {
        Some(conn) => register_tls_server_conn(conn, stream),
        None => -1,
    }
}

/// Upgrade an accepted plaintext TCP connection (`rt_io_tcp_accept` handle) to
/// TLS with the identity of listener `server`. On success the TCP handle is
/// consumed and the result is a connection handle for `rt_tls_server_read_checked`
/// / `write` / `close_connection`. Returns -1, leaving the TCP handle open,
/// when `server` is unknown or `tcp_handle` is not an open TCP stream.
#[no_mangle]
pub extern "C" fn rt_tls_server_upgrade_tcp(server: i64, tcp_handle: i64) -> i64 {
    let Some(conn) = tls_server_session(server) else { return -1; };
    let stream = {
        let mut registry = SOCKET_REGISTRY.lock().unwrap();
        match registry.remove(&tcp_handle) {
            // Unshared means no other thread is mid-operation on this stream.
            Some(SocketEntry::TcpStream(shared)) => match Arc::try_unwrap(shared) {
                Ok(stream) => stream,
                Err(shared) => {
                    registry.insert(tcp_handle, SocketEntry::TcpStream(shared));
                    return -1;
                }
            },
            Some(other) => {
                registry.insert(tcp_handle, other);
                return -1;
            }
            None => return -1,
        }
    };
    register_tls_server_conn(conn, stream)
}

#[no_mangle]
pub extern "C" fn rt_tls_server_write(conn: i64, data: crate::value::RuntimeValue) -> i64 {
    let Some((ptr, len)) = runtime_text_ptr_len(data) else { return -1; };
    if ptr == 0 || len < 0 { return -1; }
    let slice = unsafe { std::slice::from_raw_parts(ptr as *const u8, len as usize) };
    tls_server_write_bytes_impl(conn, slice)
}

#[no_mangle]
pub extern "C" fn rt_tls_server_write_bytes(conn: i64, data: crate::value::RuntimeValue) -> i64 {
    let Some(bytes) = runtime_byte_array_to_vec(data) else { return -1; };
    tls_server_write_bytes_impl(conn, &bytes)
}

fn tls_server_write_bytes_impl(conn: i64, bytes: &[u8]) -> i64 {
    let entry_arc = {
        let guard = TLS_CONNS.lock().unwrap();
        match guard.get(&conn) { Some(a) => a.clone(), None => return -1 }
    };
    let mut entry_guard = entry_arc.lock().unwrap();
    let entry = &mut *entry_guard;
    let mut tls_stream = rustls::Stream::new(&mut entry.conn, &mut entry.stream);
    match tls_stream.write_all(bytes) {
        Ok(()) => bytes.len() as i64,
        Err(_) => -1,
    }
}

/// Checked server read: NIL is an I/O/contract failure, empty text is clean EOF.
#[no_mangle]
pub extern "C" fn rt_tls_server_read_checked(
    conn: i64,
    max_bytes: i64,
) -> crate::value::RuntimeValue {
    tls_server_read_impl(conn, max_bytes, true)
}

#[inline]
fn tls_server_read_impl(
    conn: i64,
    max_bytes: i64,
    checked: bool,
) -> crate::value::RuntimeValue {
    if max_bytes <= 0 { return tls_client_read_failure(checked); }
    let entry_arc = {
        let guard = TLS_CONNS.lock().unwrap();
        match guard.get(&conn) {
            Some(entry) => entry.clone(),
            None => return tls_client_read_failure(checked),
        }
    };
    let size = max_bytes.min(65_536) as usize;
    let mut buf = vec![0u8; size];
    let n = {
        let mut entry_guard = entry_arc.lock().unwrap();
        let entry = &mut *entry_guard;
        let mut tls_stream = rustls::Stream::new(&mut entry.conn, &mut entry.stream);
        match tls_stream.read(&mut buf) {
            Ok(n) => n,
            Err(_) => return tls_client_read_failure(checked),
        }
    };
    if n == 0 { return empty_text(); }
    unsafe { crate::value::collections::rt_string_new(buf.as_ptr(), n as u64) }
}

#[no_mangle]
pub extern "C" fn rt_tls_server_close_connection(conn: i64) -> bool {
    let removed = TLS_CONNS.lock().unwrap().remove(&conn);
    if let Some(arc) = removed {
        let mut entry = arc.lock().unwrap();
        entry.conn.send_close_notify();
        let _ = entry.stream.shutdown(std::net::Shutdown::Both);
        true
    } else { false }
}

#[no_mangle]
pub extern "C" fn rt_tls_server_shutdown(server: i64) -> bool {
    TLS_LISTENERS.lock().unwrap().remove(&server).is_some()
}

#[no_mangle]
pub extern "C" fn rt_tls_get_protocol_version(conn: i64) -> crate::value::RuntimeValue {
    // Check server connections first, then client connections
    if let Some(arc) = TLS_CONNS.lock().unwrap().get(&conn).cloned() {
        let entry = arc.lock().unwrap();
        if let Some(v) = entry.conn.protocol_version() {
            let s = match v {
                rustls::ProtocolVersion::TLSv1_2 => "TLSv1.2",
                rustls::ProtocolVersion::TLSv1_3 => "TLSv1.3",
                _ => return crate::value::RuntimeValue::NIL,
            };
            return unsafe { crate::value::collections::rt_string_new(s.as_ptr(), s.len() as u64) };
        }
    }
    if let Some(arc) = TLS_CLIENT_CONNS.lock().unwrap().get(&conn).cloned() {
        let entry = arc.lock().unwrap();
        if let Some(v) = entry.conn.protocol_version() {
            let s = match v {
                rustls::ProtocolVersion::TLSv1_2 => "TLSv1.2",
                rustls::ProtocolVersion::TLSv1_3 => "TLSv1.3",
                _ => return crate::value::RuntimeValue::NIL,
            };
            return unsafe { crate::value::collections::rt_string_new(s.as_ptr(), s.len() as u64) };
        }
    }
    crate::value::RuntimeValue::NIL
}

#[no_mangle]
pub extern "C" fn rt_tls_get_cipher_suite(conn: i64) -> crate::value::RuntimeValue {
    if let Some(arc) = TLS_CONNS.lock().unwrap().get(&conn).cloned() {
        let entry = arc.lock().unwrap();
        return entry.conn.negotiated_cipher_suite()
            .and_then(|suite| tls_cipher_suite_name(suite.suite()))
            .map(runtime_static_text)
            .unwrap_or(crate::value::RuntimeValue::NIL);
    }
    if let Some(arc) = TLS_CLIENT_CONNS.lock().unwrap().get(&conn).cloned() {
        let entry = arc.lock().unwrap();
        return entry.conn.negotiated_cipher_suite()
            .and_then(|suite| tls_cipher_suite_name(suite.suite()))
            .map(runtime_static_text)
            .unwrap_or(crate::value::RuntimeValue::NIL);
    }
    crate::value::RuntimeValue::NIL
}

#[no_mangle]
pub extern "C" fn rt_tls_get_negotiated_alpn(conn: i64) -> crate::value::RuntimeValue {
    if let Some(arc) = TLS_CONNS.lock().unwrap().get(&conn).cloned() {
        let entry = arc.lock().unwrap();
        return entry.conn.alpn_protocol().map(runtime_bytes_text).unwrap_or_else(empty_text);
    }
    if let Some(arc) = TLS_CLIENT_CONNS.lock().unwrap().get(&conn).cloned() {
        let entry = arc.lock().unwrap();
        return entry.conn.alpn_protocol().map(runtime_bytes_text).unwrap_or_else(empty_text);
    }
    crate::value::RuntimeValue::NIL
}

#[no_mangle]
pub extern "C" fn rt_tls_is_handshake_complete(conn: i64) -> crate::value::RuntimeValue {
    if let Some(arc) = TLS_CONNS.lock().unwrap().get(&conn).cloned() {
        return crate::value::RuntimeValue::from_bool(!arc.lock().unwrap().conn.is_handshaking());
    }
    if let Some(arc) = TLS_CLIENT_CONNS.lock().unwrap().get(&conn).cloned() {
        return crate::value::RuntimeValue::from_bool(!arc.lock().unwrap().conn.is_handshaking());
    }
    crate::value::RuntimeValue::NIL
}

#[inline]
fn runtime_static_text(value: &'static str) -> crate::value::RuntimeValue {
    runtime_bytes_text(value.as_bytes())
}

#[inline]
fn runtime_bytes_text(value: &[u8]) -> crate::value::RuntimeValue {
    unsafe { crate::value::collections::rt_string_new(value.as_ptr(), value.len() as u64) }
}

#[inline]
fn tls_cipher_suite_name(suite: rustls::CipherSuite) -> Option<&'static str> {
    use rustls::CipherSuite::*;
    match suite {
        TLS13_AES_128_GCM_SHA256 => Some("TLS_AES_128_GCM_SHA256"),
        TLS13_AES_256_GCM_SHA384 => Some("TLS_AES_256_GCM_SHA384"),
        TLS13_CHACHA20_POLY1305_SHA256 => Some("TLS_CHACHA20_POLY1305_SHA256"),
        TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256 => Some("TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256"),
        TLS_ECDHE_ECDSA_WITH_AES_256_GCM_SHA384 => Some("TLS_ECDHE_ECDSA_WITH_AES_256_GCM_SHA384"),
        TLS_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256 => Some("TLS_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256"),
        TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256 => Some("TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256"),
        TLS_ECDHE_RSA_WITH_AES_256_GCM_SHA384 => Some("TLS_ECDHE_RSA_WITH_AES_256_GCM_SHA384"),
        TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256 => Some("TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256"),
        _ => None,
    }
}

#[cfg(test)]
mod platform_trust_tests {
    use super::{
        rt_tls_client_read_bytes_timeout_checked, rt_tls_client_read_checked,
        rt_tls_client_read_timeout_checked, tls_client_read_bytes_timeout,
        rt_tls_server_read_checked, rt_tls_get_cipher_suite,
        rt_tls_get_negotiated_alpn, rt_tls_get_protocol_version,
        rt_tls_is_handshake_complete, TLS_CLIENT_CONFIG,
    };

    #[test]
    fn platform_verifier_initializes() {
        assert!(TLS_CLIENT_CONFIG.is_ok(), "{:?}", TLS_CLIENT_CONFIG.as_ref().err());
    }

    #[test]
    fn checked_client_and_server_reads_fail_closed_for_invalid_handles() {
        assert!(rt_tls_client_read_checked(-1, 1024).is_nil());
        assert!(rt_tls_client_read_timeout_checked(-1, 1024, 100).is_nil());
        assert!(rt_tls_server_read_checked(-1, 1024).is_nil());
    }

    #[test]
    fn bytes_read_fails_closed_exactly_like_the_text_read() {
        // Same contract as the text `_checked` read: every invalid input is a
        // failure (NIL / None), never an empty array that would read as EOF.
        assert!(rt_tls_client_read_bytes_timeout_checked(-1, 1024, 100).is_nil());
        assert!(rt_tls_client_read_bytes_timeout_checked(-1, 0, 100).is_nil());
        assert!(rt_tls_client_read_bytes_timeout_checked(-1, 1024, 0).is_nil());
        assert!(tls_client_read_bytes_timeout(-1, 1024, 100).is_none());
        assert!(tls_client_read_bytes_timeout(-1, -5, 100).is_none());
        assert!(tls_client_read_bytes_timeout(-1, 1024, -1).is_none());
    }

    #[test]
    fn invalid_connection_metadata_is_absent_not_fabricated() {
        assert!(rt_tls_get_protocol_version(-1).is_nil());
        assert!(rt_tls_get_cipher_suite(-1).is_nil());
        assert!(rt_tls_get_negotiated_alpn(-1).is_nil());
        assert!(rt_tls_is_handshake_complete(-1).is_nil());
    }
}

#[cfg(test)]
mod server_upgrade_tests {
    use super::{
        register_tcp_listener, rt_io_tcp_accept, rt_io_tcp_close, rt_io_tcp_read_line, rt_io_tcp_write_text,
        rt_tls_get_protocol_version, rt_tls_server_accept, rt_tls_server_close_connection,
        rt_tls_server_create_on, rt_tls_server_read_checked, rt_tls_server_shutdown, rt_tls_server_upgrade_tcp,
        rt_tls_server_write,
    };
    use crate::value::RuntimeValue;
    use std::io::{Read, Write};
    use std::net::{TcpListener, TcpStream};

    const IDENTITY_DIR: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/browser_tls_identity");

    fn text(s: &str) -> RuntimeValue {
        unsafe { crate::value::collections::rt_string_new(s.as_ptr(), s.len() as u64) }
    }

    #[allow(unused_unsafe)]
    fn text_out(value: RuntimeValue) -> String {
        assert!(!value.is_nil(), "expected text, got nil");
        let len = unsafe { crate::value::rt_string_len(value) } as usize;
        let data = unsafe { crate::value::rt_string_data(value) };
        String::from_utf8(unsafe { std::slice::from_raw_parts(data, len) }.to_vec()).unwrap()
    }

    fn identity_server(port: i64) -> i64 {
        let server = rt_tls_server_create_on(
            text("127.0.0.1"),
            port,
            text(&format!("{IDENTITY_DIR}/localhost.pem")),
            text(&format!("{IDENTITY_DIR}/localhost-key.pem")),
        );
        assert!(server > 0, "fixture identity must load");
        server
    }

    fn fixture_ca_client_config() -> std::sync::Arc<rustls::ClientConfig> {
        let pem = std::fs::read(format!("{IDENTITY_DIR}/ca.pem")).unwrap();
        let mut roots = rustls::RootCertStore::empty();
        for cert in rustls_pemfile::certs(&mut &pem[..]) {
            roots.add(cert.unwrap()).unwrap();
        }
        let provider = std::sync::Arc::new(rustls::crypto::ring::default_provider());
        std::sync::Arc::new(
            rustls::ClientConfig::builder_with_provider(provider)
                .with_safe_default_protocol_versions()
                .unwrap()
                .with_root_certificates(roots)
                .with_no_client_auth(),
        )
    }

    /// Plain loopback listener in the TCP registry, plus the address a client dials.
    fn plain_listener() -> (i64, std::net::SocketAddr) {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        (register_tcp_listener(listener), addr)
    }

    #[test]
    fn accepted_plain_connection_upgrades_to_tls_and_echoes() {
        let server = identity_server(0);
        let (listener, addr) = plain_listener();

        let client = std::thread::spawn(move || {
            let mut stream = TcpStream::connect(addr).unwrap();
            let mut greeting = [0u8; 11];
            stream.read_exact(&mut greeting).unwrap();
            assert_eq!(&greeting, b"+OK ready\r\n");
            stream.write_all(b"STLS\r\n").unwrap();
            let mut go_ahead = [0u8; 5];
            stream.read_exact(&mut go_ahead).unwrap();
            assert_eq!(&go_ahead, b"+OK\r\n");
            let name = rustls::pki_types::ServerName::try_from("localhost").unwrap();
            let mut conn = rustls::ClientConnection::new(fixture_ca_client_config(), name).unwrap();
            let mut tls = rustls::Stream::new(&mut conn, &mut stream);
            tls.write_all(b"ping").unwrap();
            let mut reply = [0u8; 9];
            tls.read_exact(&mut reply).unwrap();
            reply.to_vec()
        });

        let plain = rt_io_tcp_accept(listener);
        assert!(plain > 0);
        assert_eq!(rt_io_tcp_write_text(plain, text("+OK ready\r\n")), 11);
        assert_eq!(text_out(rt_io_tcp_read_line(plain)), "STLS\r\n");
        assert_eq!(rt_io_tcp_write_text(plain, text("+OK\r\n")), 5);

        let conn = rt_tls_server_upgrade_tcp(server, plain);
        assert!(conn > 0, "upgrade must yield a TLS connection handle");
        assert!(!rt_io_tcp_close(plain), "the plaintext handle is consumed by the upgrade");
        assert_eq!(text_out(rt_tls_server_read_checked(conn, 64)), "ping");
        assert_eq!(rt_tls_server_write(conn, text("pong:ping")), 9);
        assert_eq!(client.join().unwrap(), b"pong:ping");
        assert!(text_out(rt_tls_get_protocol_version(conn)).starts_with("TLSv1."));

        assert!(rt_tls_server_close_connection(conn));
        assert!(rt_tls_server_shutdown(server));
        assert!(rt_io_tcp_close(listener));
    }

    #[test]
    fn refused_upgrade_returns_minus_one_and_keeps_the_plain_connection() {
        assert_eq!(rt_tls_server_upgrade_tcp(-1, -1), -1);
        let server = identity_server(0);
        assert_eq!(rt_tls_server_upgrade_tcp(server, -1), -1);

        let (listener, addr) = plain_listener();
        assert_eq!(rt_tls_server_upgrade_tcp(server, listener), -1, "a listener is not a connection");
        let _peer = TcpStream::connect(addr).unwrap();
        let plain = rt_io_tcp_accept(listener);
        assert!(plain > 0);
        assert_eq!(rt_tls_server_upgrade_tcp(-1, plain), -1, "unknown TLS server");
        assert!(rt_io_tcp_close(plain), "a refused upgrade leaves the plaintext connection open");
        assert!(rt_io_tcp_close(listener), "a refused upgrade leaves the listener registered");
        assert!(rt_tls_server_shutdown(server));
    }

    #[test]
    fn upgrade_does_not_wait_for_a_blocked_implicit_tls_accept() {
        // Reserve a loopback port, then hand it to the TLS listener so the test can unblock accept.
        let reserved = TcpListener::bind("127.0.0.1:0").unwrap();
        let tls_port = reserved.local_addr().unwrap().port();
        drop(reserved);
        let server = identity_server(tls_port as i64);
        let accepting = std::thread::spawn(move || rt_tls_server_accept(server));
        std::thread::sleep(std::time::Duration::from_millis(200));

        let (listener, addr) = plain_listener();
        let _peer = TcpStream::connect(addr).unwrap();
        let plain = rt_io_tcp_accept(listener);
        let (done_tx, done_rx) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let _ = done_tx.send(rt_tls_server_upgrade_tcp(server, plain));
        });
        let conn = done_rx
            .recv_timeout(std::time::Duration::from_secs(5))
            .expect("upgrade must not block behind a pending rt_tls_server_accept");
        assert!(conn > 0);

        let _unblock = TcpStream::connect(("127.0.0.1", tls_port)).unwrap();
        let implicit = accepting.join().unwrap();
        assert!(implicit > 0);
        assert!(rt_tls_server_close_connection(implicit));
        assert!(rt_tls_server_close_connection(conn));
        assert!(rt_tls_server_shutdown(server));
        assert!(rt_io_tcp_close(listener));
    }

    /// Accept one plain connection on a std listener, run the SMTP-style
    /// STARTTLS exchange, upgrade server-side, read one message and answer it.
    fn starttls_echo_server(server: i64, listener: TcpListener) -> std::thread::JoinHandle<String> {
        std::thread::spawn(move || {
            let (mut stream, _) = listener.accept().unwrap();
            stream.write_all(b"220 ready\r\n").unwrap();
            let mut command = [0u8; 10];
            stream.read_exact(&mut command).unwrap();
            assert_eq!(&command, b"STARTTLS\r\n");
            stream.write_all(b"220 go\r\n").unwrap();
            let conn = super::tls_server_upgrade_stream(server, stream);
            assert!(conn > 0);
            let got = text_out(rt_tls_server_read_checked(conn, 64));
            assert_eq!(rt_tls_server_write(conn, text(&format!("pong:{got}"))), 9);
            assert!(rt_tls_server_close_connection(conn));
            got
        })
    }

    #[test]
    fn client_starttls_upgrade_wraps_the_registered_plain_stream() {
        let server = identity_server(0);
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let echo = starttls_echo_server(server, listener);

        let mut stream = TcpStream::connect(addr).unwrap();
        let mut greeting = [0u8; 11];
        stream.read_exact(&mut greeting).unwrap();
        assert_eq!(&greeting, b"220 ready\r\n");
        stream.write_all(b"STARTTLS\r\n").unwrap();
        let mut go_ahead = [0u8; 8];
        stream.read_exact(&mut go_ahead).unwrap();
        assert_eq!(&go_ahead, b"220 go\r\n");
        let plain = super::register_tcp_stream(stream);

        let conn = super::tls_client_upgrade_registered(plain, "localhost", Some(fixture_ca_client_config()));
        assert!(conn > 0, "client upgrade must yield a TLS connection handle");
        assert!(!rt_io_tcp_close(plain), "the plaintext handle is consumed by the upgrade");
        assert_eq!(super::rt_tls_client_write(conn, text("ping")), 4);
        assert_eq!(text_out(super::rt_tls_client_read_checked(conn, 64)), "pong:ping");
        assert_eq!(echo.join().unwrap(), "ping");
        assert!(super::rt_tls_client_close(conn));
        assert!(rt_tls_server_shutdown(server));
    }

    #[test]
    fn failed_client_upgrade_returns_minus_one_and_keeps_the_plain_stream() {
        assert_eq!(super::rt_tls_client_upgrade_tcp(-1, text("localhost")), -1);
        let (listener, addr) = plain_listener();
        assert_eq!(super::rt_tls_client_upgrade_tcp(listener, text("localhost")), -1, "a listener is not a stream");
        let peer = TcpStream::connect(addr).unwrap();
        let plain = rt_io_tcp_accept(listener);
        assert!(plain > 0);
        drop(peer); // the peer never speaks TLS: the handshake hits EOF
        assert_eq!(
            super::tls_client_upgrade_registered(plain, "localhost", Some(fixture_ca_client_config())),
            -1
        );
        assert!(rt_io_tcp_close(plain), "a failed upgrade leaves the plaintext stream open and caller-owned");
        assert!(rt_io_tcp_close(listener));
    }

    fn wait_for_probe(handle: i64, want: i64) -> i64 {
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
        loop {
            let got = super::rt_io_tcp_probe_peer(handle);
            if got == want || std::time::Instant::now() >= deadline {
                return got;
            }
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
    }

    #[test]
    fn tcp_peer_probe_reports_alive_pending_closed_without_consuming() {
        assert_eq!(super::rt_io_tcp_probe_peer(-1), 3, "unknown handle is Unsupported");
        let (listener, addr) = plain_listener();
        assert_eq!(super::rt_io_tcp_probe_peer(listener), 3, "a listener is not a stream");
        let mut peer = TcpStream::connect(addr).unwrap();
        let plain = rt_io_tcp_accept(listener);
        assert!(plain > 0);
        assert_eq!(super::rt_io_tcp_probe_peer(plain), 0, "idle open peer is Alive");
        peer.write_all(b"x\n").unwrap();
        assert_eq!(wait_for_probe(plain, 2), 2, "unread bytes are DataPending");
        assert_eq!(super::rt_io_tcp_probe_peer(plain), 2, "probing again: the bytes were not consumed");
        assert_eq!(text_out(rt_io_tcp_read_line(plain)), "x\n", "the probed bytes are still readable");
        drop(peer);
        assert_eq!(wait_for_probe(plain, 1), 1, "peer EOF is Closed");
        assert!(rt_io_tcp_close(plain));
        assert!(rt_io_tcp_close(listener));
    }

    #[test]
    fn invalid_utf8_text_arguments_return_minus_one() {
        let bad = crate::value::rt_string_new([0xFFu8, 0xFEu8].as_ptr(), 2);
        let ok = text("localhost");
        assert_eq!(super::rt_tls_client_upgrade_tcp(-1, bad), -1);
        assert_eq!(super::rt_tls_client_connect(bad, 443), -1);
        assert_eq!(super::rt_tls_client_connect_with_sni(bad, 443, ok), -1);
        assert_eq!(super::rt_tls_client_connect_with_sni(ok, 443, bad), -1);
        assert_eq!(super::rt_tls_client_connect_address_with_sni_timeout(bad, 443, ok, 100), -1);
        assert_eq!(super::rt_tls_client_connect_address_with_sni_timeout(ok, 443, bad, 100), -1);
        assert_eq!(super::rt_tls_server_create_on(bad, 0, ok, ok), -1);
    }
}
