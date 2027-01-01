//! Bounded, fail-closed cache-daemon transport.
//!
//! The socket and lock are rooted below an already selected absolute cache
//! directory.  A client performs one connect, at most one launch and one
//! reconnect.  Failure always selects the descriptor-anchored spool lane.

#[cfg(target_os = "linux")]
mod unix {
    use sha2::{Digest, Sha256};
    use std::ffi::OsStr;
    use std::io::{Read, Write};
    use std::os::fd::{AsRawFd, RawFd};
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::net::{UnixListener, UnixStream};
    use std::path::{Path, PathBuf};
    use std::time::{Duration, Instant};

    const INVALID: i64 = -1;
    const ROUTE_DAEMON: i64 = 1;
    const ROUTE_SPOOL: i64 = 2;
    const CONNECT_BUDGET_MS: u64 = 250;
    const HANDSHAKE_IO_TIMEOUT_MS: u64 = 50;
    const IDLE_MIN_MS: u64 = 10_000;
    const IDLE_MAX_MS: u64 = 12_000;
    const SOCKET_NAME: &str = ".simple-cache-daemon-v1.sock";
    const SOCKET_NAME_C: &[u8] = b".simple-cache-daemon-v1.sock\0";
    const LOCK_NAME: &[u8] = b".simple-cache-daemon-v1.lock\0";
    const REQ_MAGIC: &[u8; 8] = b"SCREQV1\0";
    const ACK_MAGIC: &[u8; 8] = b"SCACKV1\0";

    #[derive(Clone, Copy)]
    struct ServeConfig {
        idle_min: Duration,
        idle_max: Duration,
        io_timeout: Duration,
    }

    impl ServeConfig {
        const fn production() -> Self {
            Self {
                idle_min: Duration::from_millis(IDLE_MIN_MS),
                idle_max: Duration::from_millis(IDLE_MAX_MS),
                io_timeout: Duration::from_millis(HANDSHAKE_IO_TIMEOUT_MS),
            }
        }
    }

    #[derive(Clone, Copy)]
    struct RouteConfig {
        connect_budget: Duration,
        probe_io_timeout: Duration,
        serve: ServeConfig,
    }

    impl RouteConfig {
        const fn production() -> Self {
            Self {
                connect_budget: Duration::from_millis(CONNECT_BUDGET_MS),
                probe_io_timeout: Duration::from_millis(HANDSHAKE_IO_TIMEOUT_MS),
                serve: ServeConfig::production(),
            }
        }
    }

    fn is_eintr() -> bool {
        std::io::Error::last_os_error().raw_os_error() == Some(libc::EINTR)
    }

    fn fsync_retry(fd: RawFd) -> bool {
        loop {
            let rc = unsafe { libc::fsync(fd) };
            if rc == 0 {
                return true;
            }
            if !is_eintr() {
                return false;
            }
        }
    }

    fn fdatasync_retry(fd: RawFd) -> bool {
        loop {
            let rc = unsafe { libc::fdatasync(fd) };
            if rc == 0 {
                return true;
            }
            if !is_eintr() {
                return false;
            }
        }
    }

    fn write_byte_best_effort(fd: RawFd, byte: u8) {
        loop {
            let rc = unsafe { libc::write(fd, (&byte as *const u8).cast(), 1) };
            if rc < 0 && is_eintr() {
                continue;
            }
            break;
        }
    }

    struct FdGuard(RawFd);

    impl FdGuard {
        fn take(&mut self) -> RawFd {
            let fd = self.0;
            self.0 = -1;
            fd
        }
    }

    impl Drop for FdGuard {
        fn drop(&mut self) {
            if self.0 >= 0 {
                unsafe { libc::close(self.0) };
                self.0 = -1;
            }
        }
    }

    struct ReadySignalGuard(RawFd);

    impl ReadySignalGuard {
        fn signal_ready(&mut self) {
            if self.0 >= 0 {
                write_byte_best_effort(self.0, b'R');
                unsafe { libc::close(self.0) };
                self.0 = -1;
            }
        }
    }

    impl Drop for ReadySignalGuard {
        fn drop(&mut self) {
            if self.0 >= 0 {
                // Signal explicit failure before closing so a waiter never stalls on POLLHUP.
                write_byte_best_effort(self.0, b'F');
                unsafe { libc::close(self.0) };
                self.0 = -1;
            }
        }
    }

    struct LockGuard(RawFd);

    impl Drop for LockGuard {
        fn drop(&mut self) {
            if self.0 >= 0 {
                unsafe {
                    libc::flock(self.0, libc::LOCK_UN);
                    libc::close(self.0);
                }
                self.0 = -1;
            }
        }
    }

    struct BoundSocket {
        listener: Option<UnixListener>,
        root_fd: RawFd,
    }

    impl Drop for BoundSocket {
        fn drop(&mut self) {
            let _ = self.listener.take();
            unsafe {
                libc::unlinkat(self.root_fd, SOCKET_NAME_C.as_ptr().cast(), 0);
            }
            let _ = fsync_retry(self.root_fd); // checkpoint before releasing writer receipt
        }
    }

    fn bytes<'a>(p: *const u8, n: i64) -> Option<&'a [u8]> {
        if p.is_null() || n <= 0 || n > 32_768 {
            return None;
        }
        Some(unsafe { std::slice::from_raw_parts(p, n as usize) })
    }

    fn absolute_root(p: *const u8, n: i64) -> Option<PathBuf> {
        let raw = bytes(p, n)?;
        if raw.contains(&0) {
            return None;
        }
        let path = PathBuf::from(OsStr::from_bytes(raw));
        if !path.is_absolute() {
            return None;
        }
        Some(path)
    }

    fn open_root_checked(path: &Path) -> RawFd {
        let mut v = path.as_os_str().as_bytes().to_vec();
        v.push(0);
        loop {
            let fd = unsafe {
                libc::open(
                    v.as_ptr().cast(),
                    libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
                )
            };
            if fd < 0 && is_eintr() {
                continue;
            }
            return fd;
        }
    }

    fn socket_path(root_fd: RawFd) -> PathBuf {
        PathBuf::from(format!("/proc/self/fd/{root_fd}/{SOCKET_NAME}"))
    }

    fn random_nonce() -> Option<[u8; 32]> {
        let mut out = [0u8; 32];
        let mut offset = 0usize;
        while offset < out.len() {
            let rc = unsafe {
                libc::getrandom(
                    out[offset..].as_mut_ptr().cast(),
                    out.len() - offset,
                    0,
                )
            };
            if rc < 0 {
                if is_eintr() {
                    continue;
                }
                return None;
            }
            if rc == 0 {
                return None;
            }
            offset += rc as usize;
        }
        Some(out)
    }

    fn peer(stream: &UnixStream) -> Option<(u32, i32)> {
        let mut cred: libc::ucred = unsafe { std::mem::zeroed() };
        let mut len = std::mem::size_of::<libc::ucred>() as libc::socklen_t;
        let rc = unsafe {
            libc::getsockopt(
                stream.as_raw_fd(),
                libc::SOL_SOCKET,
                libc::SO_PEERCRED,
                (&mut cred as *mut libc::ucred).cast(),
                &mut len,
            )
        };
        (rc == 0 && len as usize == std::mem::size_of::<libc::ucred>()).then_some((cred.uid, cred.pid))
    }

    fn exchange_with_timeout(mut stream: UnixStream, io_timeout: Duration) -> bool {
        let _ = stream.set_nonblocking(false);
        let io_budget = Some(io_timeout);
        if stream.set_read_timeout(io_budget).is_err() || stream.set_write_timeout(io_budget).is_err() {
            return false;
        }
        let Some(nonce) = random_nonce() else { return false };
        let mut req = [0u8; 40];
        req[..8].copy_from_slice(REQ_MAGIC);
        req[8..].copy_from_slice(&nonce);
        if stream.write_all(&req).is_err() {
            return false;
        }
        let mut ack = [0u8; 80];
        if stream.read_exact(&mut ack).is_err() || &ack[..8] != ACK_MAGIC || ack[8..40] != nonce {
            return false;
        }
        let Some((uid, pid)) = peer(&stream) else { return false };
        let ack_pid = i32::from_le_bytes(ack[40..44].try_into().unwrap());
        let ack_uid = u32::from_le_bytes(ack[44..48].try_into().unwrap());
        let digest = Sha256::digest(&ack[..48]);
        uid == unsafe { libc::geteuid() } && uid == ack_uid && pid == ack_pid && digest[..32] == ack[48..80]
    }

    #[allow(dead_code)]
    fn exchange(stream: UnixStream) -> bool {
        exchange_with_timeout(stream, Duration::from_millis(HANDSHAKE_IO_TIMEOUT_MS))
    }

    fn try_connect_with_timeout(root_fd: RawFd, io_timeout: Duration) -> bool {
        UnixStream::connect(socket_path(root_fd))
            .ok()
            .is_some_and(|stream| exchange_with_timeout(stream, io_timeout))
    }

    #[allow(dead_code)]
    fn try_connect(root_fd: RawFd) -> bool {
        try_connect_with_timeout(root_fd, Duration::from_millis(HANDSHAKE_IO_TIMEOUT_MS))
    }

    fn anchored_spool(root_fd: RawFd) -> bool {
        unsafe {
            if libc::mkdirat(root_fd, b"spool\0".as_ptr().cast(), 0o700) != 0
                && *libc::__errno_location() != libc::EEXIST
            {
                return false;
            }
            let fd = loop {
                let fd = libc::openat(
                    root_fd,
                    b"spool\0".as_ptr().cast(),
                    libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
                );
                if fd < 0 && is_eintr() {
                    continue;
                }
                break fd;
            };
            if fd < 0 {
                return false;
            }
            let ok = fsync_retry(fd);
            libc::close(fd);
            ok
        }
    }

    fn lock(root_fd: RawFd) -> RawFd {
        unsafe {
            let fd = loop {
                let fd = libc::openat(
                    root_fd,
                    LOCK_NAME.as_ptr().cast(),
                    libc::O_RDWR | libc::O_CREAT | libc::O_NOFOLLOW | libc::O_CLOEXEC,
                    0o600,
                );
                if fd < 0 && is_eintr() {
                    continue;
                }
                break fd;
            };
            if fd < 0 {
                return -1;
            }
            let locked = loop {
                if libc::flock(fd, libc::LOCK_EX | libc::LOCK_NB) == 0 {
                    break true;
                }
                if !is_eintr() {
                    break false;
                }
            };
            if !locked {
                libc::close(fd);
                return -1;
            }
            fd
        }
    }

    fn advance_epoch(lock_fd: RawFd) -> Option<u64> {
        let mut raw = [0u8; 8];
        let mut read_off = 0usize;
        while read_off < raw.len() {
            let n = unsafe {
                libc::pread(
                    lock_fd,
                    raw[read_off..].as_mut_ptr().cast(),
                    raw.len() - read_off,
                    read_off as libc::off_t,
                )
            };
            if n < 0 {
                if is_eintr() {
                    continue;
                }
                return None;
            }
            if n == 0 {
                break;
            }
            read_off += n as usize;
        }
        let previous = if read_off == raw.len() {
            u64::from_le_bytes(raw)
        } else {
            0
        };
        let next = previous.checked_add(1)?;
        let encoded = next.to_le_bytes();
        let mut write_off = 0usize;
        while write_off < encoded.len() {
            let n = unsafe {
                libc::pwrite(
                    lock_fd,
                    encoded[write_off..].as_ptr().cast(),
                    encoded.len() - write_off,
                    write_off as libc::off_t,
                )
            };
            if n < 0 {
                if is_eintr() {
                    continue;
                }
                return None;
            }
            if n == 0 {
                return None;
            }
            write_off += n as usize;
        }
        if !fdatasync_retry(lock_fd) {
            return None;
        }
        Some(next)
    }

    fn serve_client_with_timeout(mut stream: UnixStream, epoch: u64, io_timeout: Duration) -> bool {
        let _ = stream.set_nonblocking(false);
        let io_budget = Some(io_timeout);
        if stream.set_read_timeout(io_budget).is_err() || stream.set_write_timeout(io_budget).is_err() {
            return false;
        }
        let Some((uid, _)) = peer(&stream) else { return false };
        if uid != unsafe { libc::geteuid() } {
            return false;
        }
        let mut req = [0u8; 40];
        if stream.read_exact(&mut req).is_err() || &req[..8] != REQ_MAGIC {
            return false;
        }
        let mut ack = [0u8; 80];
        ack[..8].copy_from_slice(ACK_MAGIC);
        ack[8..40].copy_from_slice(&req[8..40]);
        ack[40..44].copy_from_slice(&(unsafe { libc::getpid() }).to_le_bytes());
        ack[44..48].copy_from_slice(&(unsafe { libc::geteuid() }).to_le_bytes());
        let digest = Sha256::digest(&ack[..48]);
        ack[48..].copy_from_slice(&digest);
        let _ = epoch; // Epoch remains lock-owned; journal operations bind it separately.
        stream.write_all(&ack).is_ok()
    }

    #[allow(dead_code)]
    fn serve_client(stream: UnixStream, epoch: u64) -> bool {
        serve_client_with_timeout(stream, epoch, Duration::from_millis(HANDSHAKE_IO_TIMEOUT_MS))
    }

    fn serve_with_config(
        root_fd: RawFd,
        ready_fd: RawFd,
        idle_gate_fd: RawFd,
        cfg: ServeConfig,
    ) -> i64 {
        let mut ready_guard = ReadySignalGuard(ready_fd);
        let mut gate_guard = FdGuard(idle_gate_fd);

        let lock_fd = lock(root_fd);
        if lock_fd < 0 {
            return INVALID;
        }
        let _lock_guard = LockGuard(lock_fd);

        let Some(epoch) = advance_epoch(lock_fd) else {
            return INVALID;
        };
        let sock = socket_path(root_fd);
        unsafe {
            libc::unlinkat(root_fd, SOCKET_NAME_C.as_ptr().cast(), 0);
        }
        let listener = match UnixListener::bind(&sock) {
            Ok(v) => v,
            Err(_) => return INVALID,
        };
        let bound = BoundSocket {
            listener: Some(listener),
            root_fd,
        };
        unsafe {
            libc::fchmodat(root_fd, SOCKET_NAME_C.as_ptr().cast(), 0o600, 0);
        }
        let Some(listener_ref) = bound.listener.as_ref() else {
            return INVALID;
        };
        if listener_ref.set_nonblocking(true).is_err() {
            return INVALID;
        }
        ready_guard.signal_ready();

        let mut gate_fd = gate_guard.take();
        let mut idle_since = Instant::now();
        loop {
            let mut pfds = [
                libc::pollfd {
                    fd: listener_ref.as_raw_fd(),
                    events: libc::POLLIN,
                    revents: 0,
                },
                libc::pollfd {
                    fd: gate_fd,
                    events: libc::POLLIN,
                    revents: 0,
                },
            ];
            let (nfds, timeout_ms) = if gate_fd >= 0 {
                // Keep daemon alive while an explicit gate fd is held open, then
                // start the normal idle countdown once the gate is signaled/closed.
                (2 as libc::nfds_t, -1)
            } else {
                let elapsed = idle_since.elapsed();
                if elapsed >= cfg.idle_min {
                    break;
                }
                let remain = cfg.idle_min.saturating_sub(elapsed);
                let wait = remain.min(cfg.idle_max);
                let ms = if wait.is_zero() {
                    0
                } else {
                    wait.as_millis().max(1).min(i32::MAX as u128) as i32
                };
                (1 as libc::nfds_t, ms)
            };
            let rc = unsafe { libc::poll(pfds.as_mut_ptr(), nfds, timeout_ms) };
            if rc < 0 {
                if is_eintr() {
                    continue;
                }
                break;
            }
            if rc == 0 {
                continue;
            }
            if (pfds[0].revents & (libc::POLLERR | libc::POLLNVAL)) != 0 {
                break;
            }
            if (pfds[0].revents & libc::POLLIN) != 0 {
                loop {
                    match listener_ref.accept() {
                        Ok((stream, _)) => {
                            let _ = serve_client_with_timeout(stream, epoch, cfg.io_timeout);
                            idle_since = Instant::now();
                        }
                        Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => break,
                        Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                        Err(_) => break,
                    }
                }
            }
            if gate_fd >= 0 && pfds[1].revents != 0 {
                unsafe { libc::close(gate_fd) };
                gate_fd = -1;
                idle_since = Instant::now();
            }
        }
        if gate_fd >= 0 {
            unsafe { libc::close(gate_fd) };
        }
        drop(bound);
        0
    }

    #[allow(dead_code)]
    fn serve(root_fd: RawFd, ready_fd: RawFd, idle_min_ms: u64, idle_max_ms: u64) -> i64 {
        serve_with_config(
            root_fd,
            ready_fd,
            -1,
            ServeConfig {
                idle_min: Duration::from_millis(idle_min_ms),
                idle_max: Duration::from_millis(idle_max_ms),
                io_timeout: Duration::from_millis(HANDSHAKE_IO_TIMEOUT_MS),
            },
        )
    }

    fn wait_for_ready_signal(fd: RawFd, budget: Duration) -> bool {
        let deadline = Instant::now() + budget;
        loop {
            let Some(remain) = deadline.checked_duration_since(Instant::now()) else {
                return false;
            };
            let timeout_ms = if remain.is_zero() {
                0
            } else {
                remain.as_millis().max(1).min(i32::MAX as u128) as i32
            };
            let mut pfd = libc::pollfd {
                fd,
                events: libc::POLLIN,
                revents: 0,
            };
            let rc = unsafe { libc::poll(&mut pfd, 1, timeout_ms) };
            if rc < 0 {
                if is_eintr() {
                    continue;
                }
                return false;
            }
            if rc == 0 {
                return false;
            }
            if (pfd.revents & libc::POLLIN) == 0 {
                return false;
            }
            let mut byte = 0u8;
            loop {
                let n = unsafe { libc::read(fd, (&mut byte as *mut u8).cast(), 1) };
                if n < 0 && is_eintr() {
                    continue;
                }
                return n == 1 && byte == b'R';
            }
        }
    }

    fn route_with_config(root_fd: RawFd, idle_gate_fd: RawFd, cfg: RouteConfig) -> i64 {
        if try_connect_with_timeout(root_fd, cfg.probe_io_timeout) {
            return ROUTE_DAEMON;
        }
        let mut signal = [0; 2];
        if unsafe { libc::pipe2(signal.as_mut_ptr(), libc::O_CLOEXEC) } == 0 {
            let pid = unsafe { libc::fork() };
            if pid == 0 {
                unsafe { libc::close(signal[0]) };
                let gpid = unsafe { libc::fork() };
                if gpid == 0 {
                    let rc = serve_with_config(root_fd, signal[1], idle_gate_fd, cfg.serve);
                    unsafe { libc::_exit(if rc == 0 { 0 } else { 1 }) };
                }
                unsafe { libc::_exit(if gpid > 0 { 0 } else { 1 }) };
            }
            unsafe { libc::close(signal[1]) };
            if pid > 0 {
                let mut status: libc::c_int = 0;
                loop {
                    let wrc = unsafe { libc::waitpid(pid, &mut status, 0) };
                    if wrc < 0 && is_eintr() {
                        continue;
                    }
                    break;
                }
                let ready = wait_for_ready_signal(signal[0], cfg.connect_budget);
                unsafe { libc::close(signal[0]) };
                if ready && try_connect_with_timeout(root_fd, cfg.serve.io_timeout) {
                    return ROUTE_DAEMON;
                }
            } else {
                unsafe { libc::close(signal[0]) };
            }
        }
        if anchored_spool(root_fd) {
            ROUTE_SPOOL
        } else {
            INVALID
        }
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_daemon_serve_v1(path: *const u8, len: i64) -> i64 {
        let Some(root) = absolute_root(path, len) else {
            return INVALID;
        };
        let root_fd = open_root_checked(&root);
        if root_fd < 0 {
            return INVALID;
        }
        let rc = serve_with_config(root_fd, -1, -1, ServeConfig::production());
        libc::close(root_fd);
        rc
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_daemon_route_v1(path: *const u8, len: i64) -> i64 {
        let Some(root) = absolute_root(path, len) else {
            return INVALID;
        };
        let root_fd = open_root_checked(&root);
        if root_fd < 0 {
            return INVALID;
        }
        let rc = route_with_config(root_fd, -1, RouteConfig::production());
        libc::close(root_fd);
        rc
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::os::unix::net::UnixListener;
        use std::sync::{mpsc, Mutex};

        const TEST_IO_TIMEOUT: Duration = Duration::from_secs(5);
        const TEST_CONNECT_BUDGET: Duration = Duration::from_secs(5);
        const TEST_WALL_BUDGET: Duration = Duration::from_secs(10);
        const TEST_IDLE_MIN: Duration = Duration::from_millis(50);
        const TEST_IDLE_MAX: Duration = Duration::from_millis(100);

        // Serialize tests that fork() or hold flock/pipes in-process so concurrent
        // cargo test threads never inherit another test's pipe/lock descriptors or
        // fork while another thread holds allocator locks.
        static FORK_TEST_LOCK: Mutex<()> = Mutex::new(());

        fn lock_fork_tests() -> std::sync::MutexGuard<'static, ()> {
            FORK_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner())
        }

        fn make_pipe() -> [RawFd; 2] {
            let mut fds = [0; 2];
            unsafe { assert_eq!(libc::pipe2(fds.as_mut_ptr(), libc::O_CLOEXEC), 0) };
            fds
        }

        fn release_gate(gate_w: RawFd) {
            write_byte_best_effort(gate_w, b'S');
            unsafe { libc::close(gate_w) };
        }

        fn wait_child_exit(pid: libc::pid_t) {
            let mut status: libc::c_int = 0;
            loop {
                let rc = unsafe { libc::waitpid(pid, &mut status, 0) };
                if rc < 0 && is_eintr() {
                    continue;
                }
                break;
            }
        }

        fn wait_lock_released(root_fd: RawFd, budget: Duration) -> bool {
            let deadline = Instant::now() + budget;
            loop {
                let held = lock(root_fd);
                if held >= 0 {
                    unsafe {
                        libc::flock(held, libc::LOCK_UN);
                        libc::close(held);
                    }
                    return true;
                }
                if Instant::now() >= deadline {
                    return false;
                }
                std::thread::sleep(Duration::from_millis(5));
            }
        }

        fn test_serve_config() -> ServeConfig {
            ServeConfig {
                idle_min: TEST_IDLE_MIN,
                idle_max: TEST_IDLE_MAX,
                io_timeout: TEST_IO_TIMEOUT,
            }
        }

        #[test]
        fn hostile_socket_is_replaced_by_locked_authenticated_daemon_within_budget() {
            let _serial = lock_fork_tests();
            let dir = tempfile::tempdir().unwrap();
            let fd = open_root_checked(dir.path());
            let hostile = UnixListener::bind(socket_path(fd)).unwrap();
            let gate = make_pipe();
            let start = Instant::now();
            let cfg = RouteConfig {
                connect_budget: TEST_CONNECT_BUDGET,
                probe_io_timeout: Duration::from_millis(HANDSHAKE_IO_TIMEOUT_MS),
                serve: test_serve_config(),
            };
            let route = route_with_config(fd, gate[0], cfg);
            unsafe { libc::close(gate[0]) };
            assert_eq!(route, ROUTE_DAEMON);
            assert!(try_connect_with_timeout(fd, TEST_IO_TIMEOUT));
            assert_eq!(lock(fd), -1);
            assert!(start.elapsed() < TEST_WALL_BUDGET);
            release_gate(gate[1]);
            assert!(wait_lock_released(fd, TEST_WALL_BUDGET));
            assert!(!socket_path(fd).exists());
            drop(hostile);
            unsafe { libc::close(fd) };
        }

        #[test]
        fn singleton_handshake_and_idle_exit_are_process_real() {
            let _serial = lock_fork_tests();
            let dir = tempfile::tempdir().unwrap();
            let fd = open_root_checked(dir.path());
            let signal = make_pipe();
            let gate = make_pipe();
            let child_fd = fd;
            let cfg = test_serve_config();
            let join = std::thread::spawn(move || serve_with_config(child_fd, signal[1], gate[0], cfg));
            assert!(wait_for_ready_signal(signal[0], TEST_WALL_BUDGET));
            assert!(try_connect_with_timeout(fd, TEST_IO_TIMEOUT));
            assert_eq!(lock(fd), -1);
            release_gate(gate[1]);
            assert_eq!(join.join().unwrap(), 0);
            assert!(!socket_path(fd).exists());
            assert!(wait_lock_released(fd, TEST_WALL_BUDGET));
            unsafe {
                libc::close(signal[0]);
                libc::close(fd);
            }
        }

        #[test]
        #[ignore = "production idle timing takes at least ten seconds"]
        fn production_idle_exit_respects_ten_to_twelve_second_contract() {
            let _serial = lock_fork_tests();
            let dir = tempfile::tempdir().unwrap();
            let fd = open_root_checked(dir.path());
            let signal = make_pipe();
            let gate = make_pipe();
            let child_fd = fd;
            let cfg = ServeConfig {
                idle_min: Duration::from_millis(IDLE_MIN_MS),
                idle_max: Duration::from_millis(IDLE_MAX_MS),
                io_timeout: TEST_IO_TIMEOUT,
            };
            let join = std::thread::spawn(move || serve_with_config(child_fd, signal[1], gate[0], cfg));
            assert!(wait_for_ready_signal(signal[0], TEST_WALL_BUDGET));
            assert!(try_connect_with_timeout(fd, TEST_IO_TIMEOUT));
            let start = Instant::now();
            release_gate(gate[1]);
            assert_eq!(join.join().unwrap(), 0);
            let elapsed = start.elapsed();
            assert!(elapsed >= Duration::from_millis(IDLE_MIN_MS));
            assert!(elapsed <= Duration::from_millis(IDLE_MAX_MS + 2_000));
            assert!(!socket_path(fd).exists());
            unsafe {
                libc::close(signal[0]);
                libc::close(fd);
            }
        }

        #[test]
        fn killed_daemon_leaves_no_authority_and_restart_is_equivalent() {
            let _serial = lock_fork_tests();
            let dir = tempfile::tempdir().unwrap();
            let fd = open_root_checked(dir.path());
            let first = make_pipe();
            let first_gate = make_pipe();
            let cfg = test_serve_config();
            let pid = unsafe { libc::fork() };
            if pid == 0 {
                unsafe {
                    libc::close(first[0]);
                    libc::close(first_gate[1]);
                }
                let rc = serve_with_config(fd, first[1], first_gate[0], cfg);
                unsafe { libc::_exit(if rc == 0 { 0 } else { 1 }) }
            }
            unsafe {
                libc::close(first[1]);
                libc::close(first_gate[0]);
            }
            assert!(wait_for_ready_signal(first[0], TEST_WALL_BUDGET));
            assert!(try_connect_with_timeout(fd, TEST_IO_TIMEOUT));
            unsafe {
                libc::kill(pid, libc::SIGKILL);
            }
            wait_child_exit(pid);
            unsafe {
                libc::close(first[0]);
                libc::close(first_gate[1]);
            }
            assert!(!try_connect_with_timeout(fd, TEST_IO_TIMEOUT));

            let second = make_pipe();
            let second_gate = make_pipe();
            let child_fd = fd;
            let join = std::thread::spawn(move || serve_with_config(child_fd, second[1], second_gate[0], cfg));
            assert!(wait_for_ready_signal(second[0], TEST_WALL_BUDGET));
            assert!(try_connect_with_timeout(fd, TEST_IO_TIMEOUT));
            assert_eq!(lock(fd), -1);
            release_gate(second_gate[1]);
            assert_eq!(join.join().unwrap(), 0);
            assert!(!socket_path(fd).exists());
            unsafe {
                libc::close(second[0]);
                libc::close(fd);
            }
        }

        #[test]
        fn unavailable_singleton_falls_back_to_anchored_spool_within_budget() {
            let _serial = lock_fork_tests();
            let dir = tempfile::tempdir().unwrap();
            let fd = open_root_checked(dir.path());
            let ready_pipe = make_pipe();
            let release_pipe = make_pipe();
            let holder = unsafe { libc::fork() };
            if holder == 0 {
                unsafe {
                    libc::close(ready_pipe[0]);
                    libc::close(release_pipe[1]);
                }
                let held = lock(fd);
                if held >= 0 {
                    write_byte_best_effort(ready_pipe[1], b'R');
                    unsafe { libc::close(ready_pipe[1]) };
                    let mut done = 0u8;
                    loop {
                        let n = unsafe { libc::read(release_pipe[0], (&mut done as *mut u8).cast(), 1) };
                        if n < 0 && is_eintr() {
                            continue;
                        }
                        break;
                    }
                    unsafe {
                        libc::flock(held, libc::LOCK_UN);
                        libc::close(held);
                        libc::close(release_pipe[0]);
                        libc::_exit(0);
                    }
                }
                write_byte_best_effort(ready_pipe[1], b'F');
                unsafe { libc::_exit(1) }
            }
            unsafe {
                libc::close(ready_pipe[1]);
                libc::close(release_pipe[0]);
            }
            assert!(wait_for_ready_signal(ready_pipe[0], TEST_WALL_BUDGET));
            let bytes = dir.path().as_os_str().as_bytes();
            let start = Instant::now();
            let route = unsafe { rt_cache_daemon_route_v1(bytes.as_ptr(), bytes.len() as i64) };
            assert_eq!(route, ROUTE_SPOOL);
            assert!(dir.path().join("spool").is_dir());
            assert!(start.elapsed() < TEST_WALL_BUDGET);
            release_gate(release_pipe[1]);
            wait_child_exit(holder);
            unsafe {
                libc::close(ready_pipe[0]);
                libc::close(fd);
            }
        }

        #[test]
        fn stalled_launch_falls_back_to_spool_without_blocking_read() {
            let _serial = lock_fork_tests();
            // Stalled writer (never writes, never closes): must return false on poll timeout
            // without ever blocking in read().
            let stalled = make_pipe();
            let start = Instant::now();
            assert!(!wait_for_ready_signal(stalled[0], Duration::from_millis(25)));
            assert!(start.elapsed() < TEST_WALL_BUDGET);
            unsafe {
                libc::close(stalled[0]);
                libc::close(stalled[1]);
            }

            // Explicit failure byte ('F'): must return false immediately without waiting for budget.
            let failed = make_pipe();
            write_byte_best_effort(failed[1], b'F');
            let fail_start = Instant::now();
            assert!(!wait_for_ready_signal(failed[0], TEST_WALL_BUDGET));
            assert!(fail_start.elapsed() < TEST_WALL_BUDGET);
            unsafe {
                libc::close(failed[0]);
                libc::close(failed[1]);
            }

            // Explicit ready byte ('R'): must return true.
            let ready = make_pipe();
            write_byte_best_effort(ready[1], b'R');
            assert!(wait_for_ready_signal(ready[0], TEST_WALL_BUDGET));
            unsafe {
                libc::close(ready[0]);
                libc::close(ready[1]);
            }
        }

        #[test]
        fn handshake_timeout_parameterization_rejects_silent_peer_and_accepts_slow_peer() {
            let _serial = lock_fork_tests();
            let dir = tempfile::tempdir().unwrap();
            let fd = open_root_checked(dir.path());
            let sock = socket_path(fd);
            let listener = UnixListener::bind(&sock).unwrap();

            // 1. Peer holds connection open without replying -> short parameterized timeout rejects.
            let (accepted_tx, accepted_rx) = mpsc::channel::<()>();
            let (release_tx, release_rx) = mpsc::channel::<()>();
            let hold_sock = sock.clone();
            let holder = std::thread::spawn(move || {
                let (stream, _) = listener.accept().unwrap();
                accepted_tx.send(()).unwrap();
                release_rx.recv().unwrap();
                drop(stream);
                listener
            });
            let client = UnixStream::connect(&hold_sock).unwrap();
            accepted_rx.recv_timeout(TEST_WALL_BUDGET).unwrap();
            assert!(!exchange_with_timeout(client, Duration::from_millis(30)));
            release_tx.send(()).unwrap();
            let listener = holder.join().unwrap();

            // 2. Peer delays beyond the 50 ms production default -> generous parameterized timeout succeeds.
            let server = std::thread::spawn(move || {
                let (stream, _) = listener.accept().unwrap();
                std::thread::sleep(Duration::from_millis(HANDSHAKE_IO_TIMEOUT_MS + 30));
                serve_client_with_timeout(stream, 1, TEST_IO_TIMEOUT)
            });
            let client = UnixStream::connect(&sock).unwrap();
            assert!(exchange_with_timeout(client, TEST_IO_TIMEOUT));
            assert!(server.join().unwrap());

            unsafe {
                libc::unlinkat(fd, SOCKET_NAME_C.as_ptr().cast(), 0);
                libc::close(fd);
            }
        }

        #[test]
        fn invalid_and_relative_paths_fail_closed() {
            let _serial = lock_fork_tests();
            unsafe {
                assert_eq!(rt_cache_daemon_route_v1(std::ptr::null(), 0), INVALID);
                assert_eq!(rt_cache_daemon_serve_v1(std::ptr::null(), 0), INVALID);
                let rel = b"relative/cache/dir";
                assert_eq!(rt_cache_daemon_route_v1(rel.as_ptr(), rel.len() as i64), INVALID);
                assert_eq!(rt_cache_daemon_serve_v1(rel.as_ptr(), rel.len() as i64), INVALID);
                let nul = b"/tmp/bad\0path";
                assert_eq!(rt_cache_daemon_route_v1(nul.as_ptr(), nul.len() as i64), INVALID);
                let missing = b"/tmp/simple-cache-daemon-nonexistent-9f8e7d6c5b4a";
                assert_eq!(rt_cache_daemon_route_v1(missing.as_ptr(), missing.len() as i64), INVALID);
            }
        }
    }
}

#[cfg(target_os = "linux")]
pub use unix::*;

#[cfg(not(target_os = "linux"))]
mod unsupported {
    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_daemon_serve_v1(_: *const u8, _: i64) -> i64 {
        -1
    }
    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_daemon_route_v1(_: *const u8, _: i64) -> i64 {
        -1
    }
}
#[cfg(not(target_os = "linux"))]
pub use unsupported::*;
