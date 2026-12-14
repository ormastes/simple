//! Opaque, descriptor-anchored cache filesystem authority (ABI version 1).
//!
//! Relative names are never treated as security receipts.  Successful reads
//! are authorized by an opened root descriptor and return only after fstat,
//! pread, and fstat have completed on the same object descriptor.

/// CAS kind directories the host authority may open.  Must equal the known
/// kind set of the Simple verified CAS registry
/// (`verified_cas_verifier_registry_canonical_v1` in
/// src/compiler/80.driver/cache/cas/verified_cas_kind_registry_v1.spl) and the
/// C twin `CACHE_CAS_KINDS` in src/runtime/runtime_cache_host_authority_v1.c;
/// `tests::cas_kind_table_matches_simple_registry_and_c_twin` pins all three.
/// The registry, not this table, decides whether a kind is available.
pub const CACHE_CAS_KINDS_V1: [&str; 13] = [
    "source_blob",
    "compile_snapshot",
    "public_summary",
    "file_ast",
    "semantic_read_set",
    "frozen_immutable",
    "generation_manifest",
    "worker_result",
    "forward_manifest",
    "diagnostic_manifest",
    "reverse_reference_shard",
    "portable_hir_object",
    "target_artifact",
];

#[cfg(unix)]
mod unix {
    use std::collections::HashMap;
    use std::ffi::CString;
    use std::os::fd::RawFd;
    use std::io::Read;
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::sync::{Mutex, OnceLock};

    const INVALID: i64 = -1;
    const GC_NAMESPACE_LOCK_NAME: &[u8] = b".simple-cache-gc-v2.lock\0";
    static NEXT_TEMP: AtomicU64 = AtomicU64::new(1);
    static HANDLES: OnceLock<Mutex<HashMap<i64, Entry>>> = OnceLock::new();
    static READER_ROOTS: OnceLock<Mutex<HashMap<(u64, u64), ReaderRootState>>> = OnceLock::new();
    #[cfg(test)]
    static READ_TEST_BARRIER: OnceLock<Mutex<Option<std::sync::Arc<std::sync::Barrier>>>> = OnceLock::new();

    #[derive(Debug)]
    enum Entry {
        Root(RawFd),
        Dir(RawFd),
        CasRoot(RawFd),
        CasKind(RawFd),
        CasShard1(RawFd),
        CasShard2(RawFd),
        Read(RawFd),
        /// A CAS leaf read capability that also owns its shard directory and
        /// leaf name, so quarantine can remove exactly this object.
        CasLeaf { fd: RawFd, parent_fd: RawFd, name: CString },
        Sealed { fd: RawFd, root_fd: RawFd },
        ReaderPin {
            root_fd: RawFd,
            namespace_lock_fd: RawFd,
            root_key: (u64, u64),
            epoch: i64,
            generation: i64,
            manifest: Vec<u8>,
            process: Vec<u8>,
            boot: Vec<u8>,
            namespace: Vec<u8>,
            expires: i64,
        },
        Temp {
            fd: RawFd,
            root_fd: RawFd,
            name: CString,
            cas_leaf: bool,
            sealed: bool,
        },
    }

    #[derive(Debug, Clone, Copy)]
    struct ReaderRootState {
        epoch: i64,
        generation: i64,
    }

    fn reader_roots() -> &'static Mutex<HashMap<(u64, u64), ReaderRootState>> {
        READER_ROOTS.get_or_init(|| Mutex::new(HashMap::new()))
    }

    unsafe fn input_bytes(ptr: *const u8, len: i64, maximum: i64) -> Option<Vec<u8>> {
        if ptr.is_null() || len <= 0 || len > maximum {
            return None;
        }
        Some(std::slice::from_raw_parts(ptr, len as usize).to_vec())
    }

    unsafe fn root_key(fd: RawFd) -> Option<(u64, u64)> {
        let mut stat: libc::stat = std::mem::zeroed();
        if libc::fstat(fd, &mut stat) != 0 {
            return None;
        }
        Some((stat.st_dev as u64, stat.st_ino as u64))
    }

    fn handles() -> &'static Mutex<HashMap<i64, Entry>> {
        HANDLES.get_or_init(|| Mutex::new(HashMap::new()))
    }

    fn insert(entry: Entry) -> i64 {
        let mut guard = handles().lock().expect("cache authority handle lock");
        loop {
            let mut bytes = [0u8; 8];
            if std::fs::File::open("/dev/urandom")
                .and_then(|mut f| f.read_exact(&mut bytes))
                .is_err()
            {
                return INVALID;
            }
            let handle = (i64::from_ne_bytes(bytes) & i64::MAX).max(1);
            if let std::collections::hash_map::Entry::Vacant(slot) = guard.entry(handle) {
                slot.insert(entry);
                return handle;
            }
        }
    }

    unsafe fn input(ptr: *const u8, len: i64) -> Option<CString> {
        if ptr.is_null() || len <= 0 || len > 32_768 {
            return None;
        }
        let bytes = std::slice::from_raw_parts(ptr, len as usize);
        if bytes.contains(&0) {
            return None;
        }
        CString::new(bytes).ok()
    }

    fn relative_name(name: &CString) -> bool {
        let b = name.as_bytes();
        !b.is_empty() && b[0] != b'/' && !b.split(|c| *c == b'/').any(|p| p.is_empty() || p == b"." || p == b"..")
    }

    fn lower_hex_component(name: &CString, length: usize) -> bool {
        let bytes = name.as_bytes();
        bytes.len() == length && bytes.iter().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(b))
    }

    fn cas_kind(name: &CString) -> bool {
        super::CACHE_CAS_KINDS_V1.iter().any(|kind| kind.as_bytes() == name.as_bytes())
    }

    unsafe fn open_dir_component(parent_fd: RawFd, name: &CString, create: i64) -> RawFd {
        if create != 0 && libc::mkdirat(parent_fd, name.as_ptr(), 0o700) != 0 && errno() != libc::EEXIST {
            return -1;
        }
        libc::openat(
            parent_fd,
            name.as_ptr(),
            libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
        )
    }

    fn dup_fd(fd: RawFd) -> RawFd {
        unsafe { libc::fcntl(fd, libc::F_DUPFD_CLOEXEC, 3) }
    }

    fn private_regular(fd: RawFd) -> bool {
        let mut stat: libc::stat = unsafe { std::mem::zeroed() };
        (unsafe { libc::fstat(fd, &mut stat) == 0 })
            && (stat.st_mode & libc::S_IFMT) == libc::S_IFREG
            && stat.st_nlink == 1
            && stat.st_uid == unsafe { libc::geteuid() }
    }

    /// Join the kernel-visible reader/GC namespace.  The shared flock is held
    /// for the complete reader-pin lifetime, so a different process cannot
    /// obtain a destructive GC window while this pin is live.  The v1 reader
    /// epoch remains process-local; v2 owns its separate durable epoch only
    /// after cooperative namespace authority is admitted.
    unsafe fn acquire_reader_namespace(root_fd: RawFd, expected_even: i64) -> RawFd {
        if expected_even < 0 || expected_even % 2 != 0 {
            return -1;
        }
        let lock_fd = libc::openat(
            root_fd,
            GC_NAMESPACE_LOCK_NAME.as_ptr().cast(),
            libc::O_RDWR | libc::O_CREAT | libc::O_NOFOLLOW | libc::O_CLOEXEC,
            0o600,
        );
        if lock_fd < 0 || !private_regular(lock_fd) {
            if lock_fd >= 0 {
                libc::close(lock_fd);
            }
            return -1;
        }
        if libc::flock(lock_fd, libc::LOCK_SH | libc::LOCK_NB) != 0 {
            libc::close(lock_fd);
            return -1;
        }
        lock_fd
    }

    /// Duplicate only a live root capability for another runtime authority
    /// provider.  The raw descriptor never crosses the Simple ABI.
    pub(crate) fn duplicate_root_fd(handle: i64) -> Option<RawFd> {
        let guard = handles().lock().ok()?;
        match guard.get(&handle) {
            Some(Entry::Root(fd)) => {
                let duplicated = dup_fd(*fd);
                (duplicated >= 0).then_some(duplicated)
            }
            _ => None,
        }
    }

    #[cfg(any(target_os = "linux", target_os = "android"))]
    fn stat_nsec_equal(a: &libc::stat, b: &libc::stat) -> bool {
        a.st_mtime_nsec == b.st_mtime_nsec && a.st_ctime_nsec == b.st_ctime_nsec
    }

    #[cfg(target_os = "freebsd")]
    fn stat_nsec_equal(a: &libc::stat, b: &libc::stat) -> bool {
        a.st_mtime_nsec == b.st_mtime_nsec && a.st_ctime_nsec == b.st_ctime_nsec
    }

    #[cfg(any(target_os = "macos", target_os = "ios"))]
    fn stat_nsec_equal(a: &libc::stat, b: &libc::stat) -> bool {
        a.st_mtime_nsec == b.st_mtime_nsec && a.st_ctime_nsec == b.st_ctime_nsec
    }

    #[cfg(any(target_os = "linux", target_os = "android"))]
    unsafe fn errno() -> i32 {
        *libc::__errno_location()
    }

    #[cfg(any(target_os = "freebsd", target_os = "macos", target_os = "ios"))]
    unsafe fn errno() -> i32 {
        *libc::__error()
    }

    fn open_beneath(root: RawFd, path: &CString, flags: i32, mode: libc::mode_t) -> RawFd {
        if !relative_name(path) {
            return -1;
        }
        let parts: Vec<&[u8]> = path.as_bytes().split(|c| *c == b'/').collect();
        let mut parent = dup_fd(root);
        if parent < 0 {
            return -1;
        }
        for part in &parts[..parts.len() - 1] {
            let component = CString::new(*part).expect("validated component");
            let next = unsafe {
                libc::openat(
                    parent,
                    component.as_ptr(),
                    libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
                )
            };
            unsafe { libc::close(parent) };
            if next < 0 {
                return -1;
            }
            parent = next;
        }
        let leaf = CString::new(parts[parts.len() - 1]).expect("validated leaf");
        let fd = unsafe {
            libc::openat(
                parent,
                leaf.as_ptr(),
                flags | libc::O_NOFOLLOW | libc::O_CLOEXEC,
                mode as libc::c_uint,
            )
        };
        unsafe { libc::close(parent) };
        fd
    }

    fn open_absolute_root(path: &CString) -> RawFd {
        let bytes = path.as_bytes();
        if bytes.first() != Some(&b'/') {
            return -1;
        }
        let mut fd = unsafe {
            libc::open(
                b"/\0".as_ptr().cast(),
                libc::O_RDONLY | libc::O_DIRECTORY | libc::O_CLOEXEC,
            )
        };
        if fd < 0 {
            return -1;
        }
        for part in bytes[1..].split(|c| *c == b'/') {
            if part.is_empty() || part == b"." || part == b".." {
                unsafe { libc::close(fd) };
                return -1;
            }
            let component = CString::new(part).expect("validated root component");
            let next = unsafe {
                libc::openat(
                    fd,
                    component.as_ptr(),
                    libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
                )
            };
            unsafe { libc::close(fd) };
            if next < 0 {
                return -1;
            }
            fd = next;
        }
        fd
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_host_open_root_v1(path: *const u8, len: i64) -> i64 {
        let Some(path) = input(path, len) else { return INVALID };
        let fd = open_absolute_root(&path);
        if fd < 0 {
            INVALID
        } else {
            insert(Entry::Root(fd))
        }
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_host_open_read_v1(root: i64, path: *const u8, len: i64) -> i64 {
        let Some(path) = input(path, len) else { return INVALID };
        let guard = handles().lock().expect("cache authority handle lock");
        let root_fd = match guard.get(&root) {
            Some(Entry::Root(fd)) | Some(Entry::Dir(fd)) => *fd,
            _ => return INVALID,
        };
        let fd = open_beneath(root_fd, &path, libc::O_RDONLY, 0);
        drop(guard);
        if fd < 0 {
            INVALID
        } else {
            insert(Entry::Read(fd))
        }
    }

    /// Derive a fixed child-directory capability without exposing its path.
    /// Root children are restricted to cache-owned namespaces; descendants are
    /// single canonical shard components.
    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_host_open_child_v1(parent: i64, name: *const u8, len: i64, create: i64) -> i64 {
        let Some(name) = input(name, len) else { return INVALID };
        if !relative_name(&name) || name.as_bytes().contains(&b'/') {
            return INVALID;
        }
        let guard = handles().lock().expect("cache authority handle lock");
        let parent_fd = match guard.get(&parent) {
            Some(Entry::Root(fd)) => {
                if !matches!(name.as_bytes(), b"db" | b"cas" | b"journal" | b"spool" | b"quarantine") {
                    return INVALID;
                }
                *fd
            }
            Some(Entry::Dir(fd)) => {
                if name.as_bytes().len() > 64 || !name.as_bytes().iter().all(|b| b.is_ascii_hexdigit() || *b == b'-') {
                    return INVALID;
                }
                *fd
            }
            _ => return INVALID,
        };
        if create != 0 && libc::mkdirat(parent_fd, name.as_ptr(), 0o700) != 0 && errno() != libc::EEXIST {
            return INVALID;
        }
        let fd = libc::openat(
            parent_fd,
            name.as_ptr(),
            libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
        );
        let is_cas_root = matches!(guard.get(&parent), Some(Entry::Root(_))) && name.as_bytes() == b"cas";
        drop(guard);
        if fd < 0 {
            INVALID
        } else if is_cas_root {
            insert(Entry::CasRoot(fd))
        } else {
            insert(Entry::Dir(fd))
        }
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_host_open_cas_kind_v1(
        parent: i64,
        name: *const u8,
        len: i64,
        create: i64,
    ) -> i64 {
        let Some(name) = input(name, len) else { return INVALID };
        if !cas_kind(&name) {
            return INVALID;
        }
        let guard = handles().lock().expect("cache authority handle lock");
        let parent_fd = match guard.get(&parent) {
            Some(Entry::CasRoot(fd)) => *fd,
            _ => return INVALID,
        };
        let fd = open_dir_component(parent_fd, &name, create);
        drop(guard);
        if fd < 0 {
            INVALID
        } else {
            insert(Entry::CasKind(fd))
        }
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_host_open_cas_shard_v1(
        parent: i64,
        name: *const u8,
        len: i64,
        level: i64,
        create: i64,
    ) -> i64 {
        let Some(name) = input(name, len) else { return INVALID };
        if !lower_hex_component(&name, 2) {
            return INVALID;
        }
        let guard = handles().lock().expect("cache authority handle lock");
        let parent_fd = match (level, guard.get(&parent)) {
            (1, Some(Entry::CasKind(fd))) | (2, Some(Entry::CasShard1(fd))) => *fd,
            _ => return INVALID,
        };
        let fd = open_dir_component(parent_fd, &name, create);
        drop(guard);
        if fd < 0 {
            INVALID
        } else if level == 1 {
            insert(Entry::CasShard1(fd))
        } else {
            insert(Entry::CasShard2(fd))
        }
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_host_open_cas_leaf_v1(parent: i64, name: *const u8, len: i64) -> i64 {
        let Some(name) = input(name, len) else { return INVALID };
        if !lower_hex_component(&name, 60) {
            return INVALID;
        }
        let guard = handles().lock().expect("cache authority handle lock");
        let parent_fd = match guard.get(&parent) {
            Some(Entry::CasShard2(fd)) => *fd,
            _ => return INVALID,
        };
        let fd = libc::openat(
            parent_fd,
            name.as_ptr(),
            libc::O_RDONLY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
        );
        if fd < 0 {
            return INVALID;
        }
        let leaf_parent = dup_fd(parent_fd);
        drop(guard);
        if leaf_parent < 0 {
            libc::close(fd);
            return INVALID;
        }
        insert(Entry::CasLeaf { fd, parent_fd: leaf_parent, name })
    }

    /// Mint an unforgeable process-local read capability.  The first pin fixes
    /// the root generation; later pins may advance, but never roll it back.
    /// Odd epochs are GC barriers and cannot mint pins.
    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_host_begin_reader_pin_v1(
        root: i64,
        epoch: i64,
        generation: i64,
        manifest: *const u8,
        manifest_len: i64,
        process: *const u8,
        process_len: i64,
        boot: *const u8,
        boot_len: i64,
        namespace: *const u8,
        namespace_len: i64,
        now: i64,
        ttl: i64,
    ) -> i64 {
        if epoch < 0 || epoch % 2 != 0 || generation < 0 || now < 0 || ttl <= 0 || ttl > 3_600_000 {
            return INVALID;
        }
        let (Some(manifest), Some(process), Some(boot), Some(namespace)) = (
            input_bytes(manifest, manifest_len, 256),
            input_bytes(process, process_len, 256),
            input_bytes(boot, boot_len, 256),
            input_bytes(namespace, namespace_len, 256),
        ) else {
            return INVALID;
        };
        let guard = handles().lock().expect("cache authority handle lock");
        let fd = match guard.get(&root) {
            Some(Entry::Root(fd)) => *fd,
            _ => return INVALID,
        };
        let Some(key) = root_key(fd) else { return INVALID };
        let owned = dup_fd(fd);
        drop(guard);
        if owned < 0 {
            return INVALID;
        }
        let namespace_lock_fd = acquire_reader_namespace(owned, epoch);
        if namespace_lock_fd < 0 {
            libc::close(owned);
            return INVALID;
        }
        let mut roots = reader_roots().lock().expect("cache reader root lock");
        let state = roots.entry(key).or_insert(ReaderRootState { epoch, generation });
        if state.epoch % 2 != 0 || epoch < state.epoch || generation < state.generation {
            libc::flock(namespace_lock_fd, libc::LOCK_UN);
            libc::close(namespace_lock_fd);
            libc::close(owned);
            return INVALID;
        }
        if epoch > state.epoch || generation > state.generation {
            *state = ReaderRootState { epoch, generation };
        }
        drop(roots);
        let Some(expires) = now.checked_add(ttl) else {
            libc::flock(namespace_lock_fd, libc::LOCK_UN);
            libc::close(namespace_lock_fd);
            libc::close(owned);
            return INVALID;
        };
        insert(Entry::ReaderPin {
            root_fd: owned,
            namespace_lock_fd,
            root_key: key,
            epoch,
            generation,
            manifest,
            process,
            boot,
            namespace,
            expires,
        })
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_host_validate_reader_pin_v1(
        pin: i64,
        epoch: i64,
        generation: i64,
        manifest: *const u8,
        manifest_len: i64,
        process: *const u8,
        process_len: i64,
        boot: *const u8,
        boot_len: i64,
        namespace: *const u8,
        namespace_len: i64,
        now: i64,
    ) -> i64 {
        let (Some(manifest), Some(process), Some(boot), Some(namespace)) = (
            input_bytes(manifest, manifest_len, 256),
            input_bytes(process, process_len, 256),
            input_bytes(boot, boot_len, 256),
            input_bytes(namespace, namespace_len, 256),
        ) else {
            return INVALID;
        };
        let guard = handles().lock().expect("cache authority handle lock");
        let Some(Entry::ReaderPin {
            root_key,
            epoch: pe,
            generation: pg,
            manifest: pm,
            process: pp,
            boot: pb,
            namespace: pn,
            expires,
            ..
        }) = guard.get(&pin)
        else {
            return INVALID;
        };
        let roots = reader_roots().lock().expect("cache reader root lock");
        let valid = now >= 0
            && now < *expires
            && *pe == epoch
            && *pg == generation
            && *pm == manifest
            && *pp == process
            && *pb == boot
            && *pn == namespace
            && roots
                .get(root_key)
                .is_some_and(|s| s.epoch == epoch && s.generation == generation && s.epoch % 2 == 0);
        if valid {
            1
        } else {
            INVALID
        }
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_host_renew_reader_pin_v1(pin: i64, now: i64, ttl: i64) -> i64 {
        if now < 0 || ttl <= 0 || ttl > 3_600_000 {
            return INVALID;
        }
        let mut guard = handles().lock().expect("cache authority handle lock");
        let Some(Entry::ReaderPin {
            root_key,
            epoch,
            generation,
            expires,
            ..
        }) = guard.get_mut(&pin)
        else {
            return INVALID;
        };
        if now >= *expires {
            return INVALID;
        }
        let roots = reader_roots().lock().expect("cache reader root lock");
        if !roots
            .get(root_key)
            .is_some_and(|s| s.epoch == *epoch && s.generation == *generation && s.epoch % 2 == 0)
        {
            return INVALID;
        }
        let Some(next) = now.checked_add(ttl) else {
            return INVALID;
        };
        *expires = next;
        next
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_host_release_reader_pin_v1(
        pin: i64,
        epoch: i64,
        generation: i64,
        manifest: *const u8,
        manifest_len: i64,
        process: *const u8,
        process_len: i64,
        boot: *const u8,
        boot_len: i64,
        namespace: *const u8,
        namespace_len: i64,
    ) -> i64 {
        let (Some(manifest), Some(process), Some(boot), Some(namespace)) = (
            input_bytes(manifest, manifest_len, 256),
            input_bytes(process, process_len, 256),
            input_bytes(boot, boot_len, 256),
            input_bytes(namespace, namespace_len, 256),
        ) else {
            return INVALID;
        };
        let mut guard = handles().lock().expect("cache authority handle lock");
        let matches = matches!(guard.get(&pin), Some(Entry::ReaderPin {
            epoch: pe, generation: pg, manifest: pm, process: pp, boot: pb,
            namespace: pn, ..
        }) if *pe == epoch && *pg == generation && *pm == manifest
            && *pp == process && *pb == boot && *pn == namespace);
        if !matches {
            return INVALID;
        }
        let Some(Entry::ReaderPin {
            root_fd,
            namespace_lock_fd,
            ..
        }) = guard.remove(&pin)
        else {
            return INVALID;
        };
        libc::flock(namespace_lock_fd, libc::LOCK_UN);
        libc::close(namespace_lock_fd);
        libc::close(root_fd) as i64
    }

    /// Open the complete CAS hierarchy while holding the root epoch lock.  GC
    /// can close admission (odd epoch) only before or after this operation;
    /// an already returned object descriptor remains valid through collection.
    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_host_open_pinned_cas_v1(
        pin: i64,
        kind: *const u8,
        kind_len: i64,
        digest: *const u8,
        digest_len: i64,
        now: i64,
    ) -> i64 {
        let (Some(kind), Some(digest)) = (input(kind, kind_len), input(digest, digest_len)) else {
            return INVALID;
        };
        if !cas_kind(&kind) || !lower_hex_component(&digest, 64) {
            return INVALID;
        }
        let guard = handles().lock().expect("cache authority handle lock");
        let Some(Entry::ReaderPin {
            root_fd,
            root_key,
            epoch,
            generation,
            expires,
            ..
        }) = guard.get(&pin)
        else {
            return INVALID;
        };
        if now < 0 || now >= *expires {
            return INVALID;
        }
        let roots = reader_roots().lock().expect("cache reader root lock");
        if !roots
            .get(root_key)
            .is_some_and(|s| s.epoch == *epoch && s.generation == *generation && s.epoch % 2 == 0)
        {
            return INVALID;
        }
        let cas = CString::new("cas").unwrap();
        let s1 = CString::new(&digest.as_bytes()[0..2]).unwrap();
        let s2 = CString::new(&digest.as_bytes()[2..4]).unwrap();
        let leaf = CString::new(&digest.as_bytes()[4..]).unwrap();
        let cas_fd = open_dir_component(*root_fd, &cas, 0);
        if cas_fd < 0 {
            return INVALID;
        }
        let kind_fd = open_dir_component(cas_fd, &kind, 0);
        libc::close(cas_fd);
        if kind_fd < 0 {
            return INVALID;
        }
        let s1_fd = open_dir_component(kind_fd, &s1, 0);
        libc::close(kind_fd);
        if s1_fd < 0 {
            return INVALID;
        }
        let s2_fd = open_dir_component(s1_fd, &s2, 0);
        libc::close(s1_fd);
        if s2_fd < 0 {
            return INVALID;
        }
        let fd = libc::openat(
            s2_fd,
            leaf.as_ptr(),
            libc::O_RDONLY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
        );
        drop(roots);
        drop(guard);
        if fd < 0 {
            libc::close(s2_fd);
            INVALID
        } else {
            insert(Entry::CasLeaf { fd, parent_fd: s2_fd, name: leaf })
        }
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_host_reader_gc_begin_v1(root: i64, expected_even: i64) -> i64 {
        if expected_even < 0 || expected_even % 2 != 0 {
            return INVALID;
        }
        let guard = handles().lock().expect("cache authority handle lock");
        let fd = match guard.get(&root) {
            Some(Entry::Root(fd)) => *fd,
            _ => return INVALID,
        };
        let Some(key) = root_key(fd) else { return INVALID };
        drop(guard);
        let mut roots = reader_roots().lock().expect("cache reader root lock");
        let Some(state) = roots.get_mut(&key) else {
            return INVALID;
        };
        if state.epoch != expected_even {
            return INVALID;
        }
        state.epoch += 1;
        state.epoch
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_host_reader_gc_end_v1(root: i64, expected_odd: i64, generation: i64) -> i64 {
        if expected_odd < 0 || expected_odd % 2 != 1 || generation < 0 {
            return INVALID;
        }
        let guard = handles().lock().expect("cache authority handle lock");
        let fd = match guard.get(&root) {
            Some(Entry::Root(fd)) => *fd,
            _ => return INVALID,
        };
        let Some(key) = root_key(fd) else { return INVALID };
        drop(guard);
        let mut roots = reader_roots().lock().expect("cache reader root lock");
        let Some(state) = roots.get_mut(&key) else {
            return INVALID;
        };
        if state.epoch != expected_odd || generation < state.generation {
            return INVALID;
        }
        state.epoch += 1;
        state.generation = generation;
        state.epoch
    }

    /// Reads exactly one complete bounded file. Returns its complete byte
    /// count, -1 on bounds/I/O failure, or -2 if its same-handle receipt
    /// changed. Partial/chunked reads are deliberately unsupported.
    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_host_size_v1(handle: i64, maximum: i64) -> i64 {
        if maximum < 0 || maximum > 512 * 1024 * 1024 {
            return INVALID;
        }
        let guard = handles().lock().expect("cache authority handle lock");
        let fd = match guard.get(&handle) {
            Some(Entry::Read(fd)) | Some(Entry::CasLeaf { fd, .. }) | Some(Entry::Sealed { fd, .. }) => *fd,
            _ => return INVALID,
        };
        let mut stat: libc::stat = std::mem::zeroed();
        if libc::fstat(fd, &mut stat) != 0
            || (stat.st_mode & libc::S_IFMT) != libc::S_IFREG
            || stat.st_size < 0
            || stat.st_size as i64 > maximum
        {
            INVALID
        } else {
            stat.st_size as i64
        }
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_host_pread_receipt_v1(handle: i64, offset: i64, out: *mut u8, cap: i64) -> i64 {
        if out.is_null() || offset != 0 || cap < 0 || cap > 512 * 1024 * 1024 {
            return INVALID;
        }
        let guard = handles().lock().expect("cache authority handle lock");
        let fd = match guard.get(&handle) {
            Some(Entry::Read(fd)) | Some(Entry::CasLeaf { fd, .. }) | Some(Entry::Sealed { fd, .. }) => *fd,
            _ => return INVALID,
        };
        let mut before: libc::stat = std::mem::zeroed();
        let mut after: libc::stat = std::mem::zeroed();
        if libc::fstat(fd, &mut before) != 0 || (before.st_mode & libc::S_IFMT) != libc::S_IFREG {
            return INVALID;
        }
        if before.st_size < 0 || before.st_size as i64 > cap {
            return INVALID;
        }
        let expected = before.st_size as usize;
        let mut count = 0usize;
        while count < expected {
            let read_len = (expected - count).min(4096);
            let read = libc::pread(fd, out.add(count).cast(), read_len, count as libc::off_t);
            if read <= 0 {
                return INVALID;
            }
            count += read as usize;
            #[cfg(test)]
            if count == read_len && count < expected {
                if let Some(barrier) = READ_TEST_BARRIER
                    .get_or_init(|| Mutex::new(None))
                    .lock()
                    .unwrap()
                    .clone()
                {
                    barrier.wait();
                    barrier.wait();
                }
            }
        }
        let mut verified = 0usize;
        let mut scratch = [0u8; 4096];
        while verified < expected {
            let want = (expected - verified).min(scratch.len());
            let read = libc::pread(fd, scratch.as_mut_ptr().cast(), want, verified as libc::off_t);
            if read != want as isize || std::slice::from_raw_parts(out.add(verified), want) != &scratch[..want] {
                return -2;
            }
            verified += want;
        }
        if libc::fstat(fd, &mut after) != 0 {
            return INVALID;
        }
        if before.st_dev != after.st_dev
            || before.st_ino != after.st_ino
            || before.st_size != after.st_size
            || before.st_mtime != after.st_mtime
            || before.st_ctime != after.st_ctime
            || !stat_nsec_equal(&before, &after)
        {
            -2
        } else {
            expected as i64
        }
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_host_secure_temp_v1(root: i64) -> i64 {
        let guard = handles().lock().expect("cache authority handle lock");
        let root_fd = match guard.get(&root) {
            Some(Entry::Root(fd)) | Some(Entry::Dir(fd)) | Some(Entry::CasShard2(fd)) => *fd,
            _ => return INVALID,
        };
        let cas_leaf = matches!(guard.get(&root), Some(Entry::CasShard2(_)));
        let owned_root = dup_fd(root_fd);
        drop(guard);
        if owned_root < 0 {
            return INVALID;
        }
        for _ in 0..128 {
            let serial = NEXT_TEMP.fetch_add(1, Ordering::Relaxed);
            let name = CString::new(format!(".simple-cache-tmp-{}-{serial}", libc::getpid())).expect("temp name");
            let fd = libc::openat(
                owned_root,
                name.as_ptr(),
                libc::O_RDWR | libc::O_CREAT | libc::O_EXCL | libc::O_NOFOLLOW | libc::O_CLOEXEC,
                0o600,
            );
            if fd >= 0 {
                return insert(Entry::Temp {
                    fd,
                    root_fd: owned_root,
                    name,
                    cas_leaf,
                    sealed: false,
                });
            }
            if errno() != libc::EEXIST {
                break;
            }
        }
        libc::close(owned_root);
        INVALID
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_host_write_temp_v1(handle: i64, offset: i64, data: *const u8, len: i64) -> i64 {
        if data.is_null() || offset < 0 || len < 0 || len > 64 * 1024 * 1024 {
            return INVALID;
        }
        let guard = handles().lock().expect("cache authority handle lock");
        let Some(Entry::Temp { fd, sealed: false, .. }) = guard.get(&handle) else {
            return INVALID;
        };
        libc::pwrite(*fd, data.cast(), len as usize, offset as libc::off_t) as i64
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_host_publish_noreplace_v1(handle: i64, dest: *const u8, len: i64) -> i64 {
        let Some(dest) = input(dest, len) else { return INVALID };
        if !relative_name(&dest) || dest.as_bytes().contains(&b'/') {
            return INVALID;
        }
        let mut guard = handles().lock().expect("cache authority handle lock");
        let Some(Entry::Temp {
            fd,
            root_fd,
            name,
            cas_leaf,
            ..
        }) = guard.get(&handle)
        else {
            return INVALID;
        };
        if *cas_leaf && !lower_hex_component(&dest, 60) {
            return INVALID;
        }
        if libc::fsync(*fd) != 0 || libc::fchmod(*fd, 0o444) != 0 {
            return INVALID;
        }
        #[cfg(target_os = "linux")]
        let rc = libc::syscall(
            libc::SYS_renameat2,
            *root_fd,
            name.as_ptr(),
            *root_fd,
            dest.as_ptr(),
            libc::RENAME_NOREPLACE,
        ) as i32;
        #[cfg(not(target_os = "linux"))]
        let rc = { libc::linkat(*root_fd, name.as_ptr(), *root_fd, dest.as_ptr(), 0) };
        if rc != 0 {
            return if errno() == libc::EEXIST { 0 } else { INVALID };
        }
        #[cfg(not(target_os = "linux"))]
        libc::unlinkat(*root_fd, name.as_ptr(), 0);
        libc::fsync(*root_fd);
        if let Some(Entry::Temp { fd, root_fd, .. }) = guard.remove(&handle) {
            libc::close(fd);
            libc::close(root_fd);
        }
        1
    }

    #[cfg(test)]
    std::thread_local! { static FAIL_SEALED_POST_FLUSH: std::cell::Cell<bool> = const { std::cell::Cell::new(false) }; }
    unsafe fn sealed_post_flush(fd: RawFd) -> bool {
        #[cfg(test)]
        if FAIL_SEALED_POST_FLUSH.with(|fail| fail.replace(false)) { return false; }
        libc::fsync(fd) == 0
    }

    /// Additive sealed writer authority. Success consumes TEMP and retains the
    /// exact original fd under a distinct token; no pathname reopen occurs.
    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_host_publish_retained_noreplace_v2(
        handle: i64, dest: *const u8, len: i64,
    ) -> i64 {
        let Some(dest) = input(dest, len) else { return INVALID };
        if !relative_name(&dest) || dest.as_bytes().contains(&b'/') { return INVALID; }
        let mut guard = handles().lock().expect("cache authority handle lock");
        let (fd, root_fd, name, cas_leaf) = match guard.get(&handle) {
            Some(Entry::Temp { fd, root_fd, name, cas_leaf, .. }) => (*fd, *root_fd, name.clone(), *cas_leaf),
            _ => return INVALID,
        };
        if cas_leaf && !lower_hex_component(&dest, 60) { return INVALID; }
        let mut original: libc::stat = std::mem::zeroed();
        if libc::fstat(fd, &mut original) != 0 || (original.st_mode & libc::S_IFMT) != libc::S_IFREG { return INVALID; }
        // Reserve while TEMP is live, so the replacement cannot equal it.
        let mut sealed_token = INVALID;
        for _ in 0..128 {
            let mut bytes = [0u8; 8];
            if std::fs::File::open("/dev/urandom")
                .and_then(|mut file| file.read_exact(&mut bytes)).is_err() { return INVALID; }
            let candidate = i64::from_ne_bytes(bytes) & i64::MAX;
            if candidate > 0 && !guard.contains_key(&candidate) { sealed_token = candidate; break; }
        }
        if sealed_token <= 0 || libc::fsync(fd) != 0 || libc::fchmod(fd, 0o444) != 0 {
            return INVALID;
        }
        if let Some(Entry::Temp { sealed, .. }) = guard.get_mut(&handle) { *sealed = true; }
        #[cfg(target_os = "linux")]
        let rc = libc::syscall(libc::SYS_renameat2, root_fd, name.as_ptr(),
            root_fd, dest.as_ptr(), libc::RENAME_NOREPLACE) as i32;
        #[cfg(not(target_os = "linux"))]
        let rc = libc::linkat(root_fd, name.as_ptr(), root_fd, dest.as_ptr(), 0);
        if rc != 0 { return if errno() == libc::EEXIST { 0 } else { INVALID }; }
        #[cfg(target_os = "linux")]
        let removed_temp = true;
        #[cfg(not(target_os = "linux"))]
        let removed_temp = libc::unlinkat(root_fd, name.as_ptr(), 0) == 0;
        // Errors after publication consume TEMP without granting authority.
        // A source-leaf swap must never grant the original fd authority for
        // different published bytes. This is not an atomic conditional rename
        // or a directory-lock/race-immunity claim; receipt admission still runs.
        let mut published: libc::stat = std::mem::zeroed();
        let durable = removed_temp && libc::fstatat(root_fd, dest.as_ptr(), &mut published, libc::AT_SYMLINK_NOFOLLOW) == 0
            && (published.st_mode & libc::S_IFMT) == libc::S_IFREG
            && original.st_dev == published.st_dev && original.st_ino == published.st_ino
            && sealed_post_flush(fd) && libc::fsync(root_fd) == 0;
        let Some(Entry::Temp { fd, root_fd, .. }) = guard.remove(&handle) else {
            unreachable!("TEMP held under registry lock")
        };
        if !durable {
            libc::close(fd); libc::close(root_fd); return INVALID;
        }
        guard.insert(sealed_token, Entry::Sealed { fd, root_fd });
        sealed_token
    }

    /// Descriptor-bound quarantine of a CAS leaf capability.
    ///
    /// The object must have been opened through `open_cas_leaf_v1` or
    /// `open_pinned_cas_v1`, which retain the shard directory descriptor and
    /// the leaf name; every step is `*at()` relative to held descriptors and
    /// never follows a symlink.  Sequence:
    ///   1. the CAS name must still name the held inode (dev/ino);
    ///   2. no-replace `linkat` of that name into the quarantine directory;
    ///   3. the quarantine name must name the held inode, then fsync it;
    ///   4. the CAS name is re-checked against the held inode and unlinked,
    ///      then the shard directory is fsynced.
    /// Returns 1 when the object was quarantined and removed, 0 when the
    /// quarantine name already existed (an earlier quarantine of the same
    /// digest) and the corrupt CAS name was still removed, -1 on any failure
    /// (including a failed removal).  A CAS name that no longer names the held
    /// inode is never unlinked.
    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_host_quarantine_v1(root: i64, object: i64, dest: *const u8, len: i64) -> i64 {
        let Some(dest) = input(dest, len) else { return INVALID };
        if !relative_name(&dest) || dest.as_bytes().contains(&b'/') {
            return INVALID;
        }
        let guard = handles().lock().expect("cache authority handle lock");
        let quarantine_fd = match guard.get(&root) {
            Some(Entry::Root(fd)) | Some(Entry::Dir(fd)) => *fd,
            _ => return INVALID,
        };
        let Some(Entry::CasLeaf { fd: object_fd, parent_fd, name }) = guard.get(&object) else {
            return INVALID;
        };
        let (object_fd, parent_fd) = (*object_fd, *parent_fd);
        let mut held: libc::stat = std::mem::zeroed();
        if libc::fstat(object_fd, &mut held) != 0 || (held.st_mode & libc::S_IFMT) != libc::S_IFREG {
            return INVALID;
        }
        let names_held = |dir: RawFd, entry: &CString| -> bool {
            let mut current: libc::stat = std::mem::zeroed();
            libc::fstatat(dir, entry.as_ptr(), &mut current, libc::AT_SYMLINK_NOFOLLOW) == 0
                && (current.st_mode & libc::S_IFMT) == libc::S_IFREG
                && current.st_dev == held.st_dev
                && current.st_ino == held.st_ino
        };
        if !names_held(parent_fd, name) {
            return INVALID;
        }
        let linked = libc::linkat(parent_fd, name.as_ptr(), quarantine_fd, dest.as_ptr(), 0) == 0;
        if !linked && errno() != libc::EEXIST {
            return INVALID;
        }
        if linked && (!names_held(quarantine_fd, &dest) || libc::fsync(quarantine_fd) != 0) {
            return INVALID;
        }
        if !names_held(parent_fd, name)
            || libc::unlinkat(parent_fd, name.as_ptr(), 0) != 0
            || libc::fsync(parent_fd) != 0
        {
            return INVALID;
        }
        if linked {
            1
        } else {
            0
        }
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_host_fsync_v1(handle: i64) -> i64 {
        let guard = handles().lock().expect("cache authority handle lock");
        let fd = match guard.get(&handle) {
            Some(Entry::Root(fd))
            | Some(Entry::Dir(fd))
            | Some(Entry::CasRoot(fd))
            | Some(Entry::CasKind(fd))
            | Some(Entry::CasShard1(fd))
            | Some(Entry::CasShard2(fd))
            | Some(Entry::Read(fd))
            | Some(Entry::CasLeaf { fd, .. })
            | Some(Entry::ReaderPin { root_fd: fd, .. })
            | Some(Entry::Temp { fd, .. })
            | Some(Entry::Sealed { fd, .. }) => *fd,
            None => return INVALID,
        };
        if libc::fsync(fd) == 0 {
            1
        } else {
            INVALID
        }
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_host_close_v1(handle: i64) -> i64 {
        let Some(entry) = handles().lock().expect("cache authority handle lock").remove(&handle) else {
            return INVALID;
        };
        match entry {
            Entry::Root(fd)
            | Entry::Dir(fd)
            | Entry::CasRoot(fd)
            | Entry::CasKind(fd)
            | Entry::CasShard1(fd)
            | Entry::CasShard2(fd)
            | Entry::Read(fd) => libc::close(fd) as i64,
            Entry::CasLeaf { fd, parent_fd, .. } => {
                libc::close(parent_fd);
                libc::close(fd) as i64
            }
            Entry::ReaderPin {
                root_fd,
                namespace_lock_fd,
                ..
            } => {
                libc::flock(namespace_lock_fd, libc::LOCK_UN);
                libc::close(namespace_lock_fd);
                libc::close(root_fd) as i64
            }
            Entry::Sealed { fd, root_fd } => {
                libc::close(root_fd);
                libc::close(fd) as i64
            }
            Entry::Temp { fd, root_fd, name, .. } => {
                libc::unlinkat(root_fd, name.as_ptr(), 0);
                libc::close(root_fd);
                libc::close(fd) as i64
            }
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::fs;
        use std::os::unix::fs::symlink;
        use std::sync::{Arc, Barrier};
        use std::thread;

        fn root(path: &std::path::Path) -> i64 {
            let bytes = path.as_os_str().as_encoded_bytes();
            unsafe { rt_cache_host_open_root_v1(bytes.as_ptr(), bytes.len() as i64) }
        }

        #[test]
        fn retained_seal_keeps_original_fd_and_rejects_mutation() {
            use std::os::unix::fs::MetadataExt;
            let dir = tempfile::tempdir().unwrap();
            let r = root(dir.path());
            unsafe {
                let t = rt_cache_host_secure_temp_v1(r);
                assert!(t > 0);
                assert_eq!(rt_cache_host_write_temp_v1(t, 0, b"original".as_ptr(), 8), 8);
                let fd = match handles().lock().unwrap().get(&t) { Some(Entry::Temp { fd, .. }) => *fd, _ => panic!() };
                let mut before: libc::stat = std::mem::zeroed();
                assert_eq!(libc::fstat(fd, &mut before), 0);
                let sealed = rt_cache_host_publish_retained_noreplace_v2(t, b"object".as_ptr(), 6);
                assert!(sealed > 0 && sealed != t);
                let retained = match handles().lock().unwrap().get(&sealed) { Some(Entry::Sealed { fd, .. }) => *fd, _ => panic!() };
                assert_eq!(retained, fd);
                assert_eq!(fs::metadata(dir.path().join("object")).unwrap().ino(), before.st_ino as u64);
                assert_eq!(rt_cache_host_write_temp_v1(t, 0, b"x".as_ptr(), 1), INVALID);
                assert_eq!(rt_cache_host_write_temp_v1(sealed, 0, b"x".as_ptr(), 1), INVALID);
                assert_eq!(rt_cache_host_close_v1(t), INVALID);
                assert_eq!(rt_cache_host_fsync_v1(sealed), 1);
                assert_eq!(rt_cache_host_fsync_v1(r), 1);
                assert_eq!(rt_cache_host_size_v1(sealed, 8), 8);
                assert_eq!(rt_cache_host_size_v1(sealed, 7), INVALID);
                let mut bytes = [0u8; 8];
                assert_eq!(rt_cache_host_pread_receipt_v1(sealed, 0, bytes.as_mut_ptr(), 8), 8);
                assert_eq!(&bytes, b"original");
                let other = rt_cache_host_secure_temp_v1(r);
                assert_eq!(rt_cache_host_write_temp_v1(other, 0, b"replacement".as_ptr(), 11), 11);
                assert_eq!(rt_cache_host_publish_retained_noreplace_v2(other, b"object".as_ptr(), 6), 0);
                assert_eq!(rt_cache_host_write_temp_v1(other, 0, b"x".as_ptr(), 1), INVALID);
                assert_eq!(fs::read(dir.path().join("object")).unwrap(), b"original");
                assert_eq!(rt_cache_host_close_v1(other), 0);
                assert_eq!(rt_cache_host_publish_retained_noreplace_v2(sealed, b"wrong".as_ptr(), 5), INVALID);
                assert_eq!(rt_cache_host_close_v1(sealed), 0);
                assert_eq!(rt_cache_host_close_v1(sealed), INVALID);
                assert_eq!(rt_cache_host_fsync_v1(sealed), INVALID);
                assert_eq!(rt_cache_host_close_v1(r), 0);
            }
        }

        #[test]
        fn retained_seal_source_swap_and_postflush_failure_grant_no_capability() {
            let dir = tempfile::tempdir().unwrap();
            let r = root(dir.path());
            unsafe {
                let t = rt_cache_host_secure_temp_v1(r);
                assert_eq!(rt_cache_host_write_temp_v1(t, 0, b"original".as_ptr(), 8), 8);
                let name = match handles().lock().unwrap().get(&t) { Some(Entry::Temp { name, .. }) => name.to_str().unwrap().to_owned(), _ => panic!() };
                fs::remove_file(dir.path().join(&name)).unwrap();
                fs::write(dir.path().join(&name), b"swapped").unwrap();
                assert_eq!(rt_cache_host_publish_retained_noreplace_v2(t, b"swapped-dest".as_ptr(), 12), INVALID);
                assert_eq!(rt_cache_host_close_v1(t), INVALID);
                assert_eq!(fs::read(dir.path().join("swapped-dest")).unwrap(), b"swapped");
                let t = rt_cache_host_secure_temp_v1(r);
                assert_eq!(rt_cache_host_write_temp_v1(t, 0, b"valid".as_ptr(), 5), 5);
                FAIL_SEALED_POST_FLUSH.with(|fail| fail.set(true));
                assert_eq!(rt_cache_host_publish_retained_noreplace_v2(t, b"flush-failed".as_ptr(), 12), INVALID);
                assert_eq!(rt_cache_host_close_v1(t), INVALID);
                assert_eq!(fs::read(dir.path().join("flush-failed")).unwrap(), b"valid");
                assert_eq!(rt_cache_host_close_v1(r), 0);
            }
        }

        #[test]
        fn hostile_ancestor_and_leaf_symlinks_are_rejected() {
            let dir = tempfile::tempdir().unwrap();
            fs::create_dir(dir.path().join("safe")).unwrap();
            fs::write(dir.path().join("safe/object"), b"good").unwrap();
            symlink("safe", dir.path().join("ancestor")).unwrap();
            symlink("object", dir.path().join("safe/leaf")).unwrap();
            symlink("safe", dir.path().join("root-link")).unwrap();
            let linked_root = dir.path().join("root-link");
            assert_eq!(root(&linked_root), INVALID);
            for alias in ["/", "/tmp/", "/tmp//cache", "/tmp/./cache", "/tmp/../cache"] {
                assert_eq!(root(std::path::Path::new(alias)), INVALID);
            }
            let r = root(dir.path());
            for name in [
                b"ancestor/object".as_slice(),
                b"safe/leaf".as_slice(),
                b"../escape".as_slice(),
            ] {
                assert_eq!(
                    unsafe { rt_cache_host_open_read_v1(r, name.as_ptr(), name.len() as i64) },
                    INVALID
                );
            }
            assert_eq!(unsafe { rt_cache_host_close_v1(r) }, 0);
        }

        #[test]
        fn child_capabilities_are_fixed_and_descriptor_anchored() {
            let dir = tempfile::tempdir().unwrap();
            fs::create_dir(dir.path().join("outside")).unwrap();
            symlink("outside", dir.path().join("spool")).unwrap();
            let r = root(dir.path());
            assert_eq!(
                unsafe { rt_cache_host_open_child_v1(r, b"spool".as_ptr(), 5, 1) },
                INVALID
            );
            assert_eq!(
                unsafe { rt_cache_host_open_child_v1(r, b"arbitrary".as_ptr(), 9, 1) },
                INVALID
            );
            fs::remove_file(dir.path().join("spool")).unwrap();
            let cas = unsafe { rt_cache_host_open_child_v1(r, b"cas".as_ptr(), 3, 1) };
            assert!(cas > 0);
            assert_eq!(
                unsafe { rt_cache_host_open_child_v1(cas, b"a9".as_ptr(), 2, 1) },
                INVALID
            );
            let kind = unsafe { rt_cache_host_open_cas_kind_v1(cas, b"source_blob".as_ptr(), 11, 1) };
            assert!(kind > 0);
            assert_eq!(
                unsafe { rt_cache_host_open_cas_kind_v1(cas, b"Source_Blob".as_ptr(), 11, 1) },
                INVALID
            );
            let shard = unsafe { rt_cache_host_open_cas_shard_v1(kind, b"a9".as_ptr(), 2, 1, 1) };
            assert!(shard > 0);
            assert_eq!(
                unsafe { rt_cache_host_open_cas_shard_v1(kind, b"A9".as_ptr(), 2, 1, 1) },
                INVALID
            );
            assert_eq!(
                unsafe { rt_cache_host_open_cas_shard_v1(kind, b"a90".as_ptr(), 3, 1, 1) },
                INVALID
            );
            let shard2 = unsafe { rt_cache_host_open_cas_shard_v1(shard, b"ff".as_ptr(), 2, 2, 1) };
            assert!(shard2 > 0);
            assert_eq!(
                unsafe { rt_cache_host_open_cas_leaf_v1(shard2, b"bad".as_ptr(), 3) },
                INVALID
            );
            unsafe {
                rt_cache_host_close_v1(shard2);
                rt_cache_host_close_v1(shard);
                rt_cache_host_close_v1(kind);
                rt_cache_host_close_v1(cas);
                rt_cache_host_close_v1(r);
            }
        }

        #[test]
        fn cas_leaf_publish_is_no_replace_and_symlink_safe() {
            let dir = tempfile::tempdir().unwrap();
            let r = root(dir.path());
            let cas = unsafe { rt_cache_host_open_child_v1(r, b"cas".as_ptr(), 3, 1) };
            let kind = unsafe { rt_cache_host_open_cas_kind_v1(cas, b"source_blob".as_ptr(), 11, 1) };
            let first = unsafe { rt_cache_host_open_cas_shard_v1(kind, b"aa".as_ptr(), 2, 1, 1) };
            let second = unsafe { rt_cache_host_open_cas_shard_v1(first, b"bb".as_ptr(), 2, 2, 1) };
            let leaf = b"0123456789abcdef0123456789abcdef0123456789abcdef0123456789ab";
            assert_eq!(leaf.len(), 60);
            let a = unsafe { rt_cache_host_secure_temp_v1(second) };
            let b = unsafe { rt_cache_host_secure_temp_v1(second) };
            assert_eq!(unsafe { rt_cache_host_write_temp_v1(a, 0, b"good".as_ptr(), 4) }, 4);
            assert_eq!(unsafe { rt_cache_host_write_temp_v1(b, 0, b"evil".as_ptr(), 4) }, 4);
            assert_eq!(
                unsafe { rt_cache_host_publish_noreplace_v1(a, leaf.as_ptr(), leaf.len() as i64) },
                1
            );
            assert_eq!(
                unsafe { rt_cache_host_publish_noreplace_v1(b, leaf.as_ptr(), leaf.len() as i64) },
                0
            );
            let object = unsafe { rt_cache_host_open_cas_leaf_v1(second, leaf.as_ptr(), leaf.len() as i64) };
            let mut out = [0u8; 4];
            assert_eq!(
                unsafe { rt_cache_host_pread_receipt_v1(object, 0, out.as_mut_ptr(), 4) },
                4
            );
            assert_eq!(&out, b"good");
            let linked = b"ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff";
            symlink(
                "/etc/passwd",
                dir.path()
                    .join("cas/source_blob/aa/bb/ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"),
            )
            .unwrap();
            assert_eq!(
                unsafe { rt_cache_host_open_cas_leaf_v1(second, linked.as_ptr(), linked.len() as i64) },
                INVALID
            );
            unsafe {
                rt_cache_host_close_v1(object);
                rt_cache_host_close_v1(b);
                rt_cache_host_close_v1(second);
                rt_cache_host_close_v1(first);
                rt_cache_host_close_v1(kind);
                rt_cache_host_close_v1(cas);
                rt_cache_host_close_v1(r);
            }
        }

        const QLEAF: &[u8; 60] = b"0123456789abcdef0123456789abcdef0123456789abcdef0123456789ab";
        const QDIGEST: &[u8] = b"aabb0123456789abcdef0123456789abcdef0123456789abcdef0123456789ab";

        /// Publishes `bytes` at cas/source_blob/aa/bb/QLEAF; returns (root, quarantine, shard2).
        fn quarantine_fixture(dir: &std::path::Path, bytes: &[u8]) -> (i64, i64, i64, Vec<i64>) {
            let r = root(dir);
            let cas = unsafe { rt_cache_host_open_child_v1(r, b"cas".as_ptr(), 3, 1) };
            let q = unsafe { rt_cache_host_open_child_v1(r, b"quarantine".as_ptr(), 10, 1) };
            let kind = unsafe { rt_cache_host_open_cas_kind_v1(cas, b"source_blob".as_ptr(), 11, 1) };
            let s1 = unsafe { rt_cache_host_open_cas_shard_v1(kind, b"aa".as_ptr(), 2, 1, 1) };
            let s2 = unsafe { rt_cache_host_open_cas_shard_v1(s1, b"bb".as_ptr(), 2, 2, 1) };
            assert!(r > 0 && cas > 0 && q > 0 && kind > 0 && s1 > 0 && s2 > 0);
            publish_leaf(s2, bytes);
            (r, q, s2, vec![s1, kind, cas])
        }

        fn publish_leaf(s2: i64, bytes: &[u8]) {
            let t = unsafe { rt_cache_host_secure_temp_v1(s2) };
            assert_eq!(unsafe { rt_cache_host_write_temp_v1(t, 0, bytes.as_ptr(), bytes.len() as i64) }, bytes.len() as i64);
            assert_eq!(unsafe { rt_cache_host_publish_noreplace_v1(t, QLEAF.as_ptr(), 60) }, 1);
        }

        fn close_all(handles: &[i64]) {
            for h in handles {
                unsafe { rt_cache_host_close_v1(*h) };
            }
        }

        #[test]
        fn quarantine_moves_corrupt_object_out_of_cas_and_allows_republish() {
            let dir = tempfile::tempdir().unwrap();
            let (r, q, s2, rest) = quarantine_fixture(dir.path(), b"corrupt");
            let cas_path = dir.path().join("cas/source_blob/aa/bb").join(std::str::from_utf8(QLEAF).unwrap());
            let q_path = dir.path().join("quarantine").join(std::str::from_utf8(QDIGEST).unwrap());
            let object = unsafe { rt_cache_host_open_cas_leaf_v1(s2, QLEAF.as_ptr(), 60) };
            assert!(object > 0);
            assert_eq!(unsafe { rt_cache_host_quarantine_v1(q, object, QDIGEST.as_ptr(), QDIGEST.len() as i64) }, 1);
            assert!(!cas_path.exists(), "quarantine must remove the CAS name");
            assert_eq!(fs::read(&q_path).unwrap(), b"corrupt");
            // The CAS name is free again, so the correct bytes can be republished.
            publish_leaf(s2, b"repaired");
            assert_eq!(fs::read(&cas_path).unwrap(), b"repaired");
            // A second quarantine of the same digest keeps the first evidence,
            // still removes the corrupt CAS name, and reports 0.
            let again = unsafe { rt_cache_host_open_cas_leaf_v1(s2, QLEAF.as_ptr(), 60) };
            assert_eq!(unsafe { rt_cache_host_quarantine_v1(q, again, QDIGEST.as_ptr(), QDIGEST.len() as i64) }, 0);
            assert!(!cas_path.exists());
            assert_eq!(fs::read(&q_path).unwrap(), b"corrupt");
            // A plain read capability has no CAS name and cannot be quarantined.
            let plain = unsafe { rt_cache_host_open_read_v1(q, QDIGEST.as_ptr(), QDIGEST.len() as i64) };
            assert!(plain > 0);
            let other = b"other";
            assert_eq!(unsafe { rt_cache_host_quarantine_v1(q, plain, other.as_ptr(), 5) }, INVALID);
            close_all(&[object, again, plain, s2]);
            close_all(&rest);
            close_all(&[q, r]);
        }

        #[test]
        fn quarantine_never_unlinks_a_substituted_cas_name() {
            let dir = tempfile::tempdir().unwrap();
            let (r, q, s2, rest) = quarantine_fixture(dir.path(), b"corrupt");
            let cas_path = dir.path().join("cas/source_blob/aa/bb").join(std::str::from_utf8(QLEAF).unwrap());
            let object = unsafe { rt_cache_host_open_cas_leaf_v1(s2, QLEAF.as_ptr(), 60) };
            assert!(object > 0);
            // Replace the CAS name with a different inode after the open.
            fs::remove_file(&cas_path).unwrap();
            fs::write(&cas_path, b"substituted").unwrap();
            assert_eq!(unsafe { rt_cache_host_quarantine_v1(q, object, QDIGEST.as_ptr(), QDIGEST.len() as i64) }, INVALID);
            assert_eq!(fs::read(&cas_path).unwrap(), b"substituted");
            assert!(!dir.path().join("quarantine").join(std::str::from_utf8(QDIGEST).unwrap()).exists());
            // A symlink at the CAS name is refused as well, and left in place.
            fs::remove_file(&cas_path).unwrap();
            symlink("/etc/passwd", &cas_path).unwrap();
            assert_eq!(unsafe { rt_cache_host_quarantine_v1(q, object, QDIGEST.as_ptr(), QDIGEST.len() as i64) }, INVALID);
            assert!(fs::symlink_metadata(&cas_path).unwrap().file_type().is_symlink());
            close_all(&[object, s2]);
            close_all(&rest);
            close_all(&[q, r]);
        }

        #[test]
        fn cas_kind_table_matches_simple_registry_and_c_twin() {
            let registry = include_str!("../../../compiler/80.driver/cache/cas/verified_cas_kind_registry_v1.spl");
            let start = registry
                .find("for kind in [")
                .expect("registry canonical kind loop");
            let end = start + registry[start..].find(']').expect("registry kind list end");
            let simple: Vec<&str> = registry[start + "for kind in [".len()..end]
                .split(',')
                .map(|k| k.trim().trim_matches('"'))
                .filter(|k| !k.is_empty())
                .collect();
            assert_eq!(simple, super::super::CACHE_CAS_KINDS_V1.to_vec(), "Simple registry vs Rust");
            let c = include_str!("../../../runtime/runtime_cache_host_authority_v1.c");
            let c_start = c.find("CACHE_CAS_KINDS[]").expect("C kind table");
            let c_body = &c[c_start..];
            let c_open = c_body.find('{').unwrap() + 1;
            let c_close = c_body.find('}').unwrap();
            let c_kinds: Vec<&str> = c_body[c_open..c_close]
                .split(',')
                .map(|k| k.trim().trim_matches('"'))
                .filter(|k| !k.is_empty())
                .collect();
            assert_eq!(c_kinds, super::super::CACHE_CAS_KINDS_V1.to_vec(), "C twin vs Rust");
            let dir = tempfile::tempdir().unwrap();
            let r = root(dir.path());
            let cas = unsafe { rt_cache_host_open_child_v1(r, b"cas".as_ptr(), 3, 1) };
            for kind in super::super::CACHE_CAS_KINDS_V1 {
                let h = unsafe { rt_cache_host_open_cas_kind_v1(cas, kind.as_ptr(), kind.len() as i64, 1) };
                assert!(h > 0, "kind {kind} must open");
                unsafe { rt_cache_host_close_v1(h) };
            }
            let unknown = b"native_object";
            assert_eq!(unsafe { rt_cache_host_open_cas_kind_v1(cas, unknown.as_ptr(), 13, 1) }, INVALID);
            close_all(&[cas, r]);
        }

        #[test]
        fn concurrent_publish_is_no_replace() {
            let dir = tempfile::tempdir().unwrap();
            let r = root(dir.path());
            let a = unsafe { rt_cache_host_secure_temp_v1(r) };
            let b = unsafe { rt_cache_host_secure_temp_v1(r) };
            let gate = Arc::new(Barrier::new(3));
            let mut joins = Vec::new();
            for h in [a, b] {
                let gate = gate.clone();
                joins.push(thread::spawn(move || {
                    gate.wait();
                    unsafe { rt_cache_host_publish_noreplace_v1(h, b"object".as_ptr(), 6) }
                }));
            }
            gate.wait();
            let results: Vec<i64> = joins.into_iter().map(|j| j.join().unwrap()).collect();
            assert_eq!(results.iter().filter(|v| **v == 1).count(), 1);
            assert_eq!(results.iter().filter(|v| **v == 0).count(), 1);
            unsafe {
                rt_cache_host_close_v1(r);
            }
        }

        #[test]
        fn same_size_same_second_multi_chunk_mutation_is_rejected() {
            let dir = tempfile::tempdir().unwrap();
            let object_path = dir.path().join("object");
            fs::write(&object_path, vec![b'a'; 8192]).unwrap();
            let r = root(dir.path());
            let object = unsafe { rt_cache_host_open_read_v1(r, b"object".as_ptr(), 6) };
            let barrier = Arc::new(Barrier::new(2));
            *READ_TEST_BARRIER.get_or_init(|| Mutex::new(None)).lock().unwrap() = Some(barrier.clone());
            let mut out = vec![0u8; 8192];
            let mutator = thread::spawn(move || {
                barrier.wait();
                let file = fs::OpenOptions::new().write(true).open(object_path).unwrap();
                use std::os::unix::fs::FileExt;
                file.write_all_at(&vec![b'b'; 4096], 0).unwrap();
                file.sync_all().unwrap();
                barrier.wait();
            });
            let result = unsafe { rt_cache_host_pread_receipt_v1(object, 0, out.as_mut_ptr(), out.len() as i64) };
            mutator.join().unwrap();
            *READ_TEST_BARRIER.get().unwrap().lock().unwrap() = None;
            assert_eq!(result, -2);
            unsafe {
                rt_cache_host_close_v1(object);
                rt_cache_host_close_v1(r);
            }
        }

        #[test]
        fn reader_pin_binds_generation_expiry_and_gc_barrier() {
            let dir = tempfile::tempdir().unwrap();
            fs::create_dir_all(dir.path().join("cas/source_blob/aa/bb")).unwrap();
            let digest = b"aabb0123456789abcdef0123456789abcdef0123456789abcdef0123456789ab";
            assert_eq!(digest.len(), 64);
            fs::write(
                dir.path()
                    .join("cas/source_blob/aa/bb/0123456789abcdef0123456789abcdef0123456789abcdef0123456789ab"),
                b"verified",
            )
            .unwrap();
            let r = root(dir.path());
            let pin = unsafe {
                rt_cache_host_begin_reader_pin_v1(
                    r,
                    8,
                    6,
                    b"manifest".as_ptr(),
                    8,
                    b"process".as_ptr(),
                    7,
                    b"boot".as_ptr(),
                    4,
                    b"namespace".as_ptr(),
                    9,
                    100,
                    10,
                )
            };
            assert!(pin > 0);
            assert_eq!(
                unsafe {
                    rt_cache_host_validate_reader_pin_v1(
                        pin,
                        8,
                        6,
                        b"manifest".as_ptr(),
                        8,
                        b"process".as_ptr(),
                        7,
                        b"boot".as_ptr(),
                        4,
                        b"namespace".as_ptr(),
                        9,
                        100,
                    )
                },
                1
            );
            assert_eq!(
                unsafe {
                    rt_cache_host_validate_reader_pin_v1(
                        pin + 1,
                        8,
                        6,
                        b"manifest".as_ptr(),
                        8,
                        b"process".as_ptr(),
                        7,
                        b"boot".as_ptr(),
                        4,
                        b"namespace".as_ptr(),
                        9,
                        100,
                    )
                },
                INVALID
            );
            assert_eq!(
                unsafe {
                    rt_cache_host_validate_reader_pin_v1(
                        pin,
                        8,
                        7,
                        b"manifest".as_ptr(),
                        8,
                        b"process".as_ptr(),
                        7,
                        b"boot".as_ptr(),
                        4,
                        b"namespace".as_ptr(),
                        9,
                        100,
                    )
                },
                INVALID
            );
            assert_eq!(
                unsafe {
                    rt_cache_host_validate_reader_pin_v1(
                        pin,
                        8,
                        6,
                        b"manifest".as_ptr(),
                        8,
                        b"process".as_ptr(),
                        7,
                        b"boot".as_ptr(),
                        4,
                        b"namespace".as_ptr(),
                        9,
                        110,
                    )
                },
                INVALID
            );

            let object =
                unsafe { rt_cache_host_open_pinned_cas_v1(pin, b"source_blob".as_ptr(), 11, digest.as_ptr(), 64, 105) };
            assert!(object > 0);
            assert_eq!(unsafe { rt_cache_host_reader_gc_begin_v1(r, 8) }, 9);
            assert_eq!(
                unsafe { rt_cache_host_open_pinned_cas_v1(pin, b"source_blob".as_ptr(), 11, digest.as_ptr(), 64, 105) },
                INVALID
            );
            let mut out = [0u8; 8];
            assert_eq!(
                unsafe { rt_cache_host_pread_receipt_v1(object, 0, out.as_mut_ptr(), out.len() as i64) },
                8
            );
            assert_eq!(&out, b"verified");
            assert_eq!(unsafe { rt_cache_host_reader_gc_end_v1(r, 9, 7) }, 10);
            assert_eq!(
                unsafe {
                    rt_cache_host_validate_reader_pin_v1(
                        pin,
                        8,
                        6,
                        b"manifest".as_ptr(),
                        8,
                        b"process".as_ptr(),
                        7,
                        b"boot".as_ptr(),
                        4,
                        b"namespace".as_ptr(),
                        9,
                        105,
                    )
                },
                INVALID
            );
            unsafe {
                rt_cache_host_close_v1(object);
                rt_cache_host_close_v1(pin);
            }
            let next_pin = unsafe {
                rt_cache_host_begin_reader_pin_v1(
                    r,
                    10,
                    7,
                    b"manifest".as_ptr(),
                    8,
                    b"process".as_ptr(),
                    7,
                    b"boot".as_ptr(),
                    4,
                    b"namespace".as_ptr(),
                    9,
                    120,
                    10,
                )
            };
            assert!(next_pin > 0);
            assert_eq!(
                unsafe {
                    rt_cache_host_release_reader_pin_v1(
                        next_pin,
                        10,
                        7,
                        b"manifest".as_ptr(),
                        8,
                        b"process".as_ptr(),
                        7,
                        b"boot".as_ptr(),
                        4,
                        b"namespace".as_ptr(),
                        9,
                    )
                },
                0
            );
            unsafe {
                rt_cache_host_close_v1(r);
            }
        }
    }
}

#[cfg(unix)]
pub use unix::*;

#[cfg(windows)]
mod win_authority {
    //! Windows file-authority subset — 1:1 port of the canonical C provider
    //! (src/runtime/runtime_cache_host_authority_v1.c, `#ifdef _WIN32`).
    //!
    //! Every capability retains its directory ancestry as opened handles
    //! without DELETE sharing.  Traversal uses CreateFileW with
    //! FILE_FLAG_OPEN_REPARSE_POINT and proves containment by comparing
    //! GetFinalPathNameByHandleW against the expected path; reparse points,
    //! UNC and device roots fail closed.  Reads exclude WRITE sharing and
    //! receipt volume/file-index/size/write-time on the same handle before and
    //! after the read.  Publication renames the temp handle itself with
    //! ReplaceIfExists=FALSE (no-replace).  Pathname-only emulation is never
    //! used.  The capabilities the C provider leaves unsupported on Windows
    //! (child/CAS/pins/GC/quarantine) stay fail-closed -1 here as well.
    //!
    //! Concurrency mirrors the C twin's documented locks (registry lock + one
    //! per-capability lock, order: capability then registry); handle I/O runs
    //! only under the per-capability lock.  Handles are owned by `State` and
    //! closed by its `Drop`, so every early return releases them.
    use std::collections::HashMap;
    use std::ffi::c_void;
    use std::sync::{Arc, Mutex, MutexGuard, OnceLock};
    use windows_sys::Win32::Foundation::{
        CloseHandle, DuplicateHandle, FreeLibrary, GetLastError, DUPLICATE_SAME_ACCESS, ERROR_ALREADY_EXISTS,
        ERROR_FILE_EXISTS, GENERIC_READ, GENERIC_WRITE, HANDLE, INVALID_HANDLE_VALUE,
    };
    use windows_sys::Win32::Storage::FileSystem::{
        CreateFileW, FlushFileBuffers, GetFileInformationByHandle, GetFileSizeEx, GetFileType,
        GetFinalPathNameByHandleW, ReadFile, SetFileInformationByHandle, SetFilePointerEx, WriteFile,
        BY_HANDLE_FILE_INFORMATION, CREATE_NEW, DELETE, FILE_ATTRIBUTE_DIRECTORY, FILE_ATTRIBUTE_NORMAL,
        FILE_ATTRIBUTE_READONLY, FILE_ATTRIBUTE_REPARSE_POINT, FILE_BASIC_INFO, FILE_BEGIN,
        FILE_DISPOSITION_INFO, FILE_FLAG_BACKUP_SEMANTICS, FILE_FLAG_OPEN_REPARSE_POINT,
        FILE_FLAG_WRITE_THROUGH, FILE_READ_ATTRIBUTES, FILE_RENAME_INFO, FILE_SHARE_READ, FILE_SHARE_WRITE,
        FILE_TYPE_DISK, FileBasicInfo, FileDispositionInfo, FileRenameInfo, OPEN_EXISTING,
    };
    use windows_sys::Win32::System::LibraryLoader::{GetProcAddress, LoadLibraryW};
    use windows_sys::Win32::System::Threading::GetCurrentProcess;

    const INVALID: i64 = -1;
    const CW_PATH: usize = 32760;
    const CW_DEPTH: usize = 256;
    const CW_LIMIT: i64 = 67_108_864;

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Kind {
        Root,
        Read,
        Temp,
        Sealed,
    }

    struct State {
        kind: Kind,
        /// Raw HANDLE values (stored as isize so the state is Send).
        handles: Vec<isize>,
        sealed: bool,
        closed: bool,
    }

    impl State {
        fn new(kind: Kind) -> State {
            State { kind, handles: Vec::new(), sealed: false, closed: false }
        }
        fn file(&self) -> Option<HANDLE> {
            self.handles.last().map(|h| *h as HANDLE)
        }
        fn close_handles(&mut self) {
            while let Some(h) = self.handles.pop() {
                unsafe { CloseHandle(h as HANDLE) };
            }
        }
        fn retire(&mut self) {
            self.closed = true;
            self.close_handles();
        }
    }

    impl Drop for State {
        fn drop(&mut self) {
            self.close_handles();
        }
    }

    struct Cap {
        state: Mutex<State>,
    }

    static CAPS: OnceLock<Mutex<HashMap<i64, Arc<Cap>>>> = OnceLock::new();

    fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
        m.lock().unwrap_or_else(|e| e.into_inner())
    }

    fn caps() -> MutexGuard<'static, HashMap<i64, Arc<Cap>>> {
        lock(CAPS.get_or_init(|| Mutex::new(HashMap::new())))
    }

    /// No unwinding may cross the C ABI: under `panic = "unwind"` (tests) an
    /// unexpected panic fails closed with -1; the shipped `panic = "abort"`
    /// profiles abort instead, never unwinding into C.
    fn guarded(f: impl FnOnce() -> i64) -> i64 {
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).unwrap_or(INVALID)
    }

    fn random(out: &mut [u8]) -> bool {
        let lib_name: Vec<u16> = "advapi32.dll".encode_utf16().chain(Some(0)).collect();
        let lib = unsafe { LoadLibraryW(lib_name.as_ptr()) };
        if lib.is_null() {
            return false;
        }
        let proc_addr = unsafe { GetProcAddress(lib, b"SystemFunction036\0".as_ptr()) };
        let good = match proc_addr {
            Some(f) => {
                let f: unsafe extern "system" fn(*mut c_void, u32) -> u8 = unsafe { std::mem::transmute(f) };
                unsafe { f(out.as_mut_ptr() as *mut c_void, out.len() as u32) != 0 }
            }
            None => false,
        };
        unsafe { FreeLibrary(lib) };
        good
    }

    fn random_token() -> Option<i64> {
        let mut b = [0u8; 8];
        if !random(&mut b) {
            return None;
        }
        Some((u64::from_ne_bytes(b) & i64::MAX as u64) as i64)
    }

    /// Registers a capability under a fresh random token; drops (closes) it on failure.
    fn admit(state: State) -> i64 {
        let cap = Arc::new(Cap { state: Mutex::new(state) });
        for _ in 0..128 {
            let Some(token) = random_token() else { break };
            if token == 0 {
                continue;
            }
            let mut map = caps();
            if map.contains_key(&token) {
                continue;
            }
            map.insert(token, cap);
            return token;
        }
        INVALID
    }

    fn find(token: i64) -> Option<Arc<Cap>> {
        caps().get(&token).cloned()
    }

    /// Removes `token` from the registry only if it still names `cap`.
    fn detach(token: i64, cap: &Arc<Cap>) {
        let mut map = caps();
        if map.get(&token).is_some_and(|c| Arc::ptr_eq(c, cap)) {
            map.remove(&token);
        }
    }

    fn clone_state(src: &State, kind: Kind) -> Option<State> {
        let mut c = State::new(kind);
        for h in &src.handles {
            let mut dup: HANDLE = std::ptr::null_mut();
            let ok = unsafe {
                DuplicateHandle(
                    GetCurrentProcess(),
                    *h as HANDLE,
                    GetCurrentProcess(),
                    &mut dup,
                    0,
                    0,
                    DUPLICATE_SAME_ACCESS,
                )
            };
            if ok == 0 {
                return None; // `c` drops and closes the duplicates made so far
            }
            c.handles.push(dup as isize);
        }
        Some(c)
    }

    unsafe fn widen(p: *const u8, n: i64) -> Option<Vec<u16>> {
        if p.is_null() || n <= 0 || n as usize > CW_PATH {
            return None;
        }
        let bytes = std::slice::from_raw_parts(p, n as usize);
        if bytes.contains(&0) {
            return None;
        }
        let s = std::str::from_utf8(bytes).ok()?;
        let w: Vec<u16> = s.encode_utf16().collect();
        if w.is_empty() || w.len() >= CW_PATH {
            return None;
        }
        Some(w)
    }

    fn ascii_upper(c: u16) -> u16 {
        if (b'a' as u16..=b'z' as u16).contains(&c) {
            c - 32
        } else {
            c
        }
    }

    fn starts_ci(p: &[u16], s: &str) -> bool {
        p.len() >= s.len() && s.bytes().zip(p).all(|(a, b)| ascii_upper(*b) == a as u16)
    }

    fn component(p: &[u16]) -> bool {
        let n = p.len();
        if n == 0 || n > 255 || p[n - 1] == b'.' as u16 || p[n - 1] == b' ' as u16 {
            return false;
        }
        const BAD: &[u8] = b"\\/:*?\"<>|";
        if p.iter().any(|&c| c < 32 || (c < 128 && BAD.contains(&(c as u8)))) {
            return false;
        }
        let base = p.iter().position(|&c| c == b'.' as u16).unwrap_or(n);
        if base == 3 && ["CON", "PRN", "AUX", "NUL"].iter().any(|d| starts_ci(p, d)) {
            return false;
        }
        if base == 4
            && (starts_ci(p, "COM") || starts_ci(p, "LPT"))
            && ((b'1' as u16..=b'9' as u16).contains(&p[3]) || matches!(p[3], 0xb9 | 0xb2 | 0xb3))
        {
            return false;
        }
        true
    }

    fn relative(p: &[u16], leaf: bool) -> bool {
        let parts: Vec<&[u16]> = p.split(|&c| c == b'/' as u16).collect();
        if leaf && parts.len() != 1 {
            return false;
        }
        parts.iter().all(|c| component(c))
    }

    fn final_path(h: HANDLE) -> Option<Vec<u16>> {
        let mut buf = vec![0u16; CW_PATH];
        // FILE_NAME_NORMALIZED | VOLUME_NAME_DOS == 0
        let n = unsafe { GetFinalPathNameByHandleW(h, buf.as_mut_ptr(), CW_PATH as u32, 0) } as usize;
        if n == 0 || n >= CW_PATH {
            return None;
        }
        buf.truncate(n);
        Some(buf)
    }

    fn append_path(parent: HANDLE, name: &[u16]) -> Option<Vec<u16>> {
        let mut path = final_path(parent)?;
        if path.len() + name.len() + 2 >= CW_PATH {
            return None;
        }
        if path.last() != Some(&(b'\\' as u16)) {
            path.push(b'\\' as u16);
        }
        path.extend_from_slice(name);
        Some(path)
    }

    fn eq_ci(a: &[u16], b: &[u16]) -> bool {
        a.len() == b.len() && a.iter().zip(b).all(|(x, y)| ascii_upper(*x) == ascii_upper(*y))
    }

    /// Opens `path` and appends it to the ancestry only if it is the exact,
    /// non-reparse, on-disk object of the expected type.  On a CreateFileW
    /// failure GetLastError is left untouched for the caller.
    fn checked_append(c: &mut State, path: &[u16], access: u32, sharing: u32, disposition: u32, directory: bool) -> bool {
        if c.handles.len() == CW_DEPTH {
            return false;
        }
        let z: Vec<u16> = path.iter().copied().chain(Some(0)).collect();
        let flags = FILE_FLAG_OPEN_REPARSE_POINT
            | FILE_FLAG_BACKUP_SEMANTICS
            | if disposition == CREATE_NEW { FILE_FLAG_WRITE_THROUGH } else { 0 };
        let h = unsafe {
            CreateFileW(z.as_ptr(), access, sharing, std::ptr::null(), disposition, flags, std::ptr::null_mut())
        };
        if h == INVALID_HANDLE_VALUE {
            return false;
        }
        let mut info: BY_HANDLE_FILE_INFORMATION = unsafe { std::mem::zeroed() };
        let good = unsafe { GetFileInformationByHandle(h, &mut info) } != 0
            && info.dwFileAttributes & FILE_ATTRIBUTE_REPARSE_POINT == 0
            && (info.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY != 0) == directory
            && unsafe { GetFileType(h) } == FILE_TYPE_DISK
            && final_path(h).is_some_and(|actual| eq_ci(path, &actual));
        if !good {
            unsafe { CloseHandle(h) };
            return false;
        }
        c.handles.push(h as isize);
        true
    }

    fn set_attributes(h: HANDLE, attributes: u32) -> bool {
        let mut basic: FILE_BASIC_INFO = unsafe { std::mem::zeroed() };
        basic.FileAttributes = attributes;
        unsafe {
            SetFileInformationByHandle(
                h,
                FileBasicInfo,
                &basic as *const _ as *const c_void,
                std::mem::size_of::<FILE_BASIC_INFO>() as u32,
            ) != 0
        }
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_host_open_root_v1(p: *const u8, n: i64) -> i64 {
        guarded(|| {
            let Some(mut w) = (unsafe { widen(p, n) }) else { return INVALID };
            for c in w.iter_mut() {
                if *c == b'/' as u16 {
                    *c = b'\\' as u16;
                }
            }
            let prefix: Vec<u16> = r"\\?\".encode_utf16().collect();
            let root: &[u16] = if w.starts_with(&prefix) { &w[4..] } else { &w[..] };
            let bs = b'\\' as u16;
            if root.len() < 3
                || !(root[0] < 128 && (root[0] as u8).is_ascii_alphabetic())
                || root[1] != b':' as u16
                || root[2] != bs
            {
                return INVALID;
            }
            if root.len() > 3 && root[root.len() - 1] == bs {
                return INVALID;
            }
            let mut c = State::new(Kind::Root);
            let mut path: Vec<u16> = format!(r"\\?\{}:\", root[0] as u8 as char).encode_utf16().collect();
            if !checked_append(&mut c, &path, FILE_READ_ATTRIBUTES, FILE_SHARE_READ | FILE_SHARE_WRITE, OPEN_EXISTING, true) {
                return INVALID;
            }
            if root.len() > 3 {
                for comp in root[3..].split(|&ch| ch == bs) {
                    if !component(comp) {
                        return INVALID;
                    }
                    let Some(parent) = c.file() else { return INVALID };
                    let Some(next) = append_path(parent, comp) else { return INVALID };
                    path = next;
                    if !checked_append(&mut c, &path, FILE_READ_ATTRIBUTES, FILE_SHARE_READ | FILE_SHARE_WRITE, OPEN_EXISTING, true) {
                        return INVALID;
                    }
                }
            }
            // Directory flush needs write access.  The retained ancestry denies
            // DELETE sharing, so this final-path reopen cannot swap objects;
            // denial leaves a read root whose sync honestly fails.
            if let Some(fin) = c.file().and_then(final_path) {
                let _ = checked_append(&mut c, &fin, GENERIC_READ | GENERIC_WRITE, FILE_SHARE_READ | FILE_SHARE_WRITE, OPEN_EXISTING, true);
            }
            admit(c)
        })
    }

    /// Clones the ancestry of a live ROOT capability (lock held only for the clone).
    fn clone_root(token: i64, kind: Kind) -> Option<State> {
        let cap = find(token)?;
        let st = lock(&cap.state);
        if st.closed || st.kind != Kind::Root {
            return None;
        }
        clone_state(&st, kind)
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_host_open_read_v1(root: i64, p: *const u8, n: i64) -> i64 {
        guarded(|| {
            let Some(w) = (unsafe { widen(p, n) }) else { return INVALID };
            if !relative(&w, false) {
                return INVALID;
            }
            let Some(mut c) = clone_root(root, Kind::Read) else { return INVALID };
            let parts: Vec<&[u16]> = w.split(|&ch| ch == b'/' as u16).collect();
            for (i, comp) in parts.iter().enumerate() {
                let directory = i + 1 < parts.len();
                let Some(parent) = c.file() else { return INVALID };
                let Some(path) = append_path(parent, comp) else { return INVALID };
                let (access, sharing) = if directory {
                    (FILE_READ_ATTRIBUTES, FILE_SHARE_READ | FILE_SHARE_WRITE)
                } else {
                    (GENERIC_READ, FILE_SHARE_READ)
                };
                if !checked_append(&mut c, &path, access, sharing, OPEN_EXISTING, directory) {
                    return INVALID;
                }
            }
            admit(c)
        })
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_host_size_v1(handle: i64, maximum: i64) -> i64 {
        guarded(|| {
            if !(0..=CW_LIMIT).contains(&maximum) {
                return INVALID;
            }
            let Some(cap) = find(handle) else { return INVALID };
            let st = lock(&cap.state);
            if st.closed || !matches!(st.kind, Kind::Read | Kind::Sealed) {
                return INVALID;
            }
            let Some(h) = st.file() else { return INVALID };
            let mut size = 0i64;
            if unsafe { GetFileSizeEx(h, &mut size) } == 0 || size < 0 || size > maximum {
                return INVALID;
            }
            size
        })
    }

    fn read_at(h: HANDLE, off: i64, out: &mut [u8]) -> bool {
        let mut got = 0u32;
        let ok = unsafe {
            SetFilePointerEx(h, off, std::ptr::null_mut(), FILE_BEGIN) != 0
                && ReadFile(h, out.as_mut_ptr(), out.len() as u32, &mut got, std::ptr::null_mut()) != 0
        };
        ok && got as usize == out.len()
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_host_pread_receipt_v1(handle: i64, offset: i64, out: *mut u8, cap: i64) -> i64 {
        guarded(|| {
            if out.is_null() || offset != 0 || !(0..=CW_LIMIT).contains(&cap) {
                return INVALID;
            }
            let Some(c) = find(handle) else { return INVALID };
            let st = lock(&c.state);
            if st.closed || !matches!(st.kind, Kind::Read | Kind::Sealed) {
                return INVALID;
            }
            let Some(h) = st.file() else { return INVALID };
            let mut a: BY_HANDLE_FILE_INFORMATION = unsafe { std::mem::zeroed() };
            let mut b: BY_HANDLE_FILE_INFORMATION = unsafe { std::mem::zeroed() };
            let mut size = 0i64;
            if unsafe { GetFileInformationByHandle(h, &mut a) } == 0
                || unsafe { GetFileSizeEx(h, &mut size) } == 0
                || size < 0
                || size > cap
            {
                return INVALID;
            }
            let want = size as usize;
            let out = unsafe { std::slice::from_raw_parts_mut(out, want) };
            if !read_at(h, 0, out) {
                return INVALID;
            }
            let mut verify = [0u8; 4096];
            let mut checked = 0usize;
            while checked < want {
                let n = (want - checked).min(verify.len());
                if !read_at(h, checked as i64, &mut verify[..n]) || out[checked..checked + n] != verify[..n] {
                    return -2;
                }
                checked += n;
            }
            if unsafe { GetFileInformationByHandle(h, &mut b) } == 0
                || a.dwVolumeSerialNumber != b.dwVolumeSerialNumber
                || a.nFileIndexHigh != b.nFileIndexHigh
                || a.nFileIndexLow != b.nFileIndexLow
                || a.nFileSizeHigh != b.nFileSizeHigh
                || a.nFileSizeLow != b.nFileSizeLow
                || a.ftLastWriteTime.dwLowDateTime != b.ftLastWriteTime.dwLowDateTime
                || a.ftLastWriteTime.dwHighDateTime != b.ftLastWriteTime.dwHighDateTime
            {
                return -2;
            }
            want as i64
        })
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_host_secure_temp_v1(root: i64) -> i64 {
        guarded(|| {
            let Some(mut c) = clone_root(root, Kind::Temp) else { return INVALID };
            for _ in 0..128 {
                let mut r = [0u8; 16];
                if !random(&mut r) {
                    break;
                }
                let hi = u64::from_ne_bytes([r[0], r[1], r[2], r[3], r[4], r[5], r[6], r[7]]);
                let lo = u64::from_ne_bytes([r[8], r[9], r[10], r[11], r[12], r[13], r[14], r[15]]);
                let name: Vec<u16> = format!(".simple-cache-tmp-{hi:016x}{lo:016x}").encode_utf16().collect();
                let Some(parent) = c.file() else { break };
                let Some(path) = append_path(parent, &name) else { break };
                if checked_append(&mut c, &path, GENERIC_READ | GENERIC_WRITE | DELETE, FILE_SHARE_READ, CREATE_NEW, false) {
                    return admit(c);
                }
                let err = unsafe { GetLastError() };
                if err != ERROR_FILE_EXISTS && err != ERROR_ALREADY_EXISTS {
                    break;
                }
            }
            INVALID
        })
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_host_write_temp_v1(handle: i64, offset: i64, data: *const u8, len: i64) -> i64 {
        guarded(|| {
            if data.is_null() || offset < 0 || len < 0 || offset > CW_LIMIT || len > CW_LIMIT - offset {
                return INVALID;
            }
            let Some(c) = find(handle) else { return INVALID };
            let st = lock(&c.state);
            if st.closed || st.kind != Kind::Temp || st.sealed {
                return INVALID;
            }
            let Some(h) = st.file() else { return INVALID };
            let mut written = 0u32;
            let ok = unsafe {
                SetFilePointerEx(h, offset, std::ptr::null_mut(), FILE_BEGIN) != 0
                    && WriteFile(h, data, len as u32, &mut written, std::ptr::null_mut()) != 0
            };
            if ok {
                written as i64
            } else {
                INVALID
            }
        })
    }

    fn publish(token: i64, p: *const u8, n: i64, retained: bool) -> i64 {
        let Some(name) = (unsafe { widen(p, n) }) else { return INVALID };
        if !relative(&name, true) {
            return INVALID;
        }
        let Some(cap) = find(token) else { return INVALID };
        let mut st = lock(&cap.state);
        if st.closed || st.kind != Kind::Temp || st.handles.len() < 2 {
            return INVALID;
        }
        let Some(file) = st.file() else { return INVALID };
        let dir = st.handles[st.handles.len() - 2] as HANDLE;
        if unsafe { FlushFileBuffers(file) } == 0 {
            return INVALID;
        }
        let Some(path) = append_path(dir, &name) else { return INVALID };
        // Prove a fresh token can be drawn before any side effect; failure
        // leaves the TEMP intact for its ordinary cleanup owner.
        if retained && random_token().is_none() {
            return INVALID;
        }
        if !set_attributes(file, FILE_ATTRIBUTE_READONLY) {
            return INVALID;
        }
        st.sealed = true;
        let bytes = path.len() * 2;
        let header = std::mem::offset_of!(FILE_RENAME_INFO, FileName);
        let total = (std::mem::size_of::<FILE_RENAME_INFO>()).max(header + bytes + 2);
        let mut buf = vec![0u64; total.div_ceil(8)];
        let info = buf.as_mut_ptr() as *mut FILE_RENAME_INFO;
        unsafe {
            (*info).Anonymous.ReplaceIfExists = 0;
            (*info).RootDirectory = std::ptr::null_mut();
            (*info).FileNameLength = bytes as u32;
            std::ptr::copy_nonoverlapping(path.as_ptr(), (info as *mut u8).add(header) as *mut u16, path.len());
        }
        let good = unsafe {
            SetFileInformationByHandle(file, FileRenameInfo, info as *const c_void, (total) as u32) != 0
        };
        if !good {
            let err = unsafe { GetLastError() };
            return if err == ERROR_ALREADY_EXISTS || err == ERROR_FILE_EXISTS { 0 } else { INVALID };
        }
        // Flush the renamed file before reporting success; errors after the
        // rename remain errors, never fake success.
        let flushed = unsafe { FlushFileBuffers(file) } != 0;
        if flushed && retained {
            // Same original writer handle, no path reopen and no write surface:
            // re-key the capability as SEALED; the old TEMP token dies.
            // Candidates are drawn outside the registry lock (as in the C
            // twin); the lock is held only to test and swap.
            for _ in 0..128 {
                let Some(candidate) = random_token() else { break };
                if candidate == 0 {
                    continue;
                }
                let mut map = caps();
                if map.contains_key(&candidate) {
                    continue;
                }
                // A concurrent close may already have unlinked the TEMP token;
                // then the capability is being retired and must not be re-keyed.
                if !map.get(&token).is_some_and(|c| Arc::ptr_eq(c, &cap)) {
                    drop(map);
                    st.retire();
                    return INVALID;
                }
                map.remove(&token);
                map.insert(candidate, cap.clone());
                st.kind = Kind::Sealed;
                return candidate;
            }
            st.retire();
            detach(token, &cap);
            return INVALID;
        }
        st.retire();
        drop(st);
        detach(token, &cap);
        if flushed {
            1
        } else {
            INVALID
        }
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_host_publish_noreplace_v1(handle: i64, dest: *const u8, len: i64) -> i64 {
        guarded(|| publish(handle, dest, len, false))
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_host_publish_retained_noreplace_v2(handle: i64, dest: *const u8, len: i64) -> i64 {
        guarded(|| publish(handle, dest, len, true))
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_host_fsync_v1(handle: i64) -> i64 {
        guarded(|| {
            let Some(c) = find(handle) else { return INVALID };
            let st = lock(&c.state);
            // Read capabilities never hold write access, so they cannot flush:
            // report Unsupported rather than fake durability.
            if st.closed || st.kind == Kind::Read {
                return INVALID;
            }
            match st.file() {
                Some(h) if unsafe { FlushFileBuffers(h) } != 0 => 1,
                _ => INVALID,
            }
        })
    }

    #[no_mangle]
    pub unsafe extern "C" fn rt_cache_host_close_v1(handle: i64) -> i64 {
        guarded(|| {
            let Some(cap) = caps().remove(&handle) else { return INVALID };
            let mut st = lock(&cap.state);
            if st.closed {
                return INVALID;
            }
            let mut result = 0;
            if st.kind == Kind::Temp {
                let deleted = st.file().is_some_and(|h| {
                    let disposition = FILE_DISPOSITION_INFO { DeleteFile: 1 };
                    set_attributes(h, FILE_ATTRIBUTE_NORMAL)
                        && unsafe {
                            SetFileInformationByHandle(
                                h,
                                FileDispositionInfo,
                                &disposition as *const _ as *const c_void,
                                std::mem::size_of::<FILE_DISPOSITION_INFO>() as u32,
                            )
                        } != 0
                });
                if !deleted {
                    result = INVALID;
                }
            }
            st.retire();
            result
        })
    }

    const UNSUPPORTED: i64 = -1;

    macro_rules! unsupported {
        ($name:ident($($arg:ident: $ty:ty),*)) => {
            #[no_mangle]
            pub unsafe extern "C" fn $name($($arg: $ty),*) -> i64 {
                $(let _ = $arg;)*
                UNSUPPORTED
            }
        };
    }

    // Same set the C twin leaves UNSUPPORTED on Windows.
    unsupported!(rt_cache_host_open_child_v1(parent: i64, name: *const u8, len: i64, create: i64));
    unsupported!(rt_cache_host_open_cas_kind_v1(parent: i64, name: *const u8, len: i64, create: i64));
    unsupported!(rt_cache_host_open_cas_shard_v1(parent: i64, name: *const u8, len: i64, level: i64, create: i64));
    unsupported!(rt_cache_host_open_cas_leaf_v1(parent: i64, name: *const u8, len: i64));
    unsupported!(rt_cache_host_begin_reader_pin_v1(root:i64,epoch:i64,generation:i64,manifest:*const u8,manifest_len:i64,process:*const u8,process_len:i64,boot:*const u8,boot_len:i64,namespace:*const u8,namespace_len:i64,now:i64,ttl:i64));
    unsupported!(rt_cache_host_validate_reader_pin_v1(pin:i64,epoch:i64,generation:i64,manifest:*const u8,manifest_len:i64,process:*const u8,process_len:i64,boot:*const u8,boot_len:i64,namespace:*const u8,namespace_len:i64,now:i64));
    unsupported!(rt_cache_host_renew_reader_pin_v1(pin:i64,now:i64,ttl:i64));
    unsupported!(rt_cache_host_release_reader_pin_v1(pin:i64,epoch:i64,generation:i64,manifest:*const u8,manifest_len:i64,process:*const u8,process_len:i64,boot:*const u8,boot_len:i64,namespace:*const u8,namespace_len:i64));
    unsupported!(rt_cache_host_open_pinned_cas_v1(pin:i64,kind:*const u8,kind_len:i64,digest:*const u8,digest_len:i64,now:i64));
    unsupported!(rt_cache_host_reader_gc_begin_v1(root:i64,expected_even:i64));
    unsupported!(rt_cache_host_reader_gc_end_v1(root:i64,expected_odd:i64,generation:i64));
    unsupported!(rt_cache_host_quarantine_v1(root: i64, object: i64, dest: *const u8, len: i64));
}

#[cfg(windows)]
pub use win_authority::*;

// ---------------------------------------------------------------------------
// V3 namespace ABI — fail-closed Rust twins.
//
// The C provider (src/runtime/runtime_cache_host_authority_v1.c:41-54)
// deliberately reports Unsupported (-3) on POSIX and Windows alike, applied
// unconditionally (not inside its `#ifdef _WIN32` split), because it has no
// admitted descriptor registry, durable recovery barrier, or complete
// roots/readers/leases/pins inventory yet. These Rust twins mirror that
// exactly: same names, same signatures, same -3 sentinel, unconditional on
// every target — so no cfg(unix)/cfg(windows) split here either.
const NAMESPACE_V3_UNSUPPORTED: i64 = -3;

/// Contract: C twin `rt_cache_host_namespace_available_v3` at
/// src/runtime/runtime_cache_host_authority_v1.c:41. Sentinel: -3
/// (Unsupported) on every target; no admitted Rust provider yet.
#[no_mangle]
pub unsafe extern "C" fn rt_cache_host_namespace_available_v3() -> i64 {
    NAMESPACE_V3_UNSUPPORTED
}

/// Contract: C twin `rt_cache_host_namespace_open_v3` at
/// src/runtime/runtime_cache_host_authority_v1.c:42. Sentinel: -3.
#[no_mangle]
pub unsafe extern "C" fn rt_cache_host_namespace_open_v3(
    _r: i64,
    _l: i64,
    _p: i64,
    _ready: i64,
    _n: *const u8,
    _nl: i64,
    _we: i64,
    _mr: i64,
    _mrd: i64,
    _mlr: i64,
    _mso: i64,
    _mpb: i64,
    _mc: i64,
) -> i64 {
    NAMESPACE_V3_UNSUPPORTED
}

/// Contract: C twin `rt_cache_host_namespace_begin_v3` at
/// src/runtime/runtime_cache_host_authority_v1.c:43. Sentinel: -3.
#[no_mangle]
pub unsafe extern "C" fn rt_cache_host_namespace_begin_v3(
    _ns: i64,
    _mode: i64,
    _head: *const u8,
    _head_len: i64,
    _pin: i64,
) -> i64 {
    NAMESPACE_V3_UNSUPPORTED
}

/// Contract: C twin `rt_cache_host_namespace_sync_object_v3` at
/// src/runtime/runtime_cache_host_authority_v1.c:44. Sentinel: -3.
#[no_mangle]
pub unsafe extern "C" fn rt_cache_host_namespace_sync_object_v3(
    _scope: i64,
    _object: i64,
    _kind: *const u8,
    _kind_len: i64,
    _schema: i64,
    _digest: *const u8,
    _digest_len: i64,
    _size: i64,
) -> i64 {
    NAMESPACE_V3_UNSUPPORTED
}

/// Contract: C twin `rt_cache_host_namespace_commit_selected_v3` at
/// src/runtime/runtime_cache_host_authority_v1.c:45. Sentinel: -3.
#[no_mangle]
pub unsafe extern "C" fn rt_cache_host_namespace_commit_selected_v3(
    _scope: i64,
    _head: *const u8,
    _head_len: i64,
    _append: *const u8,
    _append_len: i64,
    _objects: *const i64,
    _object_count: i64,
) -> i64 {
    NAMESPACE_V3_UNSUPPORTED
}

/// Contract: C twin `rt_cache_host_namespace_recovery_capture_v3` at
/// src/runtime/runtime_cache_host_authority_v1.c:46. Sentinel: -3.
#[no_mangle]
pub unsafe extern "C" fn rt_cache_host_namespace_recovery_capture_v3(_scope: i64) -> i64 {
    NAMESPACE_V3_UNSUPPORTED
}

/// Contract: C twin `rt_cache_host_namespace_recovery_read_v3` at
/// src/runtime/runtime_cache_host_authority_v1.c:47. Sentinel: -3.
#[no_mangle]
pub unsafe extern "C" fn rt_cache_host_namespace_recovery_read_v3(
    _recovery: i64,
    _part: i64,
    _offset: i64,
    _out: *mut u8,
    _cap: i64,
) -> i64 {
    NAMESPACE_V3_UNSUPPORTED
}

/// Contract: C twin `rt_cache_host_namespace_resolve_operation_v3` at
/// src/runtime/runtime_cache_host_authority_v1.c:48. Sentinel: -3.
#[no_mangle]
pub unsafe extern "C" fn rt_cache_host_namespace_resolve_operation_v3(
    _recovery: i64,
    _writer: i64,
    _operation: *const u8,
    _operation_len: i64,
    _generation: i64,
    _manifest: *const u8,
    _manifest_len: i64,
) -> i64 {
    NAMESPACE_V3_UNSUPPORTED
}

/// Contract: C twin `rt_cache_host_namespace_gc_roots_page_v3` at
/// src/runtime/runtime_cache_host_authority_v1.c:49. Sentinel: -3.
#[no_mangle]
pub unsafe extern "C" fn rt_cache_host_namespace_gc_roots_page_v3(
    _scope: i64,
    _cursor: i64,
    _out: *mut u8,
    _cap: i64,
) -> i64 {
    NAMESPACE_V3_UNSUPPORTED
}

/// Contract: C twin `rt_cache_host_namespace_gc_open_candidate_v3` at
/// src/runtime/runtime_cache_host_authority_v1.c:50. Sentinel: -3.
#[no_mangle]
pub unsafe extern "C" fn rt_cache_host_namespace_gc_open_candidate_v3(
    _scope: i64,
    _kind: *const u8,
    _kind_len: i64,
    _schema: i64,
    _digest: *const u8,
    _digest_len: i64,
) -> i64 {
    NAMESPACE_V3_UNSUPPORTED
}

/// Contract: C twin `rt_cache_host_namespace_gc_unlink_candidate_v3` at
/// src/runtime/runtime_cache_host_authority_v1.c:51. Sentinel: -3.
#[no_mangle]
pub unsafe extern "C" fn rt_cache_host_namespace_gc_unlink_candidate_v3(
    _scope: i64,
    _candidate: i64,
) -> i64 {
    NAMESPACE_V3_UNSUPPORTED
}

/// Contract: C twin `rt_cache_host_namespace_finish_v3` at
/// src/runtime/runtime_cache_host_authority_v1.c:52. Sentinel: -3.
#[no_mangle]
pub unsafe extern "C" fn rt_cache_host_namespace_finish_v3(_scope: i64) -> i64 {
    NAMESPACE_V3_UNSUPPORTED
}

/// Contract: C twin `rt_cache_host_namespace_abort_v3` at
/// src/runtime/runtime_cache_host_authority_v1.c:53. Sentinel: -3.
#[no_mangle]
pub unsafe extern "C" fn rt_cache_host_namespace_abort_v3(_scope: i64) -> i64 {
    NAMESPACE_V3_UNSUPPORTED
}

/// Contract: C twin `rt_cache_host_namespace_close_v3` at
/// src/runtime/runtime_cache_host_authority_v1.c:54. Sentinel: -3.
#[no_mangle]
pub unsafe extern "C" fn rt_cache_host_namespace_close_v3(_ns: i64) -> i64 {
    NAMESPACE_V3_UNSUPPORTED
}

#[cfg(test)]
mod dual_lane_twin_sentinels {
    //! `cargo test --lib -p simple-runtime dual_lane_twin_sentinels`.
    //! Asserts every namespace-v3 fail-closed twin returns the exact
    //! sentinel its C counterpart returns
    //! (src/runtime/runtime_cache_host_authority_v1.c:41-54).
    use super::*;

    #[test]
    fn namespace_v3_twins_return_unsupported() {
        unsafe {
            assert_eq!(rt_cache_host_namespace_available_v3(), -3);
            assert_eq!(
                rt_cache_host_namespace_open_v3(
                    0,
                    0,
                    0,
                    0,
                    std::ptr::null(),
                    0,
                    0,
                    0,
                    0,
                    0,
                    0,
                    0,
                    0
                ),
                -3
            );
            assert_eq!(
                rt_cache_host_namespace_begin_v3(0, 0, std::ptr::null(), 0, 0),
                -3
            );
            assert_eq!(
                rt_cache_host_namespace_sync_object_v3(
                    0,
                    0,
                    std::ptr::null(),
                    0,
                    0,
                    std::ptr::null(),
                    0,
                    0
                ),
                -3
            );
            assert_eq!(
                rt_cache_host_namespace_commit_selected_v3(
                    0,
                    std::ptr::null(),
                    0,
                    std::ptr::null(),
                    0,
                    std::ptr::null(),
                    0
                ),
                -3
            );
            assert_eq!(rt_cache_host_namespace_recovery_capture_v3(0), -3);
            assert_eq!(
                rt_cache_host_namespace_recovery_read_v3(0, 0, 0, std::ptr::null_mut(), 0),
                -3
            );
            assert_eq!(
                rt_cache_host_namespace_resolve_operation_v3(
                    0,
                    0,
                    std::ptr::null(),
                    0,
                    0,
                    std::ptr::null(),
                    0
                ),
                -3
            );
            assert_eq!(
                rt_cache_host_namespace_gc_roots_page_v3(0, 0, std::ptr::null_mut(), 0),
                -3
            );
            assert_eq!(
                rt_cache_host_namespace_gc_open_candidate_v3(
                    0,
                    std::ptr::null(),
                    0,
                    0,
                    std::ptr::null(),
                    0
                ),
                -3
            );
            assert_eq!(rt_cache_host_namespace_gc_unlink_candidate_v3(0, 0), -3);
            assert_eq!(rt_cache_host_namespace_finish_v3(0), -3);
            assert_eq!(rt_cache_host_namespace_abort_v3(0), -3);
            assert_eq!(rt_cache_host_namespace_close_v3(0), -3);
        }
    }
}

#[cfg(all(test, windows))]
mod windows_authority_tests {
    //! `cargo test -p simple-runtime --lib windows_authority_tests`.
    //! Port of src/runtime/test/rt_cache_host_windows_v1_selfcheck.c and
    //! rt_cache_host_windows_sealed_v2_selfcheck.c against the Rust provider.
    use super::*;
    use std::fs;
    use std::os::windows::fs::MetadataExt;

    const FILE_ATTRIBUTE_READONLY: u32 = 1;

    struct Fixture {
        base: String,
        root: String,
        levels: Vec<String>,
    }

    fn fixture(tag: &str) -> Fixture {
        let temp = std::env::temp_dir();
        let temp = temp.to_string_lossy().trim_end_matches('\\').to_string();
        let nonce = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let base = format!(r"\\?\{}\simple-authority-rs-{}-{}-{}", temp, tag, std::process::id(), nonce);
        fs::create_dir(&base).expect("base");
        let mut root = base.clone();
        let mut levels = Vec::new();
        for i in 0..4 {
            root = format!(
                "{}\\unicode-\u{03bb}-\u{d55c}-012345678901234567890123456789012345678901234567890123456789-{}",
                root, i
            );
            fs::create_dir(&root).expect("level");
            levels.push(root.clone());
        }
        assert!(root.encode_utf16().count() > 260);
        Fixture { base, root, levels }
    }

    fn cleanup(fx: &Fixture) {
        for level in fx.levels.iter().rev() {
            fs::remove_dir(level).expect("remove level");
        }
        fs::remove_dir(&fx.base).expect("remove base");
    }

    fn remove_fixture(path: &str) {
        let mut perm = fs::metadata(path).expect("meta").permissions();
        #[allow(clippy::permissions_set_readonly_false)]
        perm.set_readonly(false);
        fs::set_permissions(path, perm).expect("perm");
        fs::remove_file(path).expect("remove");
    }

    fn open_root(path: &str) -> i64 {
        unsafe { rt_cache_host_open_root_v1(path.as_ptr(), path.len() as i64) }
    }
    fn open_read(root: i64, path: &str) -> i64 {
        unsafe { rt_cache_host_open_read_v1(root, path.as_ptr(), path.len() as i64) }
    }
    fn publish(temp: i64, name: &str) -> i64 {
        unsafe { rt_cache_host_publish_noreplace_v1(temp, name.as_ptr(), name.len() as i64) }
    }
    fn publish_v2(temp: i64, name: &[u8]) -> i64 {
        unsafe { rt_cache_host_publish_retained_noreplace_v2(temp, name.as_ptr(), name.len() as i64) }
    }
    fn write(temp: i64, off: i64, data: &[u8]) -> i64 {
        unsafe { rt_cache_host_write_temp_v1(temp, off, data.as_ptr(), data.len() as i64) }
    }
    fn pread(h: i64, off: i64, out: &mut [u8]) -> i64 {
        unsafe { rt_cache_host_pread_receipt_v1(h, off, out.as_mut_ptr(), out.len() as i64) }
    }

    /// Junction (mount point) creation needs no symlink privilege, so the
    /// reparse rejection is mandatory rather than skipped.
    fn junction(path: &str, target: &str) {
        use windows_sys::Win32::Foundation::{CloseHandle, GENERIC_WRITE, INVALID_HANDLE_VALUE};
        use windows_sys::Win32::Storage::FileSystem::{
            CreateFileW, FILE_FLAG_BACKUP_SEMANTICS, FILE_FLAG_OPEN_REPARSE_POINT, OPEN_EXISTING,
        };
        use windows_sys::Win32::System::IO::DeviceIoControl;
        const FSCTL_SET_REPARSE_POINT: u32 = 0x0009_00A4;
        const IO_REPARSE_TAG_MOUNT_POINT: u32 = 0xA000_0003;
        fs::create_dir(path).expect("junction dir");
        let wide: Vec<u16> = path.encode_utf16().chain(Some(0)).collect();
        let h = unsafe {
            CreateFileW(
                wide.as_ptr(),
                GENERIC_WRITE,
                0,
                std::ptr::null(),
                OPEN_EXISTING,
                FILE_FLAG_OPEN_REPARSE_POINT | FILE_FLAG_BACKUP_SEMANTICS,
                std::ptr::null_mut(),
            )
        };
        assert!(h != INVALID_HANDLE_VALUE);
        let sub: Vec<u16> = format!(r"\??\{}", &target[4..]).encode_utf16().collect();
        let print: Vec<u16> = target.encode_utf16().collect();
        let mut names: Vec<u16> = Vec::new();
        names.extend_from_slice(&sub);
        names.push(0);
        names.extend_from_slice(&print);
        names.push(0);
        let data_bytes = 8 + names.len() * 2;
        let mut buf: Vec<u8> = Vec::new();
        buf.extend_from_slice(&IO_REPARSE_TAG_MOUNT_POINT.to_le_bytes());
        buf.extend_from_slice(&(data_bytes as u16).to_le_bytes());
        buf.extend_from_slice(&0u16.to_le_bytes());
        buf.extend_from_slice(&0u16.to_le_bytes());
        buf.extend_from_slice(&((sub.len() * 2) as u16).to_le_bytes());
        buf.extend_from_slice(&(((sub.len() + 1) * 2) as u16).to_le_bytes());
        buf.extend_from_slice(&((print.len() * 2) as u16).to_le_bytes());
        for u in &names {
            buf.extend_from_slice(&u.to_le_bytes());
        }
        let mut returned = 0u32;
        let ok = unsafe {
            DeviceIoControl(
                h,
                FSCTL_SET_REPARSE_POINT,
                buf.as_ptr() as *const _,
                buf.len() as u32,
                std::ptr::null_mut(),
                0,
                &mut returned,
                std::ptr::null_mut(),
            )
        };
        unsafe { CloseHandle(h) };
        assert!(ok != 0, "junction ioctl failed");
    }

    #[test]
    fn windows_v1_selfcheck_port() {
        let fx = fixture("v1");
        let root = fx.root.clone();
        let p = |name: &str| format!("{}\\{}", root, name);
        fs::write(p("object.bin"), b"original receipt bytes").unwrap();
        fs::write(p("empty.bin"), b"").unwrap();
        fs::create_dir(p("nested")).unwrap();
        fs::write(p("nested\\nested.bin"), b"nested").unwrap();
        let link = p("escape");
        junction(&link, &fx.base);

        assert_eq!(open_root(&link), -1);
        let r = open_root(&root);
        assert!(r > 0, "open_root on long unicode path");
        assert_eq!(unsafe { rt_cache_host_fsync_v1(r) }, 1);
        assert_eq!(open_read(r, "escape/object.bin"), -1);
        for bad in [
            "", "/object.bin", "../object.bin", "nested/../object.bin", "./object.bin",
            "nested//nested.bin", "nested/", "nested\\nested.bin", "object.bin:stream", "CON",
            "NUL.txt", "object.bin.", "object.bin ", "C:/object.bin",
        ] {
            assert_eq!(open_read(r, bad), -1, "bad relative {bad:?}");
        }
        assert_eq!(open_root("relative"), -1);
        assert_eq!(open_root("C:/../"), -1);
        assert_eq!(open_root("C:/a\0b"), -1);
        assert_eq!(unsafe { rt_cache_host_open_root_v1([0xffu8].as_ptr(), 1) }, -1);
        assert_eq!(unsafe { rt_cache_host_size_v1(0, 100) }, -1);
        assert_eq!(unsafe { rt_cache_host_size_v1(r, 100) }, -1);
        assert_eq!(unsafe { rt_cache_host_secure_temp_v1(-1) }, -1);

        let object = open_read(r, "object.bin");
        assert!(object > 0);
        assert_eq!(unsafe { rt_cache_host_fsync_v1(object) }, -1);
        assert_eq!(unsafe { rt_cache_host_size_v1(object, 100) }, 22);
        assert_eq!(unsafe { rt_cache_host_size_v1(object, 21) }, -1);
        assert_eq!(unsafe { rt_cache_host_size_v1(object, 67108865) }, -1);
        let mut receipt = [0u8; 100];
        let mut again = [0u8; 100];
        assert_eq!(pread(object, 0, &mut receipt), 22);
        assert_eq!(&receipt[..22], b"original receipt bytes");
        assert_eq!(pread(object, 0, &mut again[..21]), -1);
        assert_eq!(pread(object, 1, &mut again), -1);
        assert_eq!(unsafe { rt_cache_host_pread_receipt_v1(object, 0, std::ptr::null_mut(), 100) }, -1);
        // Retained authority denies write sharing and rename of object/ancestry.
        let writer = fs::OpenOptions::new().write(true).open(p("object.bin"));
        assert_eq!(writer.err().and_then(|e| e.raw_os_error()), Some(32));
        assert!(fs::rename(p("object.bin"), p("replaced.bin")).is_err());
        assert!(fs::rename(&root, format!("{}-swapped", root)).is_err());
        assert_eq!(pread(object, 0, &mut again), 22);
        assert_eq!(&again[..22], &receipt[..22]);

        let empty = open_read(r, "empty.bin");
        assert!(empty > 0);
        assert_eq!(unsafe { rt_cache_host_size_v1(empty, 0) }, 0);
        assert_eq!(pread(empty, 0, &mut again[..0]), 0);
        assert_eq!(unsafe { rt_cache_host_close_v1(empty) }, 0);
        assert_eq!(unsafe { rt_cache_host_size_v1(empty, 100) }, -1);
        let nested = open_read(r, "nested/nested.bin");
        assert!(nested > 0);
        assert!(fs::rename(p("nested"), p("nested-swapped")).is_err());
        assert_eq!(unsafe { rt_cache_host_close_v1(nested) }, 0);

        let t = unsafe { rt_cache_host_secure_temp_v1(r) };
        assert!(t > 0);
        assert_eq!(write(t, 0, b"published"), 9);
        assert_eq!(write(t, 67108864, b"x"), -1);
        assert_eq!(write(object, 0, b"x"), -1);
        assert_eq!(unsafe { rt_cache_host_fsync_v1(t) }, 1);
        assert_eq!(publish(t, "../bad"), -1);
        assert_eq!(publish(t, "published.bin"), 1);
        assert_eq!(unsafe { rt_cache_host_close_v1(t) }, -1);
        assert!(fs::metadata(p("published.bin")).unwrap().file_attributes() & FILE_ATTRIBUTE_READONLY != 0);
        let t = unsafe { rt_cache_host_secure_temp_v1(r) };
        assert!(t > 0);
        assert_eq!(write(t, 0, b"overwrite"), 9);
        assert_eq!(publish(t, "published.bin"), 0);
        assert_eq!(write(t, 0, b"x"), -1);
        assert_eq!(unsafe { rt_cache_host_close_v1(t) }, 0);
        let published = open_read(r, "published.bin");
        assert!(published > 0);
        assert_eq!(unsafe { rt_cache_host_fsync_v1(published) }, -1);
        assert_eq!(pread(published, 0, &mut again), 9);
        assert_eq!(&again[..9], b"published");
        assert_eq!(unsafe { rt_cache_host_close_v1(published) }, 0);
        // Capabilities the C provider also leaves unsupported on Windows.
        assert_eq!(unsafe { rt_cache_host_open_child_v1(r, b"cas".as_ptr(), 3, 1) }, -1);
        assert_eq!(unsafe { rt_cache_host_reader_gc_begin_v1(r, 0) }, -1);
        let t = unsafe { rt_cache_host_secure_temp_v1(r) };
        assert!(t > 0);
        assert_eq!(unsafe { rt_cache_host_close_v1(r) }, 0); // descendants retain ancestry
        assert_eq!(publish(t, "empty-published.bin"), 1);
        assert_eq!(unsafe { rt_cache_host_close_v1(object) }, 0);
        assert_eq!(unsafe { rt_cache_host_close_v1(object) }, -1);

        remove_fixture(&p("published.bin"));
        remove_fixture(&p("empty-published.bin"));
        remove_fixture(&p("object.bin"));
        remove_fixture(&p("empty.bin"));
        remove_fixture(&p("nested\\nested.bin"));
        fs::remove_dir(p("nested")).unwrap();
        fs::remove_dir(&link).unwrap();
        cleanup(&fx);
    }

    #[test]
    fn windows_sealed_v2_selfcheck_port() {
        let fx = fixture("v2");
        let root = fx.root.clone();
        let r = open_root(&root);
        assert!(r > 0);
        assert_eq!(unsafe { rt_cache_host_fsync_v1(r) }, 1);
        assert!(publish_v2(r, b"bad") < 0);
        assert!(publish_v2(-1, b"bad") < 0);
        let t = unsafe { rt_cache_host_secure_temp_v1(r) };
        assert!(t > 0);
        assert_eq!(write(t, 0, b"original"), 8);
        assert!(publish_v2(t, b"../bad") < 0);
        assert_eq!(write(t, 8, b""), 0);
        let s = publish_v2(t, "caf\u{e9}.o".as_bytes());
        assert!(s > 0 && s != t);
        assert!(write(t, 0, b"x") < 0);
        assert!(unsafe { rt_cache_host_close_v1(t) } < 0);
        assert!(write(s, 0, b"x") < 0);
        assert!(publish(s, "again") < 0);
        assert_eq!(unsafe { rt_cache_host_size_v1(s, 8) }, 8);
        assert!(unsafe { rt_cache_host_size_v1(s, 7) } < 0);
        let mut out = [0u8; 128];
        assert_eq!(pread(s, 0, &mut out), 8);
        assert_eq!(&out[..8], b"original");
        assert!(pread(s, 1, &mut out) < 0);
        assert_eq!(unsafe { rt_cache_host_fsync_v1(s) }, 1);
        let sealed_path = format!("{}\\caf\u{e9}.o", root);
        assert!(fs::metadata(&sealed_path).unwrap().file_attributes() & FILE_ATTRIBUTE_READONLY != 0);
        let collision = unsafe { rt_cache_host_secure_temp_v1(r) };
        assert!(collision > 0);
        assert_eq!(write(collision, 0, b"replacement"), 11);
        assert_eq!(publish_v2(collision, "caf\u{e9}.o".as_bytes()), 0);
        assert_eq!(unsafe { rt_cache_host_close_v1(collision) }, 0);
        assert_eq!(pread(s, 0, &mut out), 8);
        assert_eq!(&out[..8], b"original");
        assert_eq!(unsafe { rt_cache_host_close_v1(s) }, 0);
        assert!(unsafe { rt_cache_host_fsync_v1(s) } < 0);
        assert!(pread(s, 0, &mut out) < 0);
        assert!(unsafe { rt_cache_host_close_v1(s) } < 0);
        let rd = open_read(r, "caf\u{e9}.o");
        assert!(rd > 0);
        assert!(unsafe { rt_cache_host_fsync_v1(rd) } < 0);
        assert_eq!(unsafe { rt_cache_host_close_v1(rd) }, 0);
        let v1 = unsafe { rt_cache_host_secure_temp_v1(r) };
        assert!(v1 > 0);
        assert_eq!(write(v1, 0, b"v1"), 2);
        assert_eq!(publish(v1, "v1"), 1);
        assert!(unsafe { rt_cache_host_close_v1(v1) } < 0);
        assert_eq!(unsafe { rt_cache_host_close_v1(r) }, 0);

        remove_fixture(&sealed_path);
        remove_fixture(&format!("{}\\v1", root));
        cleanup(&fx);
    }

    #[test]
    fn windows_temp_close_deletes_unpublished_file() {
        let fx = fixture("tmpdel");
        let r = open_root(&fx.root);
        assert!(r > 0);
        let t = unsafe { rt_cache_host_secure_temp_v1(r) };
        assert!(t > 0);
        assert_eq!(write(t, 0, b"scratch"), 7);
        assert_eq!(unsafe { rt_cache_host_size_v1(t, 100) }, -1);
        assert_eq!(unsafe { rt_cache_host_close_v1(t) }, 0);
        assert_eq!(unsafe { rt_cache_host_close_v1(r) }, 0);
        assert_eq!(fs::read_dir(&fx.root).unwrap().count(), 0, "temp must be deleted on close");
        cleanup(&fx);
    }
}
