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
mod windows_unsupported {
    //! ABI-complete fail-closed Windows seam.
    //!
    //! The admitted implementation must traverse with CreateFileW and
    //! FILE_FLAG_OPEN_REPARSE_POINT, prove containment with
    //! GetFinalPathNameByHandleW, receipt FileIdInfo/size/write-time on the same
    //! handle, and publish with FILE_RENAME_INFO_EX +
    //! FILE_RENAME_FLAG_FAIL_IF_EXISTS.  Pathname-only emulation is forbidden.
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

    unsupported!(rt_cache_host_open_root_v1(path: *const u8, len: i64));
    unsupported!(rt_cache_host_open_read_v1(root: i64, path: *const u8, len: i64));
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
    unsupported!(rt_cache_host_size_v1(handle: i64, maximum: i64));
    unsupported!(rt_cache_host_pread_receipt_v1(handle: i64, offset: i64, out: *mut u8, cap: i64));
    unsupported!(rt_cache_host_secure_temp_v1(root: i64));
    unsupported!(rt_cache_host_write_temp_v1(handle: i64, offset: i64, data: *const u8, len: i64));
    unsupported!(rt_cache_host_publish_noreplace_v1(handle: i64, dest: *const u8, len: i64));
    unsupported!(rt_cache_host_publish_retained_noreplace_v2(handle: i64, dest: *const u8, len: i64));
    unsupported!(rt_cache_host_quarantine_v1(root: i64, object: i64, dest: *const u8, len: i64));
    unsupported!(rt_cache_host_fsync_v1(handle: i64));
    unsupported!(rt_cache_host_close_v1(handle: i64));
}

#[cfg(windows)]
pub use windows_unsupported::*;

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
