//! Canonical Rust runtime lane of the private child-environment boundary.
//! Own RuntimeValue strings and Child registry; never borrow C heap receipts.
use super::{rt_array_get, rt_array_len, rt_string_data, rt_string_len, rt_string_new, RuntimeValue};
use std::cell::UnsafeCell;

struct Receipt { words: [i64; 4], text: [RuntimeValue; 2] }
impl Receipt {
    fn replace(&mut self, out: &[u8], err: &[u8], status: i64, flags: i64) -> *mut i64 {
        for value in self.text { if value != RuntimeValue::NIL { crate::value::collections::rt_string_free(value); } }
        self.text = [rt_string_new(out.as_ptr(), out.len() as u64), rt_string_new(err.as_ptr(), err.len() as u64)];
        self.words = [self.text[0].to_raw() as i64, self.text[1].to_raw() as i64, status, flags];
        self.words.as_mut_ptr()
    }
}
impl Drop for Receipt {
    fn drop(&mut self) { for value in self.text { if value != RuntimeValue::NIL { crate::value::collections::rt_string_free(value); } } }
}
thread_local! { static RECEIPT: UnsafeCell<Receipt> = const { UnsafeCell::new(Receipt { words: [3,3,-1,8], text: [RuntimeValue::NIL;2] }) }; }
fn receipt(out: &[u8], err: &[u8], status: i64, flags: i64) -> *mut i64 {
    RECEIPT.with(|cell| unsafe { (&mut *cell.get()).replace(out,err,status,flags) })
}

unsafe fn text(value: RuntimeValue) -> Result<String, String> {
    if value == RuntimeValue::NIL { return Ok(String::new()); }
    let len = rt_string_len(value);
    if !(0..=16_777_216).contains(&len) { return Err("invalid child environment text extent".into()); }
    let ptr = rt_string_data(value);
    if len > 0 && ptr.is_null() { return Err("invalid child environment text pointer".into()); }
    let bytes = if len == 0 { &[][..] } else { std::slice::from_raw_parts(ptr,len as usize) };
    if bytes.contains(&0) { return Err("child environment text contains NUL".into()); }
    std::str::from_utf8(bytes).map(str::to_owned).map_err(|_| "child environment text is not UTF8".into())
}

#[cfg(windows)]
mod windows {
    use super::*;
    use std::{cmp::Ordering, ffi::OsString, os::windows::ffi::OsStringExt, process::{Command,Stdio}};
    #[link(name="kernel32")]
    extern "system" {
        fn CompareStringOrdinal(a:*const u16,alen:i32,b:*const u16,blen:i32,ignore:i32)->i32;
        fn GetEnvironmentStringsW()->*mut u16;
        fn FreeEnvironmentStringsW(block:*mut u16)->i32;
        fn PeekNamedPipe(pipe:*mut std::ffi::c_void,buffer:*mut std::ffi::c_void,size:u32,read:*mut u32,available:*mut u32,left:*mut u32)->i32;
    }
    type Pair = (Vec<u16>,Vec<u16>);
    fn compare(a:&[u16],b:&[u16])->Ordering {
        match unsafe { CompareStringOrdinal(a.as_ptr(),a.len() as i32,b.as_ptr(),b.len() as i32,1) } {
            1=>Ordering::Less,2=>Ordering::Equal,3=>Ordering::Greater,_=>unreachable!("validated ordinal comparison")
        }
    }
    fn valid_key(key:&[u16])->bool {
        !key.is_empty() && key.len()<=32767 && !key.contains(&0) &&
        (if key[0]==61 { key.len()==3 && key[2]==58 && ((65..=90).contains(&key[1]) || (97..=122).contains(&key[1])) } else { !key.contains(&61) })
    }
    fn sorted(mut pairs:Vec<Pair>)->Result<Vec<Pair>,String> {
        if pairs.len()>65536 { return Err("child environment entry bound exceeded".into()); }
        pairs.sort_by(|a,b|compare(&a.0,&b.0));
        if pairs.windows(2).any(|p|compare(&p[0].0,&p[1].0)==Ordering::Equal) { return Err("duplicate child environment alias".into()); }
        Ok(pairs)
    }
    unsafe fn inherited()->Result<Vec<Pair>,String> {
        struct Block(*mut u16);
        impl Drop for Block { fn drop(&mut self){unsafe{FreeEnvironmentStringsW(self.0);}} }
        let raw=GetEnvironmentStringsW();if raw.is_null(){return Err("environment snapshot failed".into());}
        let block=Block(raw);let mut offset=0;let mut result=Vec::new();
        while offset<1_048_576 && *block.0.add(offset)!=0 {
            let start=offset;
            while offset<1_048_576 && *block.0.add(offset)!=0 {offset+=1;}
            if offset==1_048_576{return Err("environment snapshot bound exceeded".into());}
            let item=std::slice::from_raw_parts(block.0.add(start),offset-start);
            let split=item.iter().enumerate().skip(1).find(|(_,c)|**c==61).map(|(i,_)|i).ok_or("invalid inherited environment assignment")?;
            if !valid_key(&item[..split]) {return Err("invalid inherited environment name".into());}
            result.push((item[..split].to_vec(),item[split+1..].to_vec()));offset+=1;
        }
        if offset>=1_048_576{return Err("environment snapshot bound exceeded".into());}
        sorted(result)
    }
    unsafe fn environment(array:RuntimeValue,mode:i64)->Result<Vec<Pair>,String> {
        if mode!=0 && mode!=1{return Err("invalid child environment mode".into());}
        let count=if array==RuntimeValue::NIL {0}else{rt_array_len(array)};
        if !(0..=65536).contains(&count){return Err("invalid child environment array".into());}
        let mut input=Vec::new();let mut bytes=0usize;
        for n in 0..count {
            let item=text(rt_array_get(array,n))?;bytes=bytes.checked_add(item.len()).ok_or("child environment byte overflow")?;
            if bytes>4_194_304{return Err("child environment byte bound exceeded".into());}
            let split=item.as_bytes().iter().enumerate().skip(1).find(|(_,c)|**c==b'=').map(|(i,_)|i).ok_or("invalid child environment assignment")?;
            let key:Vec<u16>=item[..split].encode_utf16().collect();let value:Vec<u16>=item[split+1..].encode_utf16().collect();
            if !valid_key(&key){return Err("invalid child environment name".into());}input.push((key,value));
        }
        let mut requested=sorted(input)?.into_iter().peekable();
        let mut inherited=(if mode==0 {inherited()?}else{Vec::new()}).into_iter().peekable();
        let mut result=Vec::new();
        while let (Some(parent),Some(overlay))=(inherited.peek(),requested.peek()) {
            match compare(&parent.0,&overlay.0) {
                Ordering::Less=>result.push(inherited.next().unwrap()),
                Ordering::Equal=>{inherited.next();result.push(requested.next().unwrap());},
                Ordering::Greater=>result.push(requested.next().unwrap())
            }
        }
        result.extend(inherited);result.extend(requested);
        if result.len()>65536{return Err("child environment entry bound exceeded".into());}
        let units=result.iter().try_fold(1usize,|sum,p|sum.checked_add(p.0.len()+p.1.len()+2)).ok_or("environment unit overflow")?;
        if units>1_048_576{return Err("child environment unit bound exceeded".into());}Ok(result)
    }
    pub(super) unsafe fn command(ptr:*const u8,len:u64,args:RuntimeValue,env:RuntimeValue,mode:i64)->Result<Command,String> {
        if ptr.is_null() || len==0 || len>1_048_576{return Err("invalid child command extent".into());}
        let raw=std::slice::from_raw_parts(ptr,len as usize);if raw.contains(&0){return Err("invalid child command NUL".into());}
        let name=std::str::from_utf8(raw).map_err(|_|"invalid child command UTF8")?;
        let count=if args==RuntimeValue::NIL {0}else{rt_array_len(args)};
        if !(0..=32768).contains(&count){return Err("invalid child arguments".into());}
        let mut command=Command::new(name);
        for n in 0..count {command.arg(text(rt_array_get(args,n))?);}
        command.env_clear();
        for (key,value) in environment(env,mode)? {command.env(OsString::from_wide(&key),OsString::from_wide(&value));}
        Ok(command)
    }
    // Poll the actual scope-owned pipe; no detached IO workers or handle transfer.
    fn poll<R:std::io::Read+std::os::windows::io::AsRawHandle>(pipe:&mut R,bytes:&mut Vec<u8>,cap:usize)->Result<bool,String> {
        let mut available=0;
        let ok=unsafe{PeekNamedPipe(pipe.as_raw_handle(),std::ptr::null_mut(),0,std::ptr::null_mut(),&mut available,std::ptr::null_mut())};
        if ok==0 {
            let error=std::io::Error::last_os_error();
            return if error.raw_os_error()==Some(109){Ok(true)}else{Err(error.to_string())};
        }
        if available==0{return Ok(false);}
        let mut chunk=[0u8;8192];let extent=(available as usize).min(chunk.len());
        let count=pipe.read(&mut chunk[..extent]).map_err(|e|e.to_string())?;
        let keep=(cap-bytes.len()).min(count);bytes.extend_from_slice(&chunk[..keep]);Ok(count==0)
    }
    fn stop(child:&mut std::process::Child,job:&super::super::process_bytes_windows::CaptureJob)->Result<std::process::ExitStatus,String> {
        use std::time::{Instant,Duration};
        let job_error=job.terminate().err();
        if !matches!(child.try_wait(),Ok(Some(_))) {let _=child.kill();}
        let deadline=Instant::now()+Duration::from_secs(5);
        loop {
            match child.try_wait(){
                Ok(Some(status))=>return if let Some(error)=job_error {Err(error.to_string())}else{Ok(status)},
                Ok(None)=>{},Err(error)=>return Err(error.to_string())
            }
            if Instant::now()>=deadline{return Err("child termination/reap deadline exceeded".into());}
            std::thread::sleep(Duration::from_millis(1));
        }
    }
    pub(super) fn capture(mut command:Command,timeout:i64,cap:i64)->Result<(Vec<u8>,Vec<u8>,i64,i64),String> {
        use std::time::{Instant,Duration};
        command.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped());
        let (mut child,job)=super::super::process_bytes_windows::spawn(&mut command).map_err(|e|e.to_string())?;
        let deadline=match Instant::now().checked_add(Duration::from_millis(timeout as u64)) {
            Some(value)=>value,None=>{let _=stop(&mut child,&job);return Err("child deadline overflow".into());}
        };
        let mut out=Vec::new();let mut err=Vec::new();let mut out_eof=false;let mut err_eof=false;
        let mut status=None;let mut drain_deadline=None;let mut timed=false;
        let result=(|| {
            loop {
                if status.is_none() {
                    status=child.try_wait().map_err(|e|e.to_string())?;
                    if status.is_some() {job.terminate().map_err(|e|e.to_string())?;drain_deadline=Some(Instant::now()+Duration::from_secs(5));}
                }
                if !out_eof {out_eof=poll(child.stdout.as_mut().ok_or("missing child stdout")?,&mut out,cap as usize+1)?;}
                if !err_eof {err_eof=poll(child.stderr.as_mut().ok_or("missing child stderr")?,&mut err,cap as usize+1)?;}
                if status.is_some()&&out_eof&&err_eof {return Ok::<_,String>(());}
                if !timed&&status.is_none()&&Instant::now()>=deadline {
                    timed=true;status=Some(stop(&mut child,&job)?);drain_deadline=Some(Instant::now()+Duration::from_secs(5));
                }
                if drain_deadline.is_some_and(|end|Instant::now()>=end) {return Err("child pipe EOF drain deadline exceeded".into());}
                std::thread::sleep(Duration::from_millis(1));
            }
        })();
        if let Err(error)=result {let cleanup=stop(&mut child,&job);return Err(match cleanup {Ok(_)=>error,Err(cleanup)=>error+"; cleanup: "+&cleanup});}
        let status=status.ok_or("child exit receipt missing")?;
        // C capture reserves -1 for the requested deadline outcome even after
        // cleanup obtains the real terminated-child exit receipt.
        let exit_code=if timed {-1}else{status.code().map(i64::from).unwrap_or(-1)};
        let flags=(timed as i64)|(((out.len()>cap as usize) as i64)<<1)|(((err.len()>cap as usize) as i64)<<2);
        if flags!=0 {Ok((Vec::new(),Vec::new(),exit_code,flags))}
        else {
            std::str::from_utf8(&out).map_err(|_|"child stdout is not UTF8")?;
            std::str::from_utf8(&err).map_err(|_|"child stderr is not UTF8")?;
            Ok((out,err,exit_code,0))
        }
    }
}

/// Borrowed per-thread raw four-word receipt, copied before the next call.
#[no_mangle]
pub unsafe extern "C" fn rt_process_run_bounded_environment_tuple_v1(ptr:*const u8,len:u64,args:RuntimeValue,env:RuntimeValue,mode:i64,timeout:i64,cap:i64)->*mut i64 {
    #[cfg(windows)] {
        if timeout<=0 || !(1..=16_777_216).contains(&cap){return receipt(b"",b"invalid child capture limits",-1,8);}
        match windows::command(ptr,len,args,env,mode).and_then(|cmd|windows::capture(cmd,timeout,cap)) {
            Ok((out,err,status,flags))=>receipt(&out,&err,status,flags),Err(error)=>receipt(b"",error.as_bytes(),-1,8)
        }
    }
    #[cfg(not(windows))] {let _=(ptr,len,args,env,mode,timeout,cap);std::ptr::null_mut()}
}

/// ABI twin for admission-bounded capture. This Rust lane has no pre-exec /
/// suspended-resume admission handshake, so it must reject before spawning.
/// Only the admitted core-C owner implements that capability; invoking the
/// ordinary Rust capture here would silently reintroduce the deadline race.
#[no_mangle]
pub unsafe extern "C" fn rt_process_run_bounded_admitted_tuple_v1(
    ptr: *const u8, len: u64, args: RuntimeValue, env: RuntimeValue, mode: i64,
    timeout: i64, cap: i64, expires_at_unix_ms: i64,
) -> *mut i64 {
    let _ = (ptr, len, args, env, mode, timeout, cap, expires_at_unix_ms);
    receipt(b"", b"admitted capture requires native core-C owner", -1, 8 | 64)
}

/// This lane does not provide the native authoritative capture-limit receipt.
#[no_mangle]
pub unsafe extern "C" fn rt_process_run_bounded_observed_tuple_v1(
    ptr: *const u8, len: u64, args: RuntimeValue, timeout: i64, cap: i64,
) -> *mut i64 {
    let _ = (ptr, len, args, timeout, cap);
    receipt(b"", b"observed capture requires native core-C owner", -1, 8 | 64)
}

#[cfg(windows)]
mod windows_owner_thread_guard {
    use std::ffi::c_void;
    use std::sync::atomic::{AtomicI32, Ordering};

    const SYNCHRONIZE: u32 = 0x0010_0000;
    const THREAD_QUERY_LIMITED_INFORMATION: u32 = 0x0800;
    const WAIT_OBJECT_0: u32 = 0;
    const WAIT_TIMEOUT: u32 = 258;
    const STATUS_PENDING: i32 = 259;
    const FILE_MODE_INFORMATION: u32 = 16;

    #[repr(C)]
    struct SrwLock(*mut c_void);
    unsafe impl Sync for SrwLock {}

    #[repr(C)]
    struct IoStatusBlock {
        status_or_ptr: usize,
        information: usize,
    }

    #[link(name = "kernel32")]
    extern "system" {
        fn AcquireSRWLockExclusive(lock: *mut SrwLock);
        fn ReleaseSRWLockExclusive(lock: *mut SrwLock);
        fn GetCurrentProcess() -> *mut c_void;
        fn GetCurrentThread() -> isize;
        fn DuplicateHandle(
            source_process: *mut c_void,
            source_handle: *mut c_void,
            target_process: *mut c_void,
            target_handle: *mut *mut c_void,
            desired_access: u32,
            inherit_handle: i32,
            options: u32,
        ) -> i32;
        fn CloseHandle(handle: *mut c_void) -> i32;
        fn GetThreadId(thread: *mut c_void) -> u32;
        fn GetCurrentThreadId() -> u32;
        fn WaitForSingleObject(handle: *mut c_void, milliseconds: u32) -> u32;
        fn GetModuleHandleW(module_name: *const u16) -> *mut c_void;
        fn GetProcAddress(module: *mut c_void, proc_name: *const u8) -> *mut c_void;
    }

    static mut OWNER_LOCK: SrwLock = SrwLock(std::ptr::null_mut());
    static mut OWNER_THREAD: *mut c_void = std::ptr::null_mut();
    static mut OWNER_THREAD_ID: u32 = 0;
    static mut OWNER_PHASE: i32 = 0; // 0 unbound, 1 bound, -2 exited, -3 failed

    pub unsafe fn owner_thread_guard() -> i64 {
        let mut result: i64 = -3;
        AcquireSRWLockExclusive(&raw mut OWNER_LOCK);
        if OWNER_PHASE == 0 {
            let mut candidate: *mut c_void = std::ptr::null_mut();
            let copied = DuplicateHandle(
                GetCurrentProcess(),
                GetCurrentThread() as *mut c_void,
                GetCurrentProcess(),
                &mut candidate,
                SYNCHRONIZE | THREAD_QUERY_LIMITED_INFORMATION,
                0,
                0,
            );
            OWNER_THREAD = candidate; // retain BEFORE status branch
            if copied == 0 || candidate.is_null() {
                OWNER_PHASE = -3;
                if !candidate.is_null() && CloseHandle(candidate) != 0 {
                    OWNER_THREAD = std::ptr::null_mut();
                }
                ReleaseSRWLockExclusive(&raw mut OWNER_LOCK);
                return result;
            }
            let identity = GetThreadId(candidate);
            if identity == 0 || identity != GetCurrentThreadId() {
                OWNER_PHASE = -3;
                if CloseHandle(candidate) != 0 {
                    OWNER_THREAD = std::ptr::null_mut();
                }
                ReleaseSRWLockExclusive(&raw mut OWNER_LOCK);
                return result;
            }
            OWNER_THREAD_ID = identity;
            OWNER_PHASE = 1;
        }
        if OWNER_PHASE != 1 {
            result = OWNER_PHASE as i64;
            ReleaseSRWLockExclusive(&raw mut OWNER_LOCK);
            return result;
        }
        let state = WaitForSingleObject(OWNER_THREAD, 0);
        if state == WAIT_OBJECT_0 {
            OWNER_PHASE = -2;
            result = -2;
            ReleaseSRWLockExclusive(&raw mut OWNER_LOCK);
            return result;
        }
        if state != WAIT_TIMEOUT || GetThreadId(OWNER_THREAD) != OWNER_THREAD_ID {
            OWNER_PHASE = -3;
            ReleaseSRWLockExclusive(&raw mut OWNER_LOCK);
            return result;
        }
        result = if GetCurrentThreadId() == OWNER_THREAD_ID { 1 } else { -1 };
        ReleaseSRWLockExclusive(&raw mut OWNER_LOCK);
        result
    }

    pub unsafe fn pipe_file_mode(handle: i64, storage: i64, mode_out: i64, operation: i32) -> i64 {
        if handle == 0
            || storage == 0
            || mode_out == 0
            || ((storage as u64) & 7) != 0
            || ((mode_out as u64) & 3) != 0
            || (operation != 0 && operation != 1)
        {
            return -1;
        }
        #[repr(C)]
        struct PipeFileModeQuery {
            status: IoStatusBlock,
            mode: u32,
        }
        let query = storage as *mut PipeFileModeQuery;
        let status: i32;
        if operation == 0 {
            const NTDLL_UTF16: [u16; 10] = [
                b'n' as u16, b't' as u16, b'd' as u16, b'l' as u16, b'l' as u16,
                b'.' as u16, b'd' as u16, b'l' as u16, b'l' as u16, 0,
            ];
            let module = GetModuleHandleW(NTDLL_UTF16.as_ptr());
            let proc_addr = if module.is_null() {
                std::ptr::null_mut()
            } else {
                GetProcAddress(module, b"NtQueryInformationFile\0".as_ptr())
            };
            if proc_addr.is_null() {
                return -1;
            }
            type NtQueryInformationFileFn = unsafe extern "system" fn(
                *mut c_void,
                *mut IoStatusBlock,
                *mut c_void,
                u32,
                u32,
            ) -> i32;
            let query_info: NtQueryInformationFileFn = std::mem::transmute(proc_addr);
            std::ptr::write_bytes(query, 0, 1);
            let status_field = &raw mut (*query).status;
            (&raw mut (*status_field).status_or_ptr).write(STATUS_PENDING as isize as usize);
            status = query_info(
                handle as isize as *mut c_void,
                status_field,
                (&raw mut (*query).mode) as *mut c_void,
                std::mem::size_of::<u32>() as u32,
                FILE_MODE_INFORMATION,
            );
        } else {
            let observed = WaitForSingleObject(handle as isize as *mut c_void, 0);
            if observed != WAIT_OBJECT_0 {
                return STATUS_PENDING as i64;
            }
            let status_ptr = (&raw const (*query).status.status_or_ptr) as *const AtomicI32;
            status = (*status_ptr).load(Ordering::SeqCst);
        }
        if status == STATUS_PENDING {
            return STATUS_PENDING as i64;
        }
        if status != 0 {
            return if status < 0 { status as i64 } else { -1 };
        }
        if (&raw const (*query).status.information).read() != std::mem::size_of::<u32>() {
            return -1;
        }
        *(mode_out as *mut u32) = (&raw const (*query).mode).read();
        0
    }
}

/// Process-lifetime Windows IO owner-thread binding matching
/// `src/runtime/platform/runtime_windows_pty_owner_thread_private.h`.
#[no_mangle]
pub unsafe extern "C" fn rt_windows_pty_owner_thread_guard_v1() -> i64 {
    #[cfg(windows)]
    {
        windows_owner_thread_guard::owner_thread_guard()
    }
    #[cfg(not(windows))]
    {
        0
    }
}

/// Non-blocking Windows pipe FileModeInformation query matching
/// `src/runtime/platform/runtime_windows_pipe_file_mode_private.h`.
#[no_mangle]
pub unsafe extern "C" fn rt_windows_pipe_file_mode_v1(
    handle: i64, storage: i64, mode_out: i64, operation: i32,
) -> i64 {
    #[cfg(windows)]
    {
        windows_owner_thread_guard::pipe_file_mode(handle, storage, mode_out, operation)
    }
    #[cfg(not(windows))]
    {
        let _ = (handle, storage, mode_out, operation);
        -1
    }
}

/// Uses the same Rust Child registry consumed by wait, kill and liveness.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub unsafe extern "C" fn rt_process_spawn_async_environment_v1(ptr:*const u8,len:u64,args:RuntimeValue,env:RuntimeValue,mode:i64)->i64 {
    #[cfg(windows)] {
        let mut command=match windows::command(ptr,len,args,env,mode){Ok(cmd)=>cmd,Err(_)=>return -22};
        command.stdin(std::process::Stdio::null()).stdout(std::process::Stdio::inherit()).stderr(std::process::Stdio::inherit());
        match command.spawn(){Ok(child)=>super::publish_spawned_child(&super::SPAWNED_CHILDREN,child),Err(_)=>-1}
    }
    #[cfg(not(windows))] {let _=(ptr,len,args,env,mode);-95}
}

/// Text-ABI twin of `rt_process_spawn_async_environment_v1` (ptr, len). Same
/// registry as wait/kill/liveness. Windows reuses the private UTF-16 overlay
/// above; Unix builds the overlay/replacement with `Command` (case-sensitive
/// keys). mode 0 overlays the parent environment, 1 replaces it.
/// PID > 0, -22 rejected request, -1 spawn failure.
#[no_mangle]
pub unsafe extern "C" fn rt_process_spawn_async_env_v1(cmd:RuntimeValue,args:RuntimeValue,env:RuntimeValue,mode:i64)->i64 {
    let name=match text(cmd){Ok(name) if !name.is_empty()=>name,_=>return -22};
    #[cfg(windows)] { rt_process_spawn_async_environment_v1(name.as_ptr(),name.len() as u64,args,env,mode) }
    #[cfg(not(windows))] {
        let mut command=match unix::command(&name,args,env,mode){Ok(cmd)=>cmd,Err(_)=>return -22};
        command.stdin(std::process::Stdio::null()).stdout(std::process::Stdio::inherit()).stderr(std::process::Stdio::inherit());
        match command.spawn(){Ok(child)=>super::publish_spawned_child(&super::SPAWNED_CHILDREN,child),Err(_)=>-1}
    }
}

#[cfg(not(windows))]
mod unix {
    use super::*;
    pub(super) unsafe fn command(name:&str,args:RuntimeValue,env:RuntimeValue,mode:i64)->Result<std::process::Command,String> {
        if mode!=0 && mode!=1 {return Err("invalid child environment mode".into());}
        let argc=if args==RuntimeValue::NIL {0}else{rt_array_len(args)};
        if !(0..=32768).contains(&argc){return Err("invalid child arguments".into());}
        let count=if env==RuntimeValue::NIL {0}else{rt_array_len(env)};
        if !(0..=65536).contains(&count){return Err("invalid child environment array".into());}
        let mut command=std::process::Command::new(name);
        for n in 0..argc {command.arg(text(rt_array_get(args,n))?);}
        if mode==1 {command.env_clear();}
        command.env_remove("_SIMPLE_STACK_SET");
        let mut seen=std::collections::HashSet::new();let mut bytes=0usize;
        for n in 0..count {
            let item=text(rt_array_get(env,n))?;
            bytes=bytes.checked_add(item.len()).ok_or("child environment byte overflow")?;
            if bytes>4_194_304{return Err("child environment byte bound exceeded".into());}
            let split=item.find('=').filter(|i|*i>0).ok_or("invalid child environment assignment")?;
            if !seen.insert(item[..split].to_owned()){return Err("duplicate child environment key".into());}
            command.env(&item[..split],&item[split+1..]);
        }
        Ok(command)
    }
}

#[cfg(all(test, windows))]
mod tests {
    use super::*;
    use std::ffi::c_void;

    #[repr(C, align(8))]
    struct AlignedQueryStorage {
        status_or_ptr: usize,
        information: usize,
        mode: u32,
        _pad: u32,
    }

    #[link(name = "kernel32")]
    extern "system" {
        fn CreatePipe(
            read_pipe: *mut *mut c_void,
            write_pipe: *mut *mut c_void,
            security_attributes: *mut c_void,
            size: u32,
        ) -> i32;
        fn CloseHandle(handle: *mut c_void) -> i32;
    }

    #[test]
    fn windows_pty_owner_thread_guard_binds_and_rejects_other_thread() {
        let first = unsafe { rt_windows_pty_owner_thread_guard_v1() };
        assert_eq!(first, 1);
        let second = unsafe { rt_windows_pty_owner_thread_guard_v1() };
        assert_eq!(second, 1);
        let other = std::thread::spawn(|| unsafe { rt_windows_pty_owner_thread_guard_v1() })
            .join()
            .expect("join thread");
        assert_eq!(other, -1);
    }

    #[test]
    fn windows_pipe_file_mode_validates_inputs_and_queries_pipe() {
        let mut storage = AlignedQueryStorage {
            status_or_ptr: 0,
            information: 0,
            mode: 0,
            _pad: 0,
        };
        let mut mode_out: u32 = 0xffff_ffff;
        let storage_ptr = (&raw mut storage) as i64;
        let mode_ptr = (&raw mut mode_out) as i64;

        assert_eq!(unsafe { rt_windows_pipe_file_mode_v1(0, storage_ptr, mode_ptr, 0) }, -1);
        assert_eq!(unsafe { rt_windows_pipe_file_mode_v1(1, 0, mode_ptr, 0) }, -1);
        assert_eq!(unsafe { rt_windows_pipe_file_mode_v1(1, storage_ptr, 0, 0) }, -1);
        assert_eq!(unsafe { rt_windows_pipe_file_mode_v1(1, storage_ptr + 1, mode_ptr, 0) }, -1);
        assert_eq!(unsafe { rt_windows_pipe_file_mode_v1(1, storage_ptr, mode_ptr + 1, 0) }, -1);
        assert_eq!(unsafe { rt_windows_pipe_file_mode_v1(1, storage_ptr, mode_ptr, 2) }, -1);

        let mut read_pipe: *mut c_void = std::ptr::null_mut();
        let mut write_pipe: *mut c_void = std::ptr::null_mut();
        assert_ne!(unsafe { CreatePipe(&mut read_pipe, &mut write_pipe, std::ptr::null_mut(), 0) }, 0);
        let rc = unsafe { rt_windows_pipe_file_mode_v1(read_pipe as isize as i64, storage_ptr, mode_ptr, 0) };
        unsafe {
            CloseHandle(read_pipe);
            CloseHandle(write_pipe);
        }
        assert_eq!(rc, 0);
        assert_ne!(mode_out, 0xffff_ffff);
    }
}
