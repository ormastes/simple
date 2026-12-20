//! Cold CUDA allocation observation for the Rust-linked provider.
//! The linked provider has process lifetime. Its context and any retained
//! allocation stay on the same dedicated worker through cleanup retries.

use std::sync::mpsc::{sync_channel, Receiver, SyncSender};
use std::thread::{self, JoinHandle, ThreadId};

const PACKET_BYTES: i64 = 24;
const UUID_BYTES: usize = 16;
// Same resource envelope as SIMPLE_GPU_RESOURCE_MAX_BYTES_V1 in runtime_dynload.c.
const MAX_BYTES: i64 = 1 << 30;

#[derive(Default)]
#[repr(C)]
pub(crate) struct CudaProcessingBufferAttemptV1 {
    pub(crate) uuid: [u8; UUID_BYTES],
    pub(crate) context: u64,
    pub(crate) allocation: u64,
}

type Attempt = unsafe extern "C" fn(i64, i64, *mut CudaProcessingBufferAttemptV1) -> i64;

struct Reply {
    status: i64,
    pending: bool,
}

impl Reply {
    fn failure(&self) -> i64 {
        if self.status == 0 {
            -1
        } else {
            self.status
        }
    }
}

struct Lease {
    owner: ThreadId,
    worker: JoinHandle<()>,
    retry: SyncSender<()>,
    replies: Receiver<Reply>,
}

impl Lease {
    fn start(
        ordinal: i64,
        bytes: i64,
        uuid: [u8; UUID_BYTES],
        callback: Attempt,
    ) -> std::io::Result<Self> {
        let (retry, requests) = sync_channel(0);
        let (results, replies) = sync_channel(0);
        let worker = thread::Builder::new().spawn(move || {
            let mut attempt = CudaProcessingBufferAttemptV1 {
                uuid,
                ..Default::default()
            };
            let mut ordinal = ordinal;
            let mut bytes = bytes;
            loop {
                // All native work, including frees and context destruction, uses this thread.
                let status = unsafe { callback(ordinal, bytes, &mut attempt) };
                let pending =
                    attempt.context != 0 || attempt.allocation != 0 || (bytes == 0 && status != 0);
                if results.send(Reply { status, pending }).is_err()
                    || !pending
                    || requests.recv().is_err()
                {
                    return;
                }
                ordinal = 0;
                bytes = 0;
            }
        })?;
        Ok(Self {
            owner: thread::current().id(),
            worker,
            retry,
            replies,
        })
    }

    fn observe(&self) -> Reply {
        // Loss of the worker after it may have started does not prove quiescence.
        self.replies.recv().unwrap_or(Reply {
            status: -1,
            pending: true,
        })
    }
}

// The ABI packet is caller-owned. Its token slot must be linear and kept at
// the same address, and calls on the packet must be serialized.
unsafe fn begin(
    ordinal: i64,
    bytes: i64,
    packet: i64,
    size: i64,
    callback: Option<Attempt>,
) -> i64 {
    if ordinal < 0 || !(1..=MAX_BYTES).contains(&bytes) || packet <= 0 || size != PACKET_BYTES {
        return -1;
    }
    let packet = packet as *mut u8;
    let slot = unsafe { packet.add(UUID_BYTES).cast::<u64>() };
    if unsafe { slot.read_unaligned() } != 0 {
        return -1;
    }
    let Some(callback) = callback else {
        return -3;
    };
    let uuid = unsafe { packet.cast::<[u8; UUID_BYTES]>().read() };
    let Ok(lease) = Lease::start(ordinal, bytes, uuid, callback) else {
        return -1;
    };
    let reply = lease.observe();
    if reply.pending {
        unsafe { slot.write_unaligned(Box::into_raw(Box::new(lease)) as u64) };
        return reply.failure();
    }
    let _ = lease.worker.join();
    reply.status
}

unsafe fn drain(packet: i64, size: i64) -> i64 {
    if packet <= 0 || size != PACKET_BYTES {
        return -1;
    }
    let slot = unsafe { (packet as *mut u8).add(UUID_BYTES).cast::<u64>() };
    let token = unsafe { slot.read_unaligned() };
    if token == 0 {
        return -1;
    }
    let lease = unsafe { &*(token as *const Lease) };
    if lease.owner != thread::current().id() || lease.retry.send(()).is_err() {
        return -1;
    }
    let reply = lease.observe();
    if reply.pending {
        return reply.failure();
    }
    unsafe { slot.write_unaligned(0) };
    let lease = unsafe { Box::from_raw(token as *mut Lease) };
    let _ = lease.worker.join();
    0
}

#[no_mangle]
pub extern "C" fn rt_cuda_processing_buffer_probe_begin_v1(
    ordinal: i64,
    bytes: i64,
    packet: i64,
    size: i64,
) -> i64 {
    #[cfg(feature = "cuda")]
    let callback: Option<Attempt> =
        Some(crate::cuda_runtime::simple_cuda_processing_buffer_attempt_v1);
    #[cfg(not(feature = "cuda"))]
    let callback = None;
    unsafe { begin(ordinal, bytes, packet, size, callback) }
}

#[no_mangle]
pub extern "C" fn rt_cuda_processing_buffer_probe_drain_v1(packet: i64, size: i64) -> i64 {
    unsafe { drain(packet, size) }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Mutex;

    static WORKER: Mutex<Option<ThreadId>> = Mutex::new(None);

    unsafe extern "C" fn fixture_attempt(
        ordinal: i64,
        bytes: i64,
        attempt: *mut CudaProcessingBufferAttemptV1,
    ) -> i64 {
        let attempt = unsafe { &mut *attempt };
        let mut worker = WORKER.lock().unwrap();
        let current = thread::current().id();
        if bytes != 0 {
            assert_eq!((ordinal, bytes), (2, 4096));
            *worker = Some(current);
            if attempt.uuid == [7; UUID_BYTES] {
                return 0;
            }
            attempt.context = 3;
            attempt.allocation = 4;
            return -94;
        }
        assert_eq!(*worker, Some(current));
        assert_eq!((attempt.context, attempt.allocation), (3, 4));
        if attempt.uuid[0] == 0 {
            attempt.uuid[0] = 1;
            return -96;
        }
        attempt.context = 0;
        attempt.allocation = 0;
        0
    }

    #[test]
    fn probe_keeps_distinct_worker_for_retry_and_clears_token_only_on_cleanup() {
        let mut packet = [0u8; PACKET_BYTES as usize];
        let address = packet.as_mut_ptr() as i64;
        let token = |packet: &[u8]| u64::from_ne_bytes(packet[UUID_BYTES..].try_into().unwrap());
        assert_eq!(
            unsafe { begin(2, 0, address, PACKET_BYTES, Some(fixture_attempt)) },
            -1
        );
        assert_eq!(unsafe { begin(2, 4096, address, PACKET_BYTES, None) }, -3);
        assert_eq!(token(&packet), 0);

        packet[..UUID_BYTES].fill(7);
        assert_eq!(
            unsafe { begin(2, 4096, address, PACKET_BYTES, Some(fixture_attempt)) },
            0
        );
        assert_eq!(token(&packet), 0);
        assert_ne!(*WORKER.lock().unwrap(), Some(thread::current().id()));

        packet[..UUID_BYTES].fill(0);
        assert_eq!(
            unsafe { begin(2, 4096, address, PACKET_BYTES, Some(fixture_attempt)) },
            -94
        );
        let pending = token(&packet);
        assert_ne!(pending, 0);
        assert_eq!(
            thread::spawn(move || unsafe { drain(address, PACKET_BYTES) })
                .join()
                .unwrap(),
            -1
        );
        assert_eq!(token(&packet), pending);
        assert_eq!(
            unsafe { begin(2, 4096, address, PACKET_BYTES, Some(fixture_attempt)) },
            -1
        );
        assert_eq!(unsafe { drain(address, PACKET_BYTES) }, -96);
        assert_eq!(token(&packet), pending);
        assert_eq!(unsafe { drain(address, PACKET_BYTES) }, 0);
        assert_eq!(token(&packet), 0);
        assert_eq!(unsafe { drain(address, PACKET_BYTES) }, -1);
    }
}
