// CPU-only core surface required to record one compact scan command. It
// validates real fixture handles and attaches the payload to the production
// async command owner. There is deliberately no shader execution/readback.
use super::*;
use std::ffi::c_char;

const DEVICE: i64 = 911;
const IDENTITY: &[u8] = b"00000000000000000000000000000071:00000000000000000000000000000072\0";
struct Allocation {
    bytes: Vec<u8>,
    lease: Arc<Buffer>,
}
#[derive(Default)]
struct Recording {
    pipeline: i64,
    descriptor: i64,
    constants: bool,
    dispatched: bool,
}
#[derive(Default)]
struct Surface {
    installed: bool,
    buffers: HashMap<i64, Allocation>,
    shaders: HashSet<i64>,
    pipelines: HashMap<i64, (i64, i64)>,
    descriptors: HashMap<i64, (i64, i64)>,
    recordings: HashMap<i64, Recording>,
}
lazy_static! {
    static ref SURFACE: Mutex<Surface> = Mutex::new(Surface::default());
}

pub(super) fn reset() {
    *SURFACE.lock() = Surface {
        installed: true,
        ..Surface::default()
    };
}

#[no_mangle]
pub extern "C" fn rt_vulkan_get_device() -> i64 {
    if SURFACE.lock().installed {
        DEVICE
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn rt_vulkan_selected_device_identity_v1(expected: i64) -> *const c_char {
    if expected == DEVICE && SURFACE.lock().installed {
        IDENTITY.as_ptr().cast()
    } else {
        c"".as_ptr()
    }
}

#[no_mangle]
pub extern "C" fn rt_vulkan_alloc_buffer(size: i64, usage: i64) -> i64 {
    let mut surface = SURFACE.lock();
    if !surface.installed || !(1..=65536).contains(&size) || usage != 0x80 {
        return 0;
    }
    let handle = alloc_handle();
    surface.buffers.insert(
        handle,
        Allocation {
            bytes: vec![0; size as usize],
            lease: Arc::new(Buffer {
                drops: Arc::default(),
                bytes: size as u64,
            }),
        },
    );
    handle
}

// Like the provider's raw ABI, the host owns valid call-scoped pointer loans.
#[no_mangle]
pub extern "C" fn rt_vulkan_copy_to_buffer_raw(handle: i64, src: i64, size: i64, offset: i64) -> i64 {
    let mut surface = SURFACE.lock();
    let Some(buffer) = surface.buffers.get_mut(&handle) else {
        return 0;
    };
    let Some(end) = offset.checked_add(size) else { return 0 };
    if src <= 0 || size <= 0 || offset < 0 || end as usize > buffer.bytes.len() || Arc::strong_count(&buffer.lease) != 1
    {
        return 0;
    }
    let input = unsafe { std::slice::from_raw_parts(src as *const u8, size as usize) };
    buffer.bytes[offset as usize..end as usize].copy_from_slice(input);
    1
}

#[no_mangle]
pub extern "C" fn rt_vulkan_free_buffer(handle: i64) -> i64 {
    let mut surface = SURFACE.lock();
    if surface
        .buffers
        .get(&handle)
        .is_none_or(|b| Arc::strong_count(&b.lease) != 1)
        || surface.descriptors.values().any(|&(_, buffer)| buffer == handle)
    {
        return 0;
    }
    i64::from(surface.buffers.remove(&handle).is_some())
}

#[no_mangle]
pub extern "C" fn rt_vulkan_compile_spirv_raw(data: i64, size: i64) -> i64 {
    let mut surface = SURFACE.lock();
    if !surface.installed || data <= 0 || !(20..=65536).contains(&size) || size % 4 != 0 {
        return 0;
    }
    let prefix = unsafe { std::slice::from_raw_parts(data as *const u8, 4) };
    if prefix != [0x03, 0x02, 0x23, 0x07] {
        return 0;
    }
    let shader = alloc_handle();
    surface.shaders.insert(shader);
    shader
}

#[no_mangle]
pub extern "C" fn rt_vulkan_create_compute_pipeline_raw(shader: i64, entry: i64, len: i64, size: i64) -> i64 {
    let mut surface = SURFACE.lock();
    if !surface.shaders.contains(&shader) || entry <= 0 || len != 4 || !matches!(size, 12 | 16) {
        return 0;
    }
    if unsafe { std::slice::from_raw_parts(entry as *const u8, 4) } != b"main" {
        return 0;
    }
    let pipeline = alloc_handle();
    surface.pipelines.insert(pipeline, (shader, size));
    pipeline
}

#[no_mangle]
pub extern "C" fn rt_vulkan_create_descriptor_set(pipeline: i64) -> i64 {
    let mut surface = SURFACE.lock();
    if !surface.pipelines.contains_key(&pipeline) {
        return 0;
    }
    let descriptor = alloc_handle();
    surface.descriptors.insert(descriptor, (pipeline, 0));
    descriptor
}

#[no_mangle]
pub extern "C" fn rt_vulkan_bind_buffer(descriptor: i64, binding: i64, buffer: i64) -> i64 {
    let mut surface = SURFACE.lock();
    if binding != 0 || !surface.buffers.contains_key(&buffer) {
        return 0;
    }
    let Some(slot) = surface.descriptors.get_mut(&descriptor) else {
        return 0;
    };
    if slot.1 != 0 {
        return 0;
    }
    slot.1 = buffer;
    1
}

#[no_mangle]
pub extern "C" fn rt_vulkan_bind_pipeline(command: i64, pipeline: i64) -> i64 {
    let mut surface = SURFACE.lock();
    if !surface.pipelines.contains_key(&pipeline)
        || !STATE.lock().compute_commands.contains_key(&command)
        || surface.recordings.contains_key(&command)
    {
        return 0;
    }
    surface.recordings.insert(
        command,
        Recording {
            pipeline,
            ..Recording::default()
        },
    );
    1
}

#[no_mangle]
pub extern "C" fn rt_vulkan_bind_descriptors(command: i64, descriptor: i64) -> i64 {
    let mut surface = SURFACE.lock();
    let Some(&(pipeline, buffer)) = surface.descriptors.get(&descriptor) else {
        return 0;
    };
    let Some(lease) = surface.buffers.get(&buffer).map(|entry| Arc::clone(&entry.lease)) else {
        return 0;
    };
    let Some(recording) = surface.recordings.get_mut(&command) else {
        return 0;
    };
    if recording.pipeline != pipeline || recording.descriptor != 0 {
        return 0;
    }
    let mut state = STATE.lock();
    let Some(owned) = state.compute_commands.get_mut(&command) else {
        return 0;
    };
    owned.buffers.push(lease);
    recording.descriptor = descriptor;
    1
}

#[no_mangle]
pub extern "C" fn rt_vulkan_push_constants_raw(command: i64, pipeline: i64, data: i64, size: i64) -> i64 {
    let mut surface = SURFACE.lock();
    if data <= 0 || !surface.pipelines.get(&pipeline).is_some_and(|&(_, n)| n == size) {
        return 0;
    }
    let Some(recording) = surface.recordings.get_mut(&command) else {
        return 0;
    };
    if recording.pipeline != pipeline || recording.descriptor == 0 {
        return 0;
    }
    recording.constants = true;
    1
}

#[no_mangle]
pub extern "C" fn rt_vulkan_dispatch(command: i64, x: i64, y: i64, z: i64) -> i64 {
    let mut surface = SURFACE.lock();
    let Some(recording) = surface.recordings.get_mut(&command) else {
        return 0;
    };
    if !recording.constants || x <= 0 || y <= 0 || z != 1 {
        return 0;
    }
    recording.dispatched = true;
    1
}

#[no_mangle]
pub extern "C" fn rt_vulkan_end_compute(command: i64) -> i64 {
    let mut surface = SURFACE.lock();
    if !surface.recordings.get(&command).is_some_and(|r| r.dispatched) {
        return 0;
    }
    i64::from(surface.recordings.remove(&command).is_some())
}

#[no_mangle]
pub extern "C" fn rt_vulkan_destroy_descriptor_set(descriptor: i64) -> i64 {
    let mut surface = SURFACE.lock();
    let Some(&(_, buffer)) = surface.descriptors.get(&descriptor) else {
        return 0;
    };
    if surface
        .buffers
        .get(&buffer)
        .is_some_and(|b| Arc::strong_count(&b.lease) != 1)
    {
        return 0;
    }
    i64::from(surface.descriptors.remove(&descriptor).is_some())
}

#[no_mangle]
pub extern "C" fn rt_vulkan_destroy_pipeline(pipeline: i64) -> i64 {
    let mut surface = SURFACE.lock();
    if surface.descriptors.values().any(|&(owner, _)| owner == pipeline) {
        return 0;
    }
    i64::from(surface.pipelines.remove(&pipeline).is_some())
}

#[no_mangle]
pub extern "C" fn rt_vulkan_destroy_shader(shader: i64) -> i64 {
    let mut surface = SURFACE.lock();
    if surface.pipelines.values().any(|&(owner, _)| owner == shader) {
        return 0;
    }
    i64::from(surface.shaders.remove(&shader))
}
