use std::os::raw::c_char;

#[cfg(feature = "vulkan")]
use super::vulkan_graphics_runtime_core::{empty_cstr, vk, VulkanDevice, VulkanInstance, VulkanState, STATE};
#[cfg(not(feature = "vulkan"))]
use super::vulkan_graphics_runtime_core::empty_cstr;
#[cfg(feature = "vulkan")]
use crate::vulkan::VulkanPhysicalDevice;

fn driver_identity(name: &str, vendor_id: u32, device_id: u32, driver_version: u32, api_version: u32) -> String {
    format!("{name}|vendor={vendor_id:08x}|device={device_id:08x}|driver={driver_version:08x}|api={api_version:08x}")
}

fn driver_identity_hash(identity: &str) -> i64 {
    let hash = identity
        .encode_utf16()
        .fold(0i32, |hash, unit| hash.wrapping_mul(31).wrapping_add(i32::from(unit)));
    let positive = i64::from(hash) & 0x7fff_ffff;
    if positive == 0 {
        1
    } else {
        positive
    }
}

// ============================================================================
// Device Enumeration & Selection
// ============================================================================

#[no_mangle]
#[cfg(feature = "vulkan")]
pub extern "C" fn rt_vulkan_device_count() -> i64 {
    let state = STATE.lock();
    state.physical_devices.len() as i64
}

#[no_mangle]
#[cfg(not(feature = "vulkan"))]
pub extern "C" fn rt_vulkan_device_count() -> i64 {
    0
}

/// Distinct provider entry used by the core C runtime fallback.
#[no_mangle]
pub extern "C" fn rt_vulkan_provider_device_count() -> i64 {
    rt_vulkan_device_count()
}

// ──────────────────────────────────────────────────────────────────────────────

#[no_mangle]
#[cfg(feature = "vulkan")]
pub extern "C" fn rt_vulkan_select_device(id: i64) -> i64 {
    use super::vulkan_graphics_runtime_core::SemaphorePool;
    let mut state = STATE.lock();
    if state.async_compute_session_active {
        state.set_error("select_device: async compute session is still active".to_string());
        return 0;
    }
    let idx = id as usize;
    let dev_count = state.physical_devices.len();
    if idx >= dev_count {
        state.set_error(format!("Device index {id} out of range (count={dev_count})"));
        return 0;
    }
    if state.has_device_resources() {
        state.set_error("Cannot select a Vulkan device while device resources are live".to_string());
        return 0;
    }
    if let Some(device) = state.device.clone() {
        if let Err(error) = device.wait_idle() {
            state.set_error(format!("select_device wait_idle: {error}"));
            return 0;
        }
    }

    let instance = match &state.instance {
        Some(i) => i.clone(),
        None => {
            state.set_error("Instance not initialised".to_string());
            return 0;
        }
    };

    let devices = match instance.enumerate_devices() {
        Ok(d) => d,
        Err(e) => {
            state.set_error(format!("enumerate_devices: {e}"));
            return 0;
        }
    };

    if idx >= devices.len() {
        state.set_error(format!("Device index {id} out of range after re-enumerate"));
        return 0;
    }

    let selected = devices.into_iter().nth(idx).unwrap();

    match VulkanDevice::new(selected) {
        Ok(dev) => {
            if let Err(error) = state.install_selected_device(dev.clone()) {
                state.set_error(error);
                return 0;
            }
            state.semaphore_pool = Some(SemaphorePool::new(dev.clone()));
            1
        }
        Err(e) => {
            state.set_error(format!("VulkanDevice::new: {e}"));
            0
        }
    }
}

#[no_mangle]
#[cfg(not(feature = "vulkan"))]
pub extern "C" fn rt_vulkan_select_device(_id: i64) -> i64 {
    0
}

// ──────────────────────────────────────────────────────────────────────────────

#[no_mangle]
#[cfg(feature = "vulkan")]
pub extern "C" fn rt_vulkan_get_device() -> i64 {
    let state = STATE.lock();
    if state.device.is_some() && !state.device_generation_quarantined {
        state.selected_device_token
    } else {
        0
    }
}

#[no_mangle]
#[cfg(not(feature = "vulkan"))]
pub extern "C" fn rt_vulkan_get_device() -> i64 {
    0
}

// ──────────────────────────────────────────────────────────────────────────────

#[cfg(feature = "vulkan")]
fn selected_physical_owner(
    state: &VulkanState,
    expected_token: i64,
) -> Option<(&VulkanInstance, &VulkanPhysicalDevice)> {
    if expected_token <= 0 || expected_token != state.selected_device_token || state.device_generation_quarantined {
        return None;
    }
    let physical = state.device.as_ref()?.physical_device();
    if !matches!(
        physical.properties.device_type,
        vk::PhysicalDeviceType::DISCRETE_GPU | vk::PhysicalDeviceType::INTEGRATED_GPU
    ) {
        return None;
    }
    Some((state.instance.as_deref()?, physical))
}

/// UUIDs for the selected logical device's physical-device owner. This must
/// never be derived from the enumerated-device cache: enumeration may precede
/// a later selection or device generation. An empty C string means the owner
/// is absent, software/unknown, or does not report physical UUIDs.
#[no_mangle]
#[cfg(feature = "vulkan")]
pub extern "C" fn rt_vulkan_selected_device_identity_v1(expected_token: i64) -> *const c_char {
    let mut state = STATE.lock();
    let Some((instance, physical)) = selected_physical_owner(&state, expected_token) else {
        return empty_cstr();
    };
    let mut ids = vk::PhysicalDeviceIDProperties::default();
    let mut properties = vk::PhysicalDeviceProperties2::default().push_next(&mut ids);
    unsafe {
        instance
            .instance()
            .get_physical_device_properties2(physical.handle, &mut properties);
    }
    if ids.device_uuid.iter().all(|byte| *byte == 0)
        || ids.driver_uuid.iter().all(|byte| *byte == 0)
    {
        return empty_cstr();
    }
    let mut identity = String::from("v1:");
    for byte in ids.device_uuid {
        identity.push_str(&format!("{byte:02x}"));
    }
    identity.push(':');
    for byte in ids.driver_uuid {
        identity.push_str(&format!("{byte:02x}"));
    }
    state.cached_cstr(identity)
}

#[no_mangle]
#[cfg(not(feature = "vulkan"))]
pub extern "C" fn rt_vulkan_selected_device_identity_v1(_expected_token: i64) -> *const c_char {
    empty_cstr()
}

/// Bit 0 admits FP32 RTE and bit 1 admits FP32 signed-zero/Inf/NaN preservation.
/// Zero is returned when an admitted Vulkan 1.2 physical owner is unavailable.
#[no_mangle]
#[cfg(feature = "vulkan")]
pub extern "C" fn rt_vulkan_selected_device_fp32_controls_v1(expected_token: i64) -> i64 {
    let state = STATE.lock();
    let Some((instance, physical)) = selected_physical_owner(&state, expected_token) else {
        return 0;
    };
    if instance.api_version() < vk::API_VERSION_1_2 || physical.properties.api_version < vk::API_VERSION_1_2 {
        return 0;
    }
    let mut controls = vk::PhysicalDeviceFloatControlsProperties::default();
    let mut properties = vk::PhysicalDeviceProperties2::default().push_next(&mut controls);
    unsafe {
        instance
            .instance()
            .get_physical_device_properties2(physical.handle, &mut properties);
    }
    i64::from(controls.shader_rounding_mode_rte_float32 == vk::TRUE)
        | (i64::from(controls.shader_signed_zero_inf_nan_preserve_float32 == vk::TRUE) << 1)
}

#[no_mangle]
#[cfg(not(feature = "vulkan"))]
pub extern "C" fn rt_vulkan_selected_device_fp32_controls_v1(_expected_token: i64) -> i64 {
    0
}

// ──────────────────────────────────────────────────────────────────────────────

#[no_mangle]
#[cfg(feature = "vulkan")]
pub extern "C" fn rt_vulkan_device_name(id: i64) -> *const c_char {
    let mut state = STATE.lock();
    let idx = id as usize;
    match state.physical_devices.get(idx).map(|pd| pd.name()) {
        Some(name) => state.cached_cstr(name),
        None => empty_cstr(),
    }
}

#[no_mangle]
#[cfg(not(feature = "vulkan"))]
pub extern "C" fn rt_vulkan_device_name(_id: i64) -> *const c_char {
    empty_cstr()
}

#[no_mangle]
#[cfg(feature = "vulkan")]
pub extern "C" fn rt_vulkan_selected_device_name() -> *const c_char {
    let mut state = STATE.lock();
    let name = state.device.as_ref().map(|device| device.physical_device().name());
    name.map_or_else(empty_cstr, |name| state.cached_cstr(name))
}

#[no_mangle]
#[cfg(not(feature = "vulkan"))]
pub extern "C" fn rt_vulkan_selected_device_name() -> *const c_char {
    empty_cstr()
}

#[no_mangle]
#[cfg(feature = "vulkan")]
pub extern "C" fn rt_vulkan_device_driver_identity(id: i64) -> *const c_char {
    let mut state = STATE.lock();
    let identity = state.physical_devices.get(id as usize).map(|pd| {
        driver_identity(
            &pd.name(),
            pd.properties.vendor_id,
            pd.properties.device_id,
            pd.properties.driver_version,
            pd.properties.api_version,
        )
    });
    match identity {
        Some(identity) => state.cached_cstr(identity),
        None => empty_cstr(),
    }
}

#[no_mangle]
#[cfg(not(feature = "vulkan"))]
pub extern "C" fn rt_vulkan_device_driver_identity(_id: i64) -> *const c_char {
    empty_cstr()
}

#[no_mangle]
#[cfg(feature = "vulkan")]
pub extern "C" fn rt_vulkan_selected_device_driver_identity() -> *const c_char {
    let mut state = STATE.lock();
    let identity = state.device.as_ref().map(|device| {
        let pd = device.physical_device();
        driver_identity(
            &pd.name(),
            pd.properties.vendor_id,
            pd.properties.device_id,
            pd.properties.driver_version,
            pd.properties.api_version,
        )
    });
    match identity {
        Some(identity) => state.cached_cstr(identity),
        None => empty_cstr(),
    }
}

#[no_mangle]
#[cfg(not(feature = "vulkan"))]
pub extern "C" fn rt_vulkan_selected_device_driver_identity() -> *const c_char {
    empty_cstr()
}

#[no_mangle]
#[cfg(feature = "vulkan")]
pub extern "C" fn rt_vulkan_selected_device_driver_identity_hash() -> i64 {
    let state = STATE.lock();
    state.device.as_ref().map_or(0, |device| {
        let pd = device.physical_device();
        driver_identity_hash(&driver_identity(
            &pd.name(),
            pd.properties.vendor_id,
            pd.properties.device_id,
            pd.properties.driver_version,
            pd.properties.api_version,
        ))
    })
}

#[no_mangle]
#[cfg(not(feature = "vulkan"))]
pub extern "C" fn rt_vulkan_selected_device_driver_identity_hash() -> i64 {
    0
}

#[cfg(test)]
mod tests {
    use super::{driver_identity, driver_identity_hash};

    #[test]
    fn driver_identity_is_stable_and_unambiguous() {
        assert_eq!(
            driver_identity("GPU", 0x10de, 0x2684, 0x123, 0x0040_3000),
            "GPU|vendor=000010de|device=00002684|driver=00000123|api=00403000"
        );
        assert_eq!(driver_identity_hash("abc"), 96_354);
        assert_eq!(driver_identity_hash("😀"), 1_772_899);
    }
}

// ──────────────────────────────────────────────────────────────────────────────

#[no_mangle]
#[cfg(feature = "vulkan")]
pub extern "C" fn rt_vulkan_device_memory(id: i64) -> i64 {
    let state = STATE.lock();
    let idx = id as usize;
    match state.physical_devices.get(idx) {
        Some(pd) => pd.total_memory() as i64,
        None => 0,
    }
}

#[no_mangle]
#[cfg(not(feature = "vulkan"))]
pub extern "C" fn rt_vulkan_device_memory(_id: i64) -> i64 {
    0
}

// ──────────────────────────────────────────────────────────────────────────────

#[no_mangle]
#[cfg(feature = "vulkan")]
pub extern "C" fn rt_vulkan_device_type(id: i64) -> *const c_char {
    let mut state = STATE.lock();
    let idx = id as usize;
    match state.physical_devices.get(idx) {
        Some(pd) => {
            let ty = match pd.properties.device_type {
                vk::PhysicalDeviceType::DISCRETE_GPU => "discrete",
                vk::PhysicalDeviceType::INTEGRATED_GPU => "integrated",
                vk::PhysicalDeviceType::VIRTUAL_GPU => "virtual",
                vk::PhysicalDeviceType::CPU => "cpu",
                _ => "other",
            };
            state.cached_cstr(ty.to_string())
        }
        None => empty_cstr(),
    }
}

#[no_mangle]
#[cfg(feature = "vulkan")]
pub extern "C" fn rt_vulkan_selected_device_type() -> *const c_char {
    let mut state = STATE.lock();
    let ty = state
        .device
        .as_ref()
        .map(|device| match device.physical_device().properties.device_type {
            vk::PhysicalDeviceType::DISCRETE_GPU => "discrete",
            vk::PhysicalDeviceType::INTEGRATED_GPU => "integrated",
            vk::PhysicalDeviceType::VIRTUAL_GPU => "virtual",
            vk::PhysicalDeviceType::CPU => "cpu",
            _ => "other",
        });
    ty.map_or_else(empty_cstr, |ty| state.cached_cstr(ty.to_string()))
}

#[no_mangle]
#[cfg(not(feature = "vulkan"))]
pub extern "C" fn rt_vulkan_selected_device_type() -> *const c_char {
    empty_cstr()
}

#[no_mangle]
#[cfg(not(feature = "vulkan"))]
pub extern "C" fn rt_vulkan_device_type(_id: i64) -> *const c_char {
    empty_cstr()
}

#[cfg(feature = "vulkan")]
pub(crate) fn selected_vulkan_device_uuid_and_interop() -> Option<([u8; 16], bool)> {
    let state = STATE.lock();
    let device = state.device.as_ref()?;
    let uuid = device.device_uuid()?;
    #[cfg(unix)]
    let interop = device.supports_external_memory_fd() && device.supports_external_semaphore_fd();
    #[cfg(not(unix))]
    let interop = false;
    Some((uuid, interop))
}

#[no_mangle]
#[cfg(feature = "vulkan")]
pub extern "C" fn rt_vulkan_device_uuid_identity() -> i64 {
    let Some((uuid, _)) = selected_vulkan_device_uuid_and_interop() else {
        return 0;
    };
    crate::cuda_runtime::cuda_device_uuid_identity(&uuid)
}

#[no_mangle]
#[cfg(not(feature = "vulkan"))]
pub extern "C" fn rt_vulkan_device_uuid_identity() -> i64 {
    0
}

#[no_mangle]
#[cfg(feature = "vulkan")]
pub extern "C" fn rt_vulkan_supports_external_interop() -> i64 {
    match selected_vulkan_device_uuid_and_interop() {
        Some((_, true)) => 1,
        _ => 0,
    }
}

#[no_mangle]
#[cfg(not(feature = "vulkan"))]
pub extern "C" fn rt_vulkan_supports_external_interop() -> i64 {
    0
}
