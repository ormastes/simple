import collections
import ctypes as c
import hashlib
import os
import pathlib
import sys
import time

mode = sys.argv[3]
icd = {'cpu': '/usr/share/vulkan/icd.d/lvp_icd.json', 'physical': '/usr/share/vulkan/icd.d/nvidia_icd.json'}
assert os.environ.get('VK_DRIVER_FILES') == icd[mode]
lib = c.CDLL(sys.argv[1])

def call(name, *args, typ=c.c_int64):
    fn = getattr(lib, 'rt_vulkan_' + name)
    fn.argtypes = [c.c_int64] * len(args)
    fn.restype = typ
    return fn(*args)

def yes(name, *args):
    status = call(name, *args)
    assert status > 0, (name, status)
    return status

import random
import struct

def fp16(bits):
    return struct.unpack('<e', struct.pack('<H', bits))[0]

def bits32(value):
    return struct.unpack('<I', struct.pack('<f', value))[0]

def minimum(row):
    values = [fp16(value) for value in row]
    return 0x7fc00000 if any(value != value for value in values) else bits32(min(values))

binary = pathlib.Path(sys.argv[2]).read_bytes()
assert hashlib.sha256(binary).hexdigest() == '95a9040c8add5b9ead3358974d35a6033cbf86c9f921d118500dee95f1d63f44'
yes('init')
device = yes('get_device')
physical_controls = call('selected_device_fp32_controls_v1', device)
assert (physical_controls > 0) == (mode == 'physical'), (mode, physical_controls)
print(f'{mode} device token and pinned ICD agreed (selected physical FP32 controls value {physical_controls})')
ring = yes('async_session_create', 3)
bundle = c.create_string_buffer(binary)
shader = yes('compile_spirv_raw', c.addressof(bundle), len(binary))
entry = c.create_string_buffer(b'main')
pipeline = yes('create_compute_pipeline_raw', shader, c.addressof(entry), 4, 24)

guards = [0xb19b33f1,0x96e028a7,0x624bf50d,0xabd3adc0]
sentinel = 0x7fc0dead

def execute(initial, expected, parameters, groups):
    payload = (c.c_uint32 * len(initial))(*initial)
    buf = yes('alloc_buffer', c.sizeof(payload), 128)
    yes('copy_to_buffer_raw', buf, c.addressof(payload), c.sizeof(payload), 0)
    descriptor = yes('create_descriptor_set', pipeline)
    yes('bind_buffer', descriptor, 0, buf)
    token = yes('async_session_acquire', ring)
    cmd = yes('async_session_command', ring, token)
    yes('bind_pipeline', cmd, pipeline)
    yes('bind_descriptors', cmd, descriptor)
    push = (c.c_uint32 * 6)(*parameters)
    yes('push_constants_raw', cmd, pipeline, c.addressof(push), c.sizeof(push))
    yes('dispatch', cmd, groups, 1, 1)
    yes('end_compute', cmd)
    yes('async_session_submit', ring, token)
    deadline = time.monotonic() + 6
    while time.monotonic() < deadline:
        poll = call('async_session_poll', ring, token)
        assert poll in (0, 1), poll
        if poll == 1 and call('async_session_retire', ring, token) == 1:
            break
        time.sleep(.001)
    else:
        raise RuntimeError('retirement deadline')
    assert call('async_session_poll', ring, token) == -1
    actual = (c.c_uint32 * len(initial))()
    yes('copy_from_buffer_raw', c.addressof(actual), c.sizeof(actual), buf, 0)
    for i, (a, b) in enumerate(zip(actual, expected)):
        assert a == b, (parameters, i, f'{a:08x}', f'{b:08x}')
    yes('destroy_descriptor_set', descriptor)
    yes('free_buffer', buf)

def test(rows, vr, vc, threshold, values):
    assert len(values) == vr * vc
    active = vr != 0 and vc != 0 and vc >= threshold
    packed = []
    if active:
        for i in range(0, len(values), 2):
            high = values[i+1] if i+1 < len(values) else 0xfe00
            packed.append(values[i] | (high << 16))
    output = [minimum(values[i*vc:(i+1)*vc]) if active and i < vr else 0xffffffff
              for i in range(rows)]
    params = (rows, vr, vc, threshold, 2, len(packed))
    execute(packed+[sentinel]*rows+guards, packed+output+guards, params, (rows+127)//128)
    print(f'minimum {params}: exact bits, guard intact, retired')

test(131,4,3,1,[0x8000,0,0x4000,0,0x8000,0x3c00,0x7c00,0x7c00,0xfc00,0x7c00,0x7c01,0xfc00])
test(129,4,3,4,[0x7bff]*12)
test(129,129,0,0,[])
test(131,0,8192,0,[])
test(65536,65536,1,1,list(range(65536)))
test(3,1,4096,1,[0x7bff,0x3c00,0xfbff,0x8001,0x3c00,0xbc00,0x0400,0x8000]*512)
rng = random.Random(26)
test(137,133,7,4,[rng.randrange(65536) for _ in range(133*7)])
for params, groups in [
    ((1,1,1,0,0,1),1), ((1,1,1,0,1,1),1), ((1,1,1,0,3,1),1), ((1,1,1,0,2,0),1),
    ((1,2,1,0,2,1),1), ((1,1,4097,0,2,1),1), ((65537,0,0,0,2,0),1),
    ((1,1,1,0,2,1),2), ((0,0,0,0,2,0),1),
]:
    execute([sentinel]*8+guards, [sentinel]*8+guards, params, groups)
    print(f'defensive reject {params}: poison unchanged, retired')

yes('destroy_pipeline', pipeline)
yes('destroy_shader', shader)
yes('async_session_close', ring)
yes('shutdown')
print('PASS raw Vulkan row minimum against independent scalar oracle')
