/* Exercise the production VirtIO-MMIO tagged-array bridge on QEMU slirp. */
#include <stdint.h>

/* The probe runs with the MMU off, where unaligned accesses fault. */
#pragma clang attribute push(__attribute__((target("strict-align"))), apply_to = function)

extern long rt_array_repeat(long value, long count);
extern long rt_array_new(long capacity);
extern long rt_typed_bytes_u8_push(long array, long value);
extern long rt_arm_array_get_byte_u32(long array, long index);
extern long rt_arm64_virtio_net_init(void);
extern long rt_arm64_virtio_net_mac_octet(long index);
extern long rt_arm64_virtio_net_send_array(long array);
extern long rt_arm64_virtio_net_recv_array(long array);

/* Keep the stack clear of the runtime's large BSS and enable SIMD. */
__asm__(".text\n.global probe_start\nprobe_start:\n"
        "ldr x0,=0x7f000000\nmov sp,x0\nmov x0,#0x300000\n"
        "msr cpacr_el1,x0\nisb\nbl probe\nb .");

static void serial(const char *message)
{
    while (*message) *(volatile unsigned *)0x09000000 = *message++;
}

static int reply_matches(long reply, const uint8_t guest_mac[6])
{
    static const uint8_t gateway_mac[6] = { 0x52, 0x55, 10, 0, 2, 2 };
    static const uint8_t gateway_ip[4] = { 10, 0, 2, 2 };
    static const uint8_t guest_ip[4] = { 10, 0, 2, 15 };
    static const uint8_t arp_header[10] = { 8, 6, 0, 1, 8, 0, 6, 4, 0, 2 };

    for (int i = 0; i < 10; ++i)
        if (rt_arm_array_get_byte_u32(reply, 12 + i) != arp_header[i]) return 0;
    for (int i = 0; i < 6; ++i) {
        if (rt_arm_array_get_byte_u32(reply, i) != guest_mac[i] ||
            rt_arm_array_get_byte_u32(reply, 6 + i) != gateway_mac[i] ||
            rt_arm_array_get_byte_u32(reply, 22 + i) != gateway_mac[i] ||
            rt_arm_array_get_byte_u32(reply, 32 + i) != guest_mac[i]) return 0;
    }
    for (int i = 0; i < 4; ++i) {
        if (rt_arm_array_get_byte_u32(reply, 28 + i) != gateway_ip[i] ||
            rt_arm_array_get_byte_u32(reply, 38 + i) != guest_ip[i]) return 0;
    }
    return 1;
}

void probe(void)
{
    if (rt_arm64_virtio_net_init() != 0) return;
    long reply = rt_array_repeat(0, 1514);
    if (rt_arm64_virtio_net_recv_array(reply) != 0) return;
    serial("ARP ARRAY RX EMPTY\n");

    uint8_t request[] = {
        255, 255, 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 8, 6,
        0, 1, 8, 0, 6, 4, 0, 1,
        0, 0, 0, 0, 0, 0, 10, 0, 2, 15,
        0, 0, 0, 0, 0, 0, 10, 0, 2, 2
    };
    uint8_t guest_mac[6];
    for (int i = 0; i < 6; ++i) {
        long octet = rt_arm64_virtio_net_mac_octet(i);
        if (octet < 0 || octet > 255) return;
        guest_mac[i] = (uint8_t)octet;
        request[6 + i] = guest_mac[i];
        request[22 + i] = guest_mac[i];
    }
    long packet = rt_array_new(sizeof(request));
    for (unsigned i = 0; i < sizeof(request); ++i)
        packet = rt_typed_bytes_u8_push(packet, request[i]);
    if (rt_arm64_virtio_net_send_array(packet) != (long)sizeof(request)) return;
    serial("ARP ARRAY TX OK\n");

    for (unsigned poll = 0; poll < 1000000; ++poll) {
        long count = rt_arm64_virtio_net_recv_array(reply);
        if (count < 0) return;
        if (count >= (long)sizeof(request) && reply_matches(reply, guest_mac)) {
            serial("ARP ARRAY REPLY 10.0.2.2 TO 10.0.2.15\n");
            __asm__ volatile("mov x0, #8\nmovk x0, #0x8400, lsl #16\nhvc #0");
            return;
        }
    }
}

#pragma clang attribute pop
