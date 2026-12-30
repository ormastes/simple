// QEMU virt driver regression. Exercise real TX/RX without a hosted runtime.
#include <stdint.h>

// The probe runs with the MMU off, where unaligned accesses fault.
#pragma clang attribute push(__attribute__((target("strict-align"))), apply_to = function)

extern long rt_arm64_virtio_net_init(void);
extern long rt_arm64_virtio_net_send(long, long);
extern long rt_arm64_virtio_net_recv(long, long);
extern long rt_arm64_virtio_net_mac_octet(long);

// QEMU loads the ELF into RAM at 0x40200000. Use the middle of 256 MiB
// guest RAM for the stack and enable SIMD before calling compiler-generated C.
__asm__(".text\n.global probe_start\nprobe_start:\n"
        "ldr x0,=0x48000000\nmov sp,x0\nmov x0,#0x300000\n"
        "msr cpacr_el1,x0\nisb\nbl probe\nb .");

static void serial(const char *message) {
    while (*message) *(volatile unsigned *)0x09000000 = *message++;
}

enum { IP = 14, UDP = IP + 20, BOOTP = UDP + 8, OPTIONS = BOOTP + 240 };
static uint8_t frame[BOOTP + 300], reply[1600];

static void discover(void) {
    for (int i = 0; i < 6; i++) {
        frame[i] = 255;
        frame[i + 6] = frame[BOOTP + 28 + i] = rt_arm64_virtio_net_mac_octet(i);
    }
    frame[12] = 8; // Ethernet IPv4
    frame[IP] = 0x45;
    frame[IP + 2] = (sizeof(frame) - IP) >> 8;
    frame[IP + 3] = (sizeof(frame) - IP) & 255;
    frame[IP + 8] = 64;
    frame[IP + 9] = 17;
    for (int i = IP + 16; i < UDP; i++) frame[i] = 255;
    unsigned sum = 0;
    for (int i = IP; i < UDP; i += 2) sum += 256 * frame[i] + frame[i + 1];
    while (sum >> 16) sum = (sum >> 16) + (sum & 65535);
    frame[IP + 10] = ~sum >> 8;
    frame[IP + 11] = ~sum;
    frame[UDP + 1] = 68;
    frame[UDP + 3] = 67;
    frame[UDP + 4] = (sizeof(frame) - UDP) >> 8;
    frame[UDP + 5] = (sizeof(frame) - UDP) & 255;
    frame[BOOTP] = 1;
    frame[BOOTP + 1] = 1;
    frame[BOOTP + 2] = 6;
    frame[BOOTP + 4] = 73; // Fixed transaction ID for this isolated network.
    frame[BOOTP + 10] = 128; // Broadcast replies
    const uint8_t options[] = {99, 130, 83, 99, 53, 1, 1, 255};
    for (unsigned i = 0; i < sizeof(options); i++) frame[OPTIONS - 4 + i] = options[i];
}

static int exchange(int expected) {
    if (rt_arm64_virtio_net_send((long)frame, sizeof(frame)) != sizeof(frame)) return 0;
    for (int i = 0; i < 1000000; i++) {
        long n = rt_arm64_virtio_net_recv((long)reply, sizeof(reply));
        if (n < OPTIONS + 3 || reply[12] != 8 || reply[13] != 0 ||
            reply[IP] != 0x45 || reply[IP + 9] != 17 ||
            reply[UDP] != 0 || reply[UDP + 1] != 67 ||
            reply[UDP + 2] != 0 || reply[UDP + 3] != 68 || reply[BOOTP] != 2) continue;
        for (int j = 0; j < 4; j++) {
            if (reply[BOOTP + 4 + j] != frame[BOOTP + 4 + j] ||
                reply[OPTIONS - 4 + j] != frame[OPTIONS - 4 + j]) return 0;
        }
        for (int j = 0; j < 6; j++)
            if (reply[BOOTP + 28 + j] != frame[6 + j]) return 0;
        // QEMU user networking offers 10.0.2.15 and puts message type first.
        return reply[BOOTP + 16] == 10 && reply[BOOTP + 17] == 0 &&
               reply[BOOTP + 18] == 2 && reply[BOOTP + 19] == 15 &&
               reply[OPTIONS] == 53 && reply[OPTIONS + 1] == 1 &&
               reply[OPTIONS + 2] == expected;
    }
    return 0;
}

void probe(void) {
    if (rt_arm64_virtio_net_init() != 0) return;
    if (rt_arm64_virtio_net_recv((long)reply, sizeof(reply)) != 0) return;
    serial("RX EMPTY\n");
    discover();
    if (!exchange(2)) return;
    serial("DHCP OFFER 10.0.2.15\n");
    frame[OPTIONS + 2] = 3; // REQUEST
    frame[OPTIONS + 3] = 50; // Requested address
    frame[OPTIONS + 4] = 4;
    frame[OPTIONS + 9] = 54; // Server identifier
    frame[OPTIONS + 10] = 4;
    for (int i = 0; i < 4; i++) {
        frame[OPTIONS + 5 + i] = reply[BOOTP + 16 + i];
        frame[OPTIONS + 11 + i] = reply[IP + 12 + i];
    }
    frame[OPTIONS + 15] = 255;
    if (!exchange(5)) return;
    serial("DHCP ACK 10.0.2.15\n");
    __asm__ volatile("mov x0, #8\nmovk x0, #0x8400, lsl #16\nhvc #0"); // PSCI SYSTEM_OFF
}

#pragma clang attribute pop
