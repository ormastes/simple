/* Kernel-only, single-owner boot capability. The trusted image builder must
 * reserve one exclusive data sector and supply its LBA, short name and size
 * independently of guest media. Never derive authority from a directory entry.
 * No allocation, extension, directory writes or ordinary open upgrade. */

/* The address space the running syscall came from. The recorded handoff root is
 * only the last program prepared, which a nested launch changes. */
static uint64_t svc_caller_root(void)
{
    uint64_t root;
    __asm__ volatile("mrs %0, ttbr0_el1" : "=r"(root));
    return root & ARM64_PTE_OUTPUT_MASK;
}

static int svc_fd_visible(int fd)
{
    return g_svc_fds[fd].used && g_svc_fds[fd].owner_root == svc_caller_root();
}

static void svc_fd_close(int fd)
{
    if (g_svc_fds[fd].bounce) free(g_svc_fds[fd].bounce);
    int ri = g_svc_fds[fd].ram_index;
    __builtin_memset(&g_svc_fds[fd], 0, sizeof(g_svc_fds[fd]));
    svc_ram_collect(ri);
}

/* Admit only a small FAT32 volume with one-sector clusters, mirrored FATs
 * and a single-sector root. Reject unreadable FAT links, including apparent
 * EOC from a failed read. All arithmetic precedes narrowing to the disk ABI. */
static int64_t svc_fat32_grant_validate(const uint8_t key[11], uint64_t lba,
                                       uint32_t size, uint32_t *cluster_out)
{
    if (!g_simpleos_blk_ready) return -19;
    if (g_simpleos_blk_read_only) return -30;
    if (!g_simpleos_blk_flush_supported) return -95;
    uint8_t sec[512];
    if (!_simpleos_blk_read_sector(0, sec)) return -5;
    uint64_t reserved = _simpleos_rd16(sec + 14);
    uint64_t span = _simpleos_rd32(sec + 36);
    uint64_t total = _simpleos_rd32(sec + 32);
    uint64_t first = reserved + 2 * span;
    if (sec[510] != 0x55 || sec[511] != 0xaa || _simpleos_rd16(sec + 11) != 512 ||
        sec[13] != 1 || !reserved || sec[16] != 2 || _simpleos_rd16(sec + 17) ||
        _simpleos_rd16(sec + 19) || _simpleos_rd16(sec + 22) ||
        _simpleos_rd16(sec + 40) || _simpleos_rd16(sec + 42) ||
        _simpleos_rd32(sec + 44) != 2 || total <= first ||
        total - first < 65525 || total - first > 0x0fffffee ||
        total - first + 2 > span * 128 || lba <= first || lba >= total ||
        (!_simpleos_blk_reg_rd32(0x104) && total > _simpleos_blk_reg_rd32(0x100)))
        return -22;

    uint32_t cluster = (uint32_t)(lba - first + 2);
    if (!_simpleos_blk_read_sector(first, sec)) return -5;
    int found = 0;
    for (unsigned off = 0; off < sizeof(sec); off += 32) {
        const uint8_t *entry = sec + off;
        if (!entry[0]) break;
        if (entry[0] == 0xe5 || entry[11] == 0x0f) continue;
        uint32_t start = ((uint32_t)_simpleos_rd16(entry + 20) << 16) | _simpleos_rd16(entry + 26);
        int match = !__builtin_memcmp(entry, key, 11);
        if (!match && start != cluster) continue;
        if (!match || found || start != cluster || (entry[11] & ~0x20U) ||
            (off && sec[off - 32 + 11] == 0x0f) || _simpleos_rd32(entry + 28) != size)
            return -22;
        found = 1;
    }
    if (!found) return -2;
    for (unsigned i = 0; i < 2; i++) {
        uint64_t fat = reserved + i * span;
        if (!_simpleos_blk_read_sector(fat, sec)) return -5;
        /* FAT[1] bits 27 and 26 indicate clean shutdown and no hard errors.
         * Both mirrors must report a healthy volume before any write. */
        if ((_simpleos_rd32(sec + 4) & 0x0c000000U) != 0x0c000000U) return -22;
        if ((_simpleos_rd32(sec + 8) & 0x0fffffffU) < 0x0ffffff8U) return -22;
        if (cluster >= 128 && !_simpleos_blk_read_sector(fat + cluster / 128, sec)) return -5;
        if ((_simpleos_rd32(sec + (cluster % 128) * 4) & 0x0fffffffU) < 0x0ffffff8U)
            return -22;
    }
    *cluster_out = cluster;
    return 0;
}

/* Close every file a program holds, sector grants included, on exit or failed
 * entry. A custom kernel launcher that abandons a pending handoff must do the
 * same. */
void arm64_close_user_files(uint64_t root)
{
    if (!root) return;
    for (int i = 3; i < SVC_MAX_FDS; i++)
        if (g_svc_fds[i].used && g_svc_fds[i].owner_root == root) svc_fd_close(i);
}

/* Called by the kernel after recording a handoff. */
int64_t arm64_preopen_fat32_sector(uint64_t root, const uint8_t key[11],
                                   uint64_t lba, uint32_t size)
{
    if (!root || root != arm64_recorded_user_root || !arm64_user_as_find(root)) return -1;
    if (!key || !size || size > 512 || key[0] == ' ') return -22;
    for (unsigned i = 0; i < 11; i++) {
        uint8_t c = key[i];
        if (c != ' ' && c != '_' && !(c >= 'A' && c <= 'Z') && !(c >= '0' && c <= '9'))
            return -22;
    }
    int fd = svc_fd_alloc();
    if (fd < 0) return -24;
    for (int i = 3; i < SVC_MAX_FDS; i++)
        if (g_svc_fds[i].used && g_svc_fds[i].grant_root) return -16;
    uint32_t cluster;
    int64_t rc = svc_fat32_grant_validate(key, lba, size, &cluster);
    if (rc) return rc;
    __builtin_memset(&g_svc_fds[fd], 0, sizeof(g_svc_fds[fd]));
    g_svc_fds[fd].owner_root = root;
    g_svc_fds[fd].grant_root = root;
    g_svc_fds[fd].grant_base = g_arm_virtio_blk_mmio_base;
    g_svc_fds[fd].grant_lba = lba;
    __builtin_memcpy(g_svc_fds[fd].grant_key, key, 11);
    g_svc_fds[fd].ram_index = -1;
    g_svc_fds[fd].cluster = cluster;
    g_svc_fds[fd].size = size;
    g_svc_fds[fd].writable = SVC_O_RDWR;
    g_svc_fds[fd].used = 1;
    return fd;
}

static int64_t svc_fat32_grant_write(int fd, uint64_t user, uint64_t count)
{
    uint32_t size = g_svc_fds[fd].size, offset = g_svc_fds[fd].offset;
    if (offset >= size || count > size - offset) return -27;
    if (g_svc_fds[fd].grant_base != g_arm_virtio_blk_mmio_base) return -19;
    uint64_t lba = g_svc_fds[fd].grant_lba;
    uint32_t cluster;
    int64_t rc = svc_fat32_grant_validate(g_svc_fds[fd].grant_key, lba, size, &cluster);
    if (rc) return rc;
    if (cluster != g_svc_fds[fd].cluster) return -5;
    uint8_t sector[512];
    if (!_simpleos_blk_read_sector(lba, sector)) return -5;
    if (svc_user_memcpy_from(sector + offset, user, count) != count) return -14;
    rc = simpleos_nvme_write_sector(0, lba, (uintptr_t)sector);
    if (rc) return rc;
    /* Ordinary opens may already hold a copy of this file. */
    for (int i = 3; i < SVC_MAX_FDS; i++) {
        if (g_svc_fds[i].used && g_svc_fds[i].cluster == cluster && g_svc_fds[i].bounce) {
            free(g_svc_fds[i].bounce);
            g_svc_fds[i].bounce = NULL;
        }
    }
    g_svc_fds[fd].offset += (uint32_t)count;
    return (int64_t)count;
}
