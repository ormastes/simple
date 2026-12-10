/*
 * Dependency-free FAT32 EFI System Partition (ESP) builder for SimpleOS.
 *
 * Reuses the spec-compliant FAT32 formatter, LFN directory writer, FSInfo
 * initializer, and cluster read-back verifier in make_os_disk_support.inc.c
 * so scripts/os/build-simpleos-aarch64-efi-esp.shs does not require mtools
 * or a network-installed pyfatfs virtualenv.
 */

#define _POSIX_C_SOURCE 200809L

#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdarg.h>
#include <stdbool.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/types.h>
#ifdef _WIN32
#include <direct.h>
#endif

enum {
    SECTOR_SIZE = 512,
    DEFAULT_TOTAL_SECTORS = 131072, /* 64 MiB */
    RESERVED_SECTORS = 32,
    FAT_COUNT = 1,
    ROOT_CLUSTER = 2,
    DIRECTORY_BYTES = 4096,
    DIRECTORY_ENTRY_CAPACITY = DIRECTORY_BYTES / 32,
    FAT32_MIN_DATA_CLUSTERS = 65525,
    SIMPLEOS_REPLACE_DESCRIPTOR_SECTOR = 2,
    SIMPLEOS_REPLACE_JOURNAL_START = 16,
    SIMPLEOS_REPLACE_JOURNAL_SECTORS = 16,
};

struct bytes {
    unsigned char *data;
    size_t len;
};

#include "make_os_disk_support.inc.c"

static struct bytes require_nonempty_input(const char *path, const char *label)
{
    struct bytes b = read_file(path);
    if (!b.data || b.len == 0)
        die(label);
    return b;
}

int main(int argc, char **argv)
{
    if (argc != 7) {
        die("usage: build_fat32_esp ESP_IMG ESP_MB BOOTAA64_EFI KERNEL_ELF LIMINE_CONF STARTUP_NSH");
    }

    const char *esp_path = argv[1];
    const char *esp_mb = argv[2];
    const char *bootaa64_path = argv[3];
    const char *kernel_path = argv[4];
    const char *limine_path = argv[5];
    const char *startup_path = argv[6];

    struct bytes bootaa64 = require_nonempty_input(bootaa64_path, "missing or empty BOOTAA64.EFI");
    struct bytes kernel = require_nonempty_input(kernel_path, "missing or empty kernel.elf");
    struct bytes limine = require_nonempty_input(limine_path, "missing or empty limine.conf");
    struct bytes startup = require_nonempty_input(startup_path, "missing or empty startup.nsh");

    init_geometry(esp_mb);
    g_image_size = (size_t)g_total_sectors * SECTOR_SIZE;
    g_image = (unsigned char *)xcalloc(g_image_size, 1);
    g_fat = (uint32_t *)xcalloc(g_fat_entry_count, sizeof(uint32_t));
    g_fat[0] = 0x0ffffff8U;
    g_fat[1] = 0x0fffffffU;
    g_fat[ROOT_CLUSTER] = 0x0fffffffU;
    reserve_root_directory();

    int efi_cluster = alloc_directory();
    int efi_boot_cluster = alloc_directory();
    int boot_cluster = alloc_directory();

    int bootaa64_cluster = alloc_clusters(bootaa64.data, bootaa64.len);
    int kernel_cluster = alloc_clusters(kernel.data, kernel.len);
    int limine_cluster = alloc_clusters(limine.data, limine.len);
    int startup_cluster = alloc_clusters(startup.data, startup.len);

    unsigned char root[DIRECTORY_BYTES] = {0};
    unsigned char efi_dir[DIRECTORY_BYTES] = {0};
    unsigned char efi_boot_dir[DIRECTORY_BYTES] = {0};
    unsigned char boot_dir[DIRECTORY_BYTES] = {0};
    int root_n = 0, efi_n = 0, efi_boot_n = 0, boot_n = 0;

    put_dir_entry(root, &root_n, "SIMPLEOS   ", 0, 0, 0x08);
    put_dir_entry(root, &root_n, "EFI        ", efi_cluster, 0, 0x10);
    put_named_dir_entry(root, &root_n, "BOOT       ", "boot", boot_cluster, 0, 0x10);
    put_named_dir_entry(root, &root_n, "LIMINE  CNF", "limine.conf",
                        limine_cluster, limine.len, 0x20);
    put_named_dir_entry(root, &root_n, "STARTUP NSH", "startup.nsh",
                        startup_cluster, startup.len, 0x20);

    put_dot_entries(efi_dir, &efi_n, efi_cluster, 0);
    put_dir_entry(efi_dir, &efi_n, "BOOT       ", efi_boot_cluster, 0, 0x10);

    put_dot_entries(efi_boot_dir, &efi_boot_n, efi_boot_cluster, efi_cluster);
    put_named_dir_entry(efi_boot_dir, &efi_boot_n, "BOOTAA64EFI", "BOOTAA64.EFI",
                        bootaa64_cluster, bootaa64.len, 0x20);

    put_dot_entries(boot_dir, &boot_n, boot_cluster, 0);
    put_named_dir_entry(boot_dir, &boot_n, "KERNEL  ELF", "kernel.elf",
                        kernel_cluster, kernel.len, 0x20);

    write_directory(ROOT_CLUSTER, root, root_n);
    write_directory(efi_cluster, efi_dir, efi_n);
    write_directory(efi_boot_cluster, efi_boot_dir, efi_boot_n);
    write_directory(boot_cluster, boot_dir, boot_n);

    require_cluster_bytes(bootaa64_cluster, bootaa64, "VERIFY FAILED: /EFI/BOOT/BOOTAA64.EFI");
    require_cluster_bytes(kernel_cluster, kernel, "VERIFY FAILED: /boot/kernel.elf");
    require_cluster_bytes(limine_cluster, limine, "VERIFY FAILED: /limine.conf");
    require_cluster_bytes(startup_cluster, startup, "VERIFY FAILED: /startup.nsh");

    finish_fat32_image(esp_path);

    printf("[esp]   /EFI/BOOT/BOOTAA64.EFI  %zu bytes\n", bootaa64.len);
    printf("[esp]   /boot/kernel.elf  %zu bytes\n", kernel.len);
    printf("[esp]   /limine.conf  %zu bytes\n", limine.len);
    printf("[esp]   /startup.nsh  %zu bytes\n", startup.len);
    return 0;
}
