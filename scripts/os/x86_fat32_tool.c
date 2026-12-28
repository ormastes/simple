/*
 * Minimal self-contained FAT32 image tool (C99, POSIX/stdlib only).
 *
 * Fallback for hosts without mtools (mmd/mcopy/mdir), such as Linux aarch64 CI
 * workers with mkfs.vfat/mkfs.fat only. Replaces scripts/os/x86_fat32_tool.py
 * to satisfy scripts/check/check-repo-hygiene.shs.
 *
 * Usage:
 *   x86_fat32_tool mkdir <img[@@offset]> <path> [<path> ...]
 *   x86_fat32_tool put   <img[@@offset]> <src_file_or_dash> <dst_path>
 *   x86_fat32_tool ls    <img[@@offset]> <path>
 *   x86_fat32_tool get   <img[@@offset]> <src_path> <dst_file>
 */

#define _FILE_OFFSET_BITS 64
#define _POSIX_C_SOURCE 200809L

#include <ctype.h>
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    EOC = 0x0FFFFFFFU,
    EOC_MIN = 0x0FFFFFF8U,
    ATTR_VOLUME_ID = 0x08U,
    ATTR_DIR = 0x10U,
    ATTR_ARCHIVE = 0x20U,
    ATTR_LFN = 0x0FU,
    LFN_MAX_PARTS = 20,
    LFN_PART_CHARS = 13,
    LFN_MAX_CHARS = LFN_MAX_PARTS * LFN_PART_CHARS,
};

struct fat32 {
    FILE *f;
    uint64_t offset;
    uint32_t bps;
    uint32_t spc;
    uint32_t reserved;
    uint32_t num_fats;
    uint32_t tot_sec32;
    uint32_t fat_sz32;
    uint32_t root_clus;
    uint32_t cluster_size;
    uint64_t fat_start;
    uint64_t data_start;
    uint32_t max_clus;
};

struct dir_entry {
    char name[LFN_MAX_CHARS + 1];
    char short_name[13];
    uint8_t short_raw[11];
    uint8_t attr;
    uint32_t clus;
    uint32_t size;
    uint64_t pos;
};

struct dir_list {
    struct dir_entry *items;
    size_t len;
    size_t cap;
};

struct u32_vec {
    uint32_t *items;
    size_t len;
    size_t cap;
};

struct path_parts {
    char **items;
    size_t len;
    size_t cap;
    char *buf;
};

static void die(const char *msg)
{
    fprintf(stderr, "%s\n", msg);
    exit(1);
}

static void die_usage(void)
{
    fprintf(stderr,
        "Usage:\n"
        "  x86_fat32_tool mkdir <img[@@offset]> <path> [<path> ...]\n"
        "  x86_fat32_tool put   <img[@@offset]> <src_file_or_dash> <dst_path>\n"
        "  x86_fat32_tool ls    <img[@@offset]> <path>\n"
        "  x86_fat32_tool get   <img[@@offset]> <src_path> <dst_file>\n");
    exit(2);
}

static void *xmalloc(size_t n)
{
    void *p = malloc(n ? n : 1);
    if (!p)
        die("out of memory");
    return p;
}

static void *xcalloc(size_t nmemb, size_t size)
{
    void *p = calloc(nmemb ? nmemb : 1, size ? size : 1);
    if (!p)
        die("out of memory");
    return p;
}

static void *xrealloc(void *ptr, size_t n)
{
    void *p = realloc(ptr, n ? n : 1);
    if (!p)
        die("out of memory");
    return p;
}

static uint16_t read_le16(const uint8_t *p)
{
    return (uint16_t)((uint16_t)p[0] | ((uint16_t)p[1] << 8));
}

static uint32_t read_le32(const uint8_t *p)
{
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static void write_le16(uint8_t *p, uint16_t v)
{
    p[0] = (uint8_t)(v & 0xFFU);
    p[1] = (uint8_t)((v >> 8) & 0xFFU);
}

static void write_le32(uint8_t *p, uint32_t v)
{
    p[0] = (uint8_t)(v & 0xFFU);
    p[1] = (uint8_t)((v >> 8) & 0xFFU);
    p[2] = (uint8_t)((v >> 16) & 0xFFU);
    p[3] = (uint8_t)((v >> 24) & 0xFFU);
}

static void seek_abs(FILE *f, uint64_t pos)
{
    if (fseeko(f, (off_t)pos, SEEK_SET) != 0)
        die("fseeko failed");
}

static void read_exact(FILE *f, void *buf, size_t len)
{
    if (len == 0)
        return;
    if (fread(buf, 1, len, f) != len)
        die("short read from image");
}

static void write_exact(FILE *f, const void *buf, size_t len)
{
    if (len == 0)
        return;
    if (fwrite(buf, 1, len, f) != len)
        die("short write to image");
}

static char *split_img_offset(const char *spec, uint64_t *offset_out)
{
    const char *last = NULL;
    const char *p = spec;
    while ((p = strstr(p, "@@")) != NULL) {
        last = p;
        p += 2;
    }
    if (!last) {
        size_t len = strlen(spec);
        char *path = (char *)xmalloc(len + 1);
        memcpy(path, spec, len + 1);
        *offset_out = 0;
        return path;
    }
    const char *off_str = last + 2;
    if (*off_str == '\0')
        die("missing offset after @@");
    errno = 0;
    char *end = NULL;
    unsigned long long off = strtoull(off_str, &end, 0);
    if (errno != 0 || !end || *end != '\0')
        die("invalid offset after @@");
    size_t len = (size_t)(last - spec);
    char *path = (char *)xmalloc(len + 1);
    memcpy(path, spec, len);
    path[len] = '\0';
    *offset_out = (uint64_t)off;
    return path;
}

static struct path_parts norm_path(const char *p)
{
    struct path_parts out = {0};
    if (p[0] == ':' && p[1] == ':')
        p += 2;
    size_t len = strlen(p);
    out.buf = (char *)xmalloc(len + 1);
    for (size_t i = 0; i < len; i++)
        out.buf[i] = (p[i] == '\\') ? '/' : p[i];
    out.buf[len] = '\0';

    char *cur = out.buf;
    while (*cur) {
        while (*cur == '/')
            cur++;
        if (!*cur)
            break;
        char *start = cur;
        while (*cur && *cur != '/')
            cur++;
        if (*cur == '/') {
            *cur = '\0';
            cur++;
        }
        if (out.len == out.cap) {
            out.cap = out.cap ? out.cap * 2 : 8;
            out.items = (char **)xrealloc(out.items, out.cap * sizeof(char *));
        }
        out.items[out.len++] = start;
    }
    return out;
}

static void free_path_parts(struct path_parts *parts)
{
    free(parts->items);
    free(parts->buf);
    memset(parts, 0, sizeof(*parts));
}

static int valid_83_char(unsigned char ch)
{
    if ((ch >= 'A' && ch <= 'Z') || (ch >= '0' && ch <= '9'))
        return 1;
    return strchr("!#$%&'()-@^_`{}~", (int)ch) != NULL;
}

static void to_83(const char *name, uint8_t out[11])
{
    memset(out, ' ', 11);
    if (strcmp(name, ".") == 0) {
        out[0] = '.';
        return;
    }
    if (strcmp(name, "..") == 0) {
        out[0] = '.';
        out[1] = '.';
        return;
    }
    const char *dot = strrchr(name, '.');
    size_t base_len = dot ? (size_t)(dot - name) : strlen(name);
    const char *ext = dot ? (dot + 1) : "";
    size_t ext_len = strlen(ext);
    if (base_len == 0) {
        fprintf(stderr, "invalid FAT 8.3 name: %s\n", name);
        exit(1);
    }
    if (base_len > 8)
        base_len = 8;
    if (ext_len > 3)
        ext_len = 3;
    for (size_t i = 0; i < base_len; i++) {
        unsigned char c = (unsigned char)toupper((unsigned char)name[i]);
        if (!valid_83_char(c)) {
            fprintf(stderr, "invalid FAT 8.3 char '%c' in %s\n", c, name);
            exit(1);
        }
        out[i] = c;
    }
    for (size_t i = 0; i < ext_len; i++) {
        unsigned char c = (unsigned char)toupper((unsigned char)ext[i]);
        if (!valid_83_char(c)) {
            fprintf(stderr, "invalid FAT 8.3 char '%c' in %s\n", c, name);
            exit(1);
        }
        out[8 + i] = c;
    }
}

static void trim_83_part(const uint8_t *raw, size_t n, char *out)
{
    size_t end = n;
    while (end > 0 && raw[end - 1] == ' ')
        end--;
    for (size_t i = 0; i < end; i++) {
        unsigned char c = raw[i];
        out[i] = (c < 128) ? (char)c : '?';
    }
    out[end] = '\0';
}

static void from_83(const uint8_t raw[11], char out[13])
{
    char base[9];
    char ext[4];
    trim_83_part(raw, 8, base);
    trim_83_part(raw + 8, 3, ext);
    if (ext[0] != '\0')
        snprintf(out, 13, "%s.%s", base, ext);
    else
        snprintf(out, 13, "%s", base);
}

static int str_eq_ci(const char *a, const char *b)
{
    while (*a && *b) {
        if (toupper((unsigned char)*a) != toupper((unsigned char)*b))
            return 0;
        a++;
        b++;
    }
    return *a == *b;
}

static struct fat32 fat32_open(const char *path, uint64_t offset, int writable)
{
    struct fat32 fs = {0};
    fs.offset = offset;
    fs.f = fopen(path, writable ? "r+b" : "rb");
    if (!fs.f) {
        fprintf(stderr, "cannot open %s: %s\n", path, strerror(errno));
        exit(1);
    }
    seek_abs(fs.f, offset);
    uint8_t bpb[512];
    if (fread(bpb, 1, sizeof(bpb), fs.f) != sizeof(bpb))
        die("image shorter than 512 bytes");
    fs.bps = read_le16(bpb + 11);
    fs.spc = bpb[13];
    fs.reserved = read_le16(bpb + 14);
    fs.num_fats = bpb[16];
    fs.tot_sec32 = read_le32(bpb + 32);
    fs.fat_sz32 = read_le32(bpb + 36);
    fs.root_clus = read_le32(bpb + 44);
    if (fs.bps == 0 || fs.spc == 0 || fs.num_fats == 0 ||
        fs.fat_sz32 == 0 || fs.root_clus < 2) {
        die("not a valid FAT32 volume");
    }
    uint64_t meta_secs = (uint64_t)fs.reserved + (uint64_t)fs.num_fats * fs.fat_sz32;
    if (fs.tot_sec32 <= meta_secs)
        die("invalid FAT32 sector geometry");
    fs.cluster_size = fs.bps * fs.spc;
    fs.fat_start = fs.offset + (uint64_t)fs.reserved * fs.bps;
    fs.data_start = fs.fat_start + (uint64_t)fs.num_fats * fs.fat_sz32 * fs.bps;
    uint64_t data_secs = (uint64_t)fs.tot_sec32 - meta_secs;
    fs.max_clus = (uint32_t)(data_secs / fs.spc) + 1U;
    return fs;
}

static void fat32_close(struct fat32 *fs)
{
    if (fs->f) {
        if (fclose(fs->f) != 0)
            die("fclose failed");
        fs->f = NULL;
    }
}

static uint64_t fat32_clus_off(const struct fat32 *fs, uint32_t clus)
{
    return fs->data_start + (uint64_t)(clus - 2U) * fs->cluster_size;
}

static uint32_t fat32_read_fat(struct fat32 *fs, uint32_t clus)
{
    uint8_t buf[4];
    seek_abs(fs->f, fs->fat_start + (uint64_t)clus * 4U);
    read_exact(fs->f, buf, 4);
    return read_le32(buf) & 0x0FFFFFFFU;
}

static void fat32_write_fat(struct fat32 *fs, uint32_t clus, uint32_t val)
{
    val &= 0x0FFFFFFFU;
    for (uint32_t i = 0; i < fs->num_fats; i++) {
        uint64_t pos = fs->fat_start +
                       (uint64_t)i * fs->fat_sz32 * fs->bps +
                       (uint64_t)clus * 4U;
        uint8_t buf[4];
        seek_abs(fs->f, pos);
        read_exact(fs->f, buf, 4);
        uint32_t cur = read_le32(buf);
        write_le32(buf, (cur & 0xF0000000U) | val);
        seek_abs(fs->f, pos);
        write_exact(fs->f, buf, 4);
    }
}

static uint32_t fat32_alloc_cluster(struct fat32 *fs, int zero)
{
    for (uint32_t c = 2; c <= fs->max_clus; c++) {
        if (fat32_read_fat(fs, c) == 0) {
            fat32_write_fat(fs, c, EOC);
            if (zero) {
                uint8_t *z = (uint8_t *)xcalloc(fs->cluster_size, 1);
                seek_abs(fs->f, fat32_clus_off(fs, c));
                write_exact(fs->f, z, fs->cluster_size);
                free(z);
            }
            return c;
        }
    }
    die("FAT32 image out of free clusters");
    return 0;
}

static int u32_vec_contains(const struct u32_vec *v, uint32_t x)
{
    for (size_t i = 0; i < v->len; i++) {
        if (v->items[i] == x)
            return 1;
    }
    return 0;
}

static struct u32_vec fat32_chain(struct fat32 *fs, uint32_t start)
{
    struct u32_vec v = {0};
    uint32_t c = start;
    while (c >= 2U && c <= fs->max_clus && !u32_vec_contains(&v, c)) {
        if (v.len == v.cap) {
            v.cap = v.cap ? v.cap * 2 : 16;
            v.items = (uint32_t *)xrealloc(v.items, v.cap * sizeof(uint32_t));
        }
        v.items[v.len++] = c;
        uint32_t nxt = fat32_read_fat(fs, c);
        if (nxt >= EOC_MIN || nxt < 2U)
            break;
        c = nxt;
    }
    return v;
}

static void fat32_free_chain(struct fat32 *fs, uint32_t start)
{
    struct u32_vec ch = fat32_chain(fs, start);
    for (size_t i = 0; i < ch.len; i++)
        fat32_write_fat(fs, ch.items[i], 0);
    free(ch.items);
}

static void decode_lfn_part(const uint8_t ent[32], char out[LFN_PART_CHARS + 1])
{
    static const uint8_t offsets[LFN_PART_CHARS] = {
        1, 3, 5, 7, 9, 14, 16, 18, 20, 22, 24, 28, 30
    };
    size_t n = 0;
    for (size_t i = 0; i < LFN_PART_CHARS; i++) {
        uint16_t ch = read_le16(ent + offsets[i]);
        if (ch == 0x0000U || ch == 0xFFFFU)
            break;
        out[n++] = (ch < 128U) ? (char)ch : '?';
    }
    out[n] = '\0';
}

static void dir_list_push(struct dir_list *list, const struct dir_entry *e)
{
    if (list->len == list->cap) {
        list->cap = list->cap ? list->cap * 2 : 16;
        list->items = (struct dir_entry *)xrealloc(
            list->items, list->cap * sizeof(struct dir_entry));
    }
    list->items[list->len++] = *e;
}

static struct dir_list fat32_read_dir(struct fat32 *fs, uint32_t dir_clus)
{
    struct dir_list out = {0};
    struct u32_vec ch = fat32_chain(fs, dir_clus);
    uint8_t *buf = (uint8_t *)xmalloc(fs->cluster_size);
    char lfn_parts[LFN_MAX_PARTS + 1][LFN_PART_CHARS + 1];
    uint8_t lfn_present[LFN_MAX_PARTS + 1];
    memset(lfn_present, 0, sizeof(lfn_present));

    for (size_t ci = 0; ci < ch.len; ci++) {
        uint64_t base = fat32_clus_off(fs, ch.items[ci]);
        seek_abs(fs->f, base);
        read_exact(fs->f, buf, fs->cluster_size);
        for (uint32_t off = 0; off + 32U <= fs->cluster_size; off += 32U) {
            const uint8_t *ent = buf + off;
            uint8_t first = ent[0];
            if (first == 0x00U) {
                free(buf);
                free(ch.items);
                return out;
            }
            if (first == 0xE5U) {
                memset(lfn_present, 0, sizeof(lfn_present));
                continue;
            }
            uint8_t attr = ent[11];
            if (attr == ATTR_LFN) {
                unsigned order = first & 0x3FU;
                if (order >= 1U && order <= LFN_MAX_PARTS) {
                    decode_lfn_part(ent, lfn_parts[order]);
                    lfn_present[order] = 1;
                }
                continue;
            }
            if (attr & ATTR_VOLUME_ID) {
                memset(lfn_present, 0, sizeof(lfn_present));
                continue;
            }

            struct dir_entry de;
            memset(&de, 0, sizeof(de));
            memcpy(de.short_raw, ent, 11);
            from_83(de.short_raw, de.short_name);
            int has_lfn = 0;
            size_t pos = 0;
            for (unsigned order = 1; order <= LFN_MAX_PARTS; order++) {
                if (lfn_present[order]) {
                    has_lfn = 1;
                    size_t plen = strlen(lfn_parts[order]);
                    if (pos + plen < sizeof(de.name)) {
                        memcpy(de.name + pos, lfn_parts[order], plen);
                        pos += plen;
                    }
                }
            }
            de.name[pos] = '\0';
            if (!has_lfn)
                snprintf(de.name, sizeof(de.name), "%s", de.short_name);
            memset(lfn_present, 0, sizeof(lfn_present));

            uint32_t clus_hi = read_le16(ent + 20);
            uint32_t clus_lo = read_le16(ent + 26);
            de.attr = attr;
            de.clus = (clus_hi << 16) | clus_lo;
            de.size = read_le32(ent + 28);
            de.pos = base + off;
            dir_list_push(&out, &de);
        }
    }

    free(buf);
    free(ch.items);
    return out;
}

static int fat32_find_entry(struct fat32 *fs, uint32_t dir_clus,
                            const char *name, struct dir_entry *out)
{
    struct dir_list entries = fat32_read_dir(fs, dir_clus);
    int found = 0;
    for (size_t i = 0; i < entries.len; i++) {
        if (str_eq_ci(entries.items[i].name, name) ||
            str_eq_ci(entries.items[i].short_name, name)) {
            if (out)
                *out = entries.items[i];
            found = 1;
            break;
        }
    }
    free(entries.items);
    return found;
}

static uint64_t fat32_find_dir_slot(struct fat32 *fs, uint32_t dir_clus)
{
    struct u32_vec ch = fat32_chain(fs, dir_clus);
    if (ch.len == 0) {
        free(ch.items);
        die("invalid empty directory chain");
    }
    uint8_t *buf = (uint8_t *)xmalloc(fs->cluster_size);
    for (size_t ci = 0; ci < ch.len; ci++) {
        uint64_t base = fat32_clus_off(fs, ch.items[ci]);
        seek_abs(fs->f, base);
        read_exact(fs->f, buf, fs->cluster_size);
        for (uint32_t off = 0; off + 32U <= fs->cluster_size; off += 32U) {
            if (buf[off] == 0x00U || buf[off] == 0xE5U) {
                free(buf);
                free(ch.items);
                return base + off;
            }
        }
    }
    uint32_t last = ch.items[ch.len - 1];
    free(buf);
    free(ch.items);
    uint32_t nc = fat32_alloc_cluster(fs, 1);
    fat32_write_fat(fs, last, nc);
    return fat32_clus_off(fs, nc);
}

static void fat32_write_dir_entry(struct fat32 *fs, uint64_t pos,
                                  const char *name, uint8_t attr,
                                  uint32_t clus, uint32_t size)
{
    uint8_t ent[32];
    memset(ent, 0, sizeof(ent));
    to_83(name, ent);
    ent[11] = attr;
    write_le16(ent + 20, (uint16_t)((clus >> 16) & 0xFFFFU));
    write_le16(ent + 26, (uint16_t)(clus & 0xFFFFU));
    write_le32(ent + 28, size);
    seek_abs(fs->f, pos);
    write_exact(fs->f, ent, sizeof(ent));
}

static uint32_t fat32_ensure_dir(struct fat32 *fs, char **parts, size_t count)
{
    uint32_t clus = fs->root_clus;
    for (size_t i = 0; i < count; i++) {
        struct dir_entry e;
        if (fat32_find_entry(fs, clus, parts[i], &e)) {
            if (!(e.attr & ATTR_DIR)) {
                fprintf(stderr, "not a directory: %s\n", parts[i]);
                exit(1);
            }
            clus = e.clus;
            continue;
        }
        uint32_t nc = fat32_alloc_cluster(fs, 1);
        uint64_t base = fat32_clus_off(fs, nc);
        fat32_write_dir_entry(fs, base, ".", ATTR_DIR, nc, 0);
        uint32_t parent = (clus == fs->root_clus) ? 0U : clus;
        fat32_write_dir_entry(fs, base + 32U, "..", ATTR_DIR, parent, 0);
        uint64_t slot = fat32_find_dir_slot(fs, clus);
        fat32_write_dir_entry(fs, slot, parts[i], ATTR_DIR, nc, 0);
        clus = nc;
    }
    return clus;
}

static void fat32_put_file(struct fat32 *fs, const struct path_parts *dst,
                           const uint8_t *data, size_t len)
{
    if (dst->len == 0)
        die("empty destination path");
    if (len > 0xFFFFFFFFU)
        die("file too large for FAT32");
    uint32_t parent = fat32_ensure_dir(fs, dst->items, dst->len - 1);
    const char *name = dst->items[dst->len - 1];
    struct dir_entry existing;
    uint64_t slot = 0;
    if (fat32_find_entry(fs, parent, name, &existing)) {
        if (existing.attr & ATTR_DIR) {
            fprintf(stderr, "destination is a directory: %s\n", name);
            exit(1);
        }
        if (existing.clus >= 2U)
            fat32_free_chain(fs, existing.clus);
        slot = existing.pos;
    } else {
        slot = fat32_find_dir_slot(fs, parent);
    }

    uint32_t first_clus = 0;
    uint32_t prev = 0;
    for (size_t i = 0; i < len; i += fs->cluster_size) {
        size_t chunk = len - i;
        if (chunk > fs->cluster_size)
            chunk = fs->cluster_size;
        uint32_t nc = fat32_alloc_cluster(fs, 1);
        seek_abs(fs->f, fat32_clus_off(fs, nc));
        write_exact(fs->f, data + i, chunk);
        if (first_clus == 0)
            first_clus = nc;
        else
            fat32_write_fat(fs, prev, nc);
        prev = nc;
    }
    fat32_write_dir_entry(fs, slot, name, ATTR_ARCHIVE, first_clus, (uint32_t)len);
}

static uint8_t *read_stream_all(FILE *f, size_t *len_out)
{
    size_t cap = 4096;
    size_t len = 0;
    uint8_t *buf = (uint8_t *)xmalloc(cap);
    for (;;) {
        if (len == cap) {
            cap *= 2;
            buf = (uint8_t *)xrealloc(buf, cap);
        }
        size_t n = fread(buf + len, 1, cap - len, f);
        len += n;
        if (n == 0) {
            if (ferror(f)) {
                free(buf);
                die("error reading input");
            }
            break;
        }
    }
    *len_out = len;
    return buf;
}

static int cmd_mkdir(const char *img_path, uint64_t offset, int argc, char **argv)
{
    struct fat32 fs = fat32_open(img_path, offset, 1);
    for (int i = 3; i < argc; i++) {
        struct path_parts parts = norm_path(argv[i]);
        (void)fat32_ensure_dir(&fs, parts.items, parts.len);
        free_path_parts(&parts);
    }
    fat32_close(&fs);
    return 0;
}

static int cmd_put(const char *img_path, uint64_t offset, int argc, char **argv)
{
    if (argc != 5) {
        fprintf(stderr, "put requires <img[@@offset]> <src_or_dash> <dst>\n");
        return 2;
    }
    const char *src = argv[3];
    const char *dst = argv[4];
    size_t len = 0;
    uint8_t *data = NULL;
    if (strcmp(src, "-") == 0) {
        data = read_stream_all(stdin, &len);
    } else {
        FILE *in = fopen(src, "rb");
        if (!in) {
            fprintf(stderr, "cannot open %s: %s\n", src, strerror(errno));
            return 1;
        }
        data = read_stream_all(in, &len);
        fclose(in);
    }
    struct path_parts parts = norm_path(dst);
    struct fat32 fs = fat32_open(img_path, offset, 1);
    fat32_put_file(&fs, &parts, data, len);
    fat32_close(&fs);
    free_path_parts(&parts);
    free(data);
    return 0;
}

static int cmd_get(const char *img_path, uint64_t offset, int argc, char **argv)
{
    if (argc != 5) {
        fprintf(stderr, "get requires <img[@@offset]> <src> <dst>\n");
        return 2;
    }
    const char *src = argv[3];
    const char *dst = argv[4];
    struct path_parts parts = norm_path(src);
    if (parts.len == 0) {
        free_path_parts(&parts);
        die("empty source path");
    }
    struct fat32 fs = fat32_open(img_path, offset, 0);
    uint32_t clus = fs.root_clus;
    struct dir_entry e;
    for (size_t i = 0; i < parts.len - 1; i++) {
        if (!fat32_find_entry(&fs, clus, parts.items[i], &e) || !(e.attr & ATTR_DIR)) {
            fprintf(stderr, "not found: %s\n", src);
            fat32_close(&fs);
            free_path_parts(&parts);
            return 1;
        }
        clus = e.clus;
    }
    if (!fat32_find_entry(&fs, clus, parts.items[parts.len - 1], &e) || (e.attr & ATTR_DIR)) {
        fprintf(stderr, "not found: %s\n", src);
        fat32_close(&fs);
        free_path_parts(&parts);
        return 1;
    }
    FILE *out = fopen(dst, "wb");
    if (!out) {
        fprintf(stderr, "cannot open %s: %s\n", dst, strerror(errno));
        fat32_close(&fs);
        free_path_parts(&parts);
        return 1;
    }
    if (e.clus >= 2U && e.size > 0) {
        uint8_t *buf = (uint8_t *)xmalloc(fs.cluster_size);
        struct u32_vec ch = fat32_chain(&fs, e.clus);
        uint32_t rem = e.size;
        for (size_t i = 0; i < ch.len && rem > 0; i++) {
            uint32_t take = (rem < fs.cluster_size) ? rem : fs.cluster_size;
            seek_abs(fs.f, fat32_clus_off(&fs, ch.items[i]));
            read_exact(fs.f, buf, take);
            write_exact(out, buf, take);
            rem -= take;
        }
        free(ch.items);
        free(buf);
    }
    if (fclose(out) != 0)
        die("fclose output failed");
    fat32_close(&fs);
    free_path_parts(&parts);
    return 0;
}

static int cmd_ls(const char *img_path, uint64_t offset, int argc, char **argv)
{
    (void)argc;
    const char *path = argv[3];
    struct path_parts parts = norm_path(path);
    struct fat32 fs = fat32_open(img_path, offset, 0);
    uint32_t clus = fs.root_clus;
    for (size_t i = 0; i < parts.len; i++) {
        struct dir_entry e;
        if (!fat32_find_entry(&fs, clus, parts.items[i], &e) || !(e.attr & ATTR_DIR)) {
            fprintf(stderr, "not found: %s\n", path);
            fat32_close(&fs);
            free_path_parts(&parts);
            return 1;
        }
        clus = e.clus;
    }
    struct dir_list entries = fat32_read_dir(&fs, clus);
    for (size_t i = 0; i < entries.len; i++) {
        char base[9];
        char ext[4];
        char tag[16];
        trim_83_part(entries.items[i].short_raw, 8, base);
        trim_83_part(entries.items[i].short_raw + 8, 3, ext);
        if (entries.items[i].attr & ATTR_DIR)
            snprintf(tag, sizeof(tag), "<DIR>");
        else
            snprintf(tag, sizeof(tag), "%u", entries.items[i].size);
        printf("%-8s %-3s %12s %s\n", base, ext, tag, entries.items[i].name);
    }
    free(entries.items);
    fat32_close(&fs);
    free_path_parts(&parts);
    return 0;
}

int main(int argc, char **argv)
{
    if (argc < 4)
        die_usage();
    const char *cmd = argv[1];
    uint64_t offset = 0;
    char *img_path = split_img_offset(argv[2], &offset);
    int rc = 2;
    if (strcmp(cmd, "mkdir") == 0)
        rc = cmd_mkdir(img_path, offset, argc, argv);
    else if (strcmp(cmd, "put") == 0)
        rc = cmd_put(img_path, offset, argc, argv);
    else if (strcmp(cmd, "get") == 0)
        rc = cmd_get(img_path, offset, argc, argv);
    else if (strcmp(cmd, "ls") == 0)
        rc = cmd_ls(img_path, offset, argc, argv);
    else
        fprintf(stderr, "unknown command: %s\n", cmd);
    free(img_path);
    return rc;
}
