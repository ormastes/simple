/* Included by runtime_process_owned.c on Linux only. One broker owns one
 * grouped compiler attempt. The worker enters a fresh monitored cgroup
 * atomically in clone3, before its first instruction or execveat. */
#include "runtime_linux_cgroup_events_private.h"
#include <linux/magic.h>
#include <linux/memfd.h>
#include <linux/sched.h>
#include <errno.h>
#include <ctype.h>
#include <fcntl.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <poll.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/statfs.h>
#include <sys/statvfs.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#ifndef CGROUP2_SUPER_MAGIC
#define CGROUP2_SUPER_MAGIC 0x63677270
#endif
#ifndef AT_EMPTY_PATH
#define AT_EMPTY_PATH 0x1000
#endif
#ifndef F_ADD_SEALS
#define F_ADD_SEALS 1033
#define F_SEAL_SEAL 0x0001
#define F_SEAL_SHRINK 0x0002
#define F_SEAL_GROW 0x0004
#define F_SEAL_WRITE 0x0008
#endif
extern char **environ;

typedef struct {
    int active, collected, parent_fd, group_fd, pidfd;
    int stream_mode, stream_start_error, no_child_scope;
    char stream_root[4096],stream_identity[65];
    pid_t pid;
    char name[80];
    int64_t started_ms, timeout_ms, peak, current;
    int leader_reaped, tree_empty, timed_out, cancelled, exit_code, kill_pending;
    int residue_move, residue_done;
} RtLinuxGroup;

static RtLinuxGroup rt_linux_group = {0};

/* An explicit acquisition owns an EMPTY parent; the broker stays outside it.
 * Only this fresh parent's subtree_control may be changed. */
static struct {
    int active, root_fd, parent_fd;
    int64_t token;
    dev_t device;
    ino_t inode;
    char name[80], identity[65], attempt[4096];
} rt_lg_delegation;
static int64_t rt_lg_next_parent_token;

static int rt_lg_copy_text(const char *data, uint64_t len, char *out, size_t cap) {
    if (!data || !out || len == 0 || len >= cap || memchr(data, 0, (size_t)len))
        return 0;
    memcpy(out, data, (size_t)len); out[len] = 0; return 1;
}

static int rt_lg_read_fd(int fd, char *out, size_t cap) {
    if (fd < 0 || !out || cap < 2) return 0;
    ssize_t n = read(fd, out, cap - 1);
    if (n < 0) return 0;
    if (n == 0) { errno = ENODATA; return 0; }
    if (memchr(out, 0, (size_t)n)) { errno = EPROTO; return 0; }
    if ((size_t)n >= cap - 1) { errno = EOVERFLOW; return 0; }
    out[n] = 0; return 1;
}

static int rt_lg_read_at(int dir, const char *name, char *out, size_t cap) {
    int fd = openat(dir, name, O_RDONLY | O_CLOEXEC | O_NOFOLLOW);
    if (fd < 0) return 0;
    int ok = rt_lg_read_fd(fd, out, cap);
    close(fd); return ok;
}

static int rt_lg_write_at(int dir, const char *name, const char *data) {
    int fd = openat(dir, name, O_WRONLY | O_CLOEXEC | O_NOFOLLOW);
    if (fd < 0) return 0;
    size_t size = strlen(data);
    ssize_t written = write(fd, data, size);
    int saved = errno;
    int closed = close(fd);
    if (written != (ssize_t)size || closed != 0) { errno = saved ? saved : EIO; return 0; }
    return 1;
}

static int rt_lg_number(const char *text, int64_t *value) {
    if (!text || !value || !(*text >= '0' && *text <= '9')) return 0;
    uint64_t result = 0;
    const char *p = text;
    for (; *p >= '0' && *p <= '9'; p++) {
        if (result > (uint64_t)INT64_MAX / 10) return 0;
        result = result * 10 + (uint64_t)(*p - '0');
        if (result > INT64_MAX) return 0;
    }
    if (*p != 0 && !(*p == '\n' && p[1] == 0)) return 0;
    *value = (int64_t)result; return 1;
}

static int rt_lg_parent(void) {
    FILE *file = fopen("/proc/self/cgroup", "re");
    if (!file) return -1;
    char line[4096], path[4096]; int found = 0;
    while (fgets(line, sizeof(line), file)) {
        if (strncmp(line, "0::/", 4) == 0) {
            size_t n = strcspn(line + 3, "\r\n");
            if (n == 0 || n > sizeof(path) - 15) break;
            memcpy(path, "/sys/fs/cgroup", 14);
            memcpy(path + 14, line + 3, n); path[14 + n] = 0;
            found = 1; break;
        }
    }
    fclose(file);
    if (!found || strstr(path, "/../") || strstr(path, "/./")) return -1;
    int fd = open(path, O_RDONLY | O_DIRECTORY | O_CLOEXEC | O_NOFOLLOW);
    struct statfs fs;
    if (fd < 0) return -1;
    if (fstatfs(fd, &fs) != 0 || (unsigned long)fs.f_type != CGROUP2_SUPER_MAGIC) {
        close(fd); errno = ENOTSUP; return -1;
    }
    return fd;
}

/* V2 accepts only a canonical, fd-walkable absolute directory. Every
 * component is opened without following symlinks; textual prefixes are never
 * used as an ancestry proof. */
static int rt_lg_canonical_path(const char *path) {
    if (!path || path[0] != '/') return 0;
    if (path[1] == 0) return 1;
    if (path[strlen(path) - 1] == '/') return 0;
    const char *at = path + 1;
    while (*at) {
        const char *end = strchr(at, '/');
        size_t n = end ? (size_t)(end - at) : strlen(at);
        if (!n || (n == 1 && at[0] == '.') ||
            (n == 2 && at[0] == '.' && at[1] == '.') ||
            memchr(at, '\\', n)) return 0;
        at += n;
        if (*at == '/') { at++; if (!*at) return 0; }
    }
    return 1;
}

static int rt_lg_open_absolute_dir(const char *path) {
    if (!rt_lg_canonical_path(path)) { errno = EINVAL; return -1; }
    int current = open("/", O_RDONLY | O_DIRECTORY | O_CLOEXEC | O_NOFOLLOW);
    if (current < 0) return -1;
    const char *at = path + 1;
    while (*at) {
        const char *end = strchr(at, '/');
        size_t n = end ? (size_t)(end - at) : strlen(at);
        char component[NAME_MAX + 1];
        if (!n || n > NAME_MAX) { close(current); errno = ENAMETOOLONG; return -1; }
        memcpy(component, at, n); component[n] = 0;
        int next = openat(current, component, O_RDONLY | O_DIRECTORY | O_CLOEXEC | O_NOFOLLOW);
        int saved = errno; close(current); current = next; errno = saved;
        if (current < 0) return -1;
        at += n; if (*at == '/') at++;
    }
    return current;
}

static int rt_lg_read_proc_file(const char *file_name, char **contents, size_t *length) {
    const size_t cap = 1024 * 1024;
    int fd = open(file_name, O_RDONLY | O_CLOEXEC);
    if (fd < 0) return 0;
    char *data = malloc(cap + 1);
    if (!data) { close(fd); errno = ENOMEM; return 0; }
    size_t used = 0;
    while (used < cap) {
        ssize_t n = read(fd, data + used, cap - used);
        if (n < 0 && errno == EINTR) continue;
        if (n < 0) { free(data); close(fd); return 0; }
        if (n == 0) break;
        used += (size_t)n;
    }
    close(fd);
    if (used == cap) { free(data); errno = EOVERFLOW; return 0; }
    data[used] = 0; *contents = data; *length = used; return 1;
}

static int rt_lg_parse_mountinfo(const char *data, size_t length,
        char *mount_root, size_t root_cap, char *mount_point, size_t point_cap) {
    size_t offset = 0; int mounts = 0, lines = 0;
    char root[4096] = "", point[4096] = "";
    while (offset < length) {
        const char *record = data + offset;
        const char *newline = memchr(record, '\n', length - offset);
        if (!newline || ++lines > 4096) { errno = EPROTO; return 0; }
        size_t line_len = (size_t)(newline - record);
        if (!line_len || line_len >= 16384 || memchr(record, 0, line_len) ||
            memchr(record, '\r', line_len)) {
            errno = ENOTSUP; return 0;
        }
        const char *escape = memchr(record, '\\', line_len);
        char line[16384]; memcpy(line, record, line_len); line[line_len] = 0;
        offset += line_len + 1;
        char *save = NULL, *token = strtok_r(line, " \t", &save);
        char *fields[6] = {0};
        for (int i = 0; token && i < 6; i++, token = strtok_r(NULL, " \t", &save)) fields[i] = token;
        if (!fields[0] || !fields[1] || !fields[2] || !fields[3] || !fields[4] || !fields[5]) {
            errno = EPROTO; return 0;
        }
        for (int field = 0; field < 2; field++) {
            if (!*fields[field]) { errno = EPROTO; return 0; }
            for (const char *digit = fields[field]; *digit; digit++)
                if (!isdigit((unsigned char)*digit)) { errno = EPROTO; return 0; }
        }
        const char *device_colon = strchr(fields[2], ':');
        if (!device_colon || device_colon == fields[2] || !device_colon[1] ||
            strchr(device_colon + 1, ':')) { errno = EPROTO; return 0; }
        for (const char *digit = fields[2]; *digit; digit++)
            if (digit != device_colon && !isdigit((unsigned char)*digit)) {
                errno = EPROTO; return 0;
            }
        int separator = 0, cgroup2 = 0;
        const char *options_begin = newline;
        while (token) {
            if (strcmp(token, "-") == 0) {
                char *fstype = strtok_r(NULL, " \t", &save);
                char *source = strtok_r(NULL, " \t", &save);
                char *super_options = strtok_r(NULL, " \t", &save);
                if (!fstype || !source || !super_options || strchr(fstype, '\\') ||
                        strtok_r(NULL, " \t", &save)) {
                    errno = EPROTO; return 0;
                }
                options_begin = record + (super_options - line);
                separator = 1; cgroup2 = strcmp(fstype, "cgroup2") == 0; break;
            }
            token = strtok_r(NULL, " \t", &save);
        }
        if (!separator) { errno = EPROTO; return 0; }
        if (cgroup2) {
            if (escape || ++mounts > 1 || strlen(fields[3]) >= sizeof(root) ||
                strlen(fields[4]) >= sizeof(point) || !rt_lg_canonical_path(fields[3]) ||
                !rt_lg_canonical_path(fields[4])) { errno = ENOTSUP; return 0; }
            strcpy(root, fields[3]); strcpy(point, fields[4]);
        } else {
            /* Validate kernel escapes in the record's structural fields.
             * Other filesystems' super-options have their own syntax. */
            while (escape && escape < options_begin) {
                if (options_begin - escape < 4 ||
                        (memcmp(escape + 1, "011", 3) && memcmp(escape + 1, "012", 3) &&
                         memcmp(escape + 1, "040", 3) && memcmp(escape + 1, "134", 3))) {
                    errno = ENOTSUP; return 0;
                }
                escape += 4;
                escape = memchr(escape, '\\', (size_t)(options_begin - escape));
            }
        }
    }
    if (mounts != 1 || strlen(root) >= root_cap || strlen(point) >= point_cap) {
        errno = ENOTSUP; return 0;
    }
    strcpy(mount_root, root); strcpy(mount_point, point); return 1;
}

static int rt_lg_parse_membership(const char *data, size_t length,
        char *membership, size_t cap) {
    size_t offset = 0; int found = 0, lines = 0;
    while (offset < length) {
        const char *newline = memchr(data + offset, '\n', length - offset);
        if (!newline || ++lines > 4096) { errno = EPROTO; return 0; }
        size_t line_len = (size_t)(newline - (data + offset));
        const char *line = data + offset; offset += line_len + 1;
        const char *first = memchr(line, ':', line_len);
        const char *second = first ? memchr(first + 1, ':', line_len - (size_t)(first + 1 - line)) : NULL;
        if (!line_len || memchr(line, '\\', line_len) || memchr(line, 0, line_len) ||
            memchr(line, '\r', line_len) || !first || !second || first == line ||
            second + 1 >= line + line_len) {
            errno = EPROTO; return 0;
        }
        for (const char *digit = line; digit < first; digit++)
            if (!isdigit((unsigned char)*digit)) { errno = EPROTO; return 0; }
        size_t path_len = (size_t)(line + line_len - (second + 1));
        if (path_len >= 4096) { errno = EOVERFLOW; return 0; }
        char record_path[4096]; memcpy(record_path, second + 1, path_len); record_path[path_len] = 0;
        if (!rt_lg_canonical_path(record_path)) { errno = EPROTO; return 0; }
        if (line[0] == '0') {
            if ((size_t)(first - line) != 1 || second != first + 1 || found) {
                errno = ENOTSUP; return 0;
            }
            size_t n = path_len;
            if (!n || n >= cap) { errno = EOVERFLOW; return 0; }
            memcpy(membership, second + 1, n); membership[n] = 0; found = 1;
        }
    }
    if (!found) { errno = ENOENT; return 0; }
    return 1;
}

/* Resolve the one unambiguous cgroup2 mount visible to this process and map
 * its unified membership back into that mount. Escaped cgroup2 records and
 * ambiguous mappings are rejected rather than guessed. */
static int rt_lg_current_mapping(char *mount_path, size_t mount_cap,
        char *membership_path, size_t membership_cap) {
    char *mountinfo = NULL, *cgroups = NULL; size_t mountinfo_len = 0, cgroups_len = 0;
    char mount_root[4096], mount_point[4096], membership[4096];
    int ok = rt_lg_read_proc_file("/proc/self/mountinfo", &mountinfo, &mountinfo_len) &&
        rt_lg_read_proc_file("/proc/self/cgroup", &cgroups, &cgroups_len) &&
        rt_lg_parse_mountinfo(mountinfo, mountinfo_len, mount_root, sizeof(mount_root),
            mount_point, sizeof(mount_point)) &&
        rt_lg_parse_membership(cgroups, cgroups_len, membership, sizeof(membership));
    free(mountinfo); free(cgroups);
    if (!ok ||
        !rt_lg_canonical_path(mount_root) || !rt_lg_canonical_path(mount_point) ||
        !rt_lg_canonical_path(membership)) return 0;
    size_t root_len = strlen(mount_root);
    if (strncmp(membership, mount_root, root_len) != 0 ||
        (root_len > 1 && membership[root_len] != 0 && membership[root_len] != '/')) {
        errno = ENOTSUP; return 0;
    }
    const char *suffix = membership + root_len;
    if (root_len == 1 && mount_root[0] == '/') suffix = membership + 1;
    if (*suffix == '/') suffix++;
    int n;
    if (strcmp(mount_point, "/") == 0)
        n = snprintf(membership_path, membership_cap, "/%s", suffix);
    else if (*suffix)
        n = snprintf(membership_path, membership_cap, "%s/%s", mount_point, suffix);
    else n = snprintf(membership_path, membership_cap, "%s", mount_point);
    if (n < 0 || (size_t)n >= membership_cap || strlen(mount_point) >= mount_cap) {
        errno = EOVERFLOW; return 0;
    }
    strcpy(mount_path, mount_point);
    return 1;
}

static int rt_lg_is_current_or_parent(int candidate, const char *candidate_path,
        int current, const char *current_path) {
    struct stat a, b, named;
    if (fstat(candidate, &a) || fstat(current, &b)) return 0;
    if (a.st_dev == b.st_dev && a.st_ino == b.st_ino &&
        strcmp(candidate_path, current_path) == 0) return 1;
    size_t n = strlen(candidate_path);
    if (strncmp(current_path, candidate_path, n) != 0 ||
        (n > 1 && current_path[n] != '/') || !current_path[n]) return 0;
    const char *child_name = current_path + n + (n == 1 ? 0 : 1);
    if (!*child_name || strchr(child_name, '/')) return 0;
    int child = openat(candidate, child_name,
        O_RDONLY | O_DIRECTORY | O_CLOEXEC | O_NOFOLLOW);
    if (child < 0) return 0;
    int ok = fstat(child, &named) == 0 && named.st_dev == b.st_dev && named.st_ino == b.st_ino;
    close(child);
    return ok;
}

static int rt_lg_hex_digest(const char *data, uint64_t len, char out[65]) {
    if (!rt_lg_copy_text(data, len, out, 65) || len != 64) return 0;
    for (size_t i = 0; i < 64; i++)
        if (!((out[i] >= '0' && out[i] <= '9') ||
              (out[i] >= 'a' && out[i] <= 'f'))) return 0;
    return 1;
}

static int rt_lg_digest_fd(int fd, const char expected[65]) {
    struct stat before, after;
    if (fd < 0 || fstat(fd, &before) || !S_ISREG(before.st_mode) ||
        before.st_size < 0 || before.st_size > (off_t)1073741824) return 0;
    size_t size = (size_t)before.st_size;
    void *data = size ? mmap(NULL, size, PROT_READ, MAP_PRIVATE, fd, 0) : NULL;
    if (size && data == MAP_FAILED) return 0;
    uint8_t digest[32]; owned_sha256(size ? (const uint8_t*)data : (const uint8_t*)"", size, digest);
    if (size) munmap(data, size);
    if (fstat(fd, &after) || before.st_dev != after.st_dev ||
        before.st_ino != after.st_ino || before.st_size != after.st_size ||
        before.st_mtim.tv_sec != after.st_mtim.tv_sec ||
        before.st_mtim.tv_nsec != after.st_mtim.tv_nsec ||
        before.st_ctim.tv_sec != after.st_ctim.tv_sec ||
        before.st_ctim.tv_nsec != after.st_ctim.tv_nsec) return 0;
    static const char digits[] = "0123456789abcdef";
    for (size_t i = 0; i < 32; i++)
        if (expected[i * 2] != digits[digest[i] >> 4] ||
            expected[i * 2 + 1] != digits[digest[i] & 15]) return 0;
    return 1;
}

/* Copy once to a sealed anonymous executable, then hash and execute those
 * exact bytes. A writer changing the original inode after admission cannot
 * change either the broker or compiler worker image. */
static int rt_lg_pin_image(const char *path, const char expected[65]) {
#if !defined(SYS_memfd_create)
    (void)path; (void)expected; errno = ENOTSUP; return -1;
#else
    int source = open(path, O_RDONLY | O_CLOEXEC | O_NOFOLLOW);
    if (source < 0) return -1;
    struct stat before, after;
    if (fstat(source, &before) != 0 || !S_ISREG(before.st_mode) ||
        before.st_size <= 0 || before.st_size > (off_t)536870912) {
        close(source); errno = EFBIG; return -1;
    }
    int sealed = (int)syscall(SYS_memfd_create, "simple-native-image",
        MFD_CLOEXEC | MFD_ALLOW_SEALING);
    if (sealed < 0) { close(source); return -1; }
    uint8_t buffer[65536]; off_t copied = 0;
    while (copied < before.st_size) {
        size_t want = (size_t)(before.st_size - copied);
        if (want > sizeof(buffer)) want = sizeof(buffer);
        ssize_t got = pread(source, buffer, want, copied);
        if (got < 0 && errno == EINTR) continue;
        if (got <= 0) goto fail;
        ssize_t offset = 0;
        while (offset < got) {
            ssize_t written = write(sealed, buffer + offset, (size_t)(got - offset));
            if (written < 0 && errno == EINTR) continue;
            if (written <= 0) goto fail;
            offset += written;
        }
        copied += got;
    }
    if (fstat(source, &after) != 0 || before.st_dev != after.st_dev ||
        before.st_ino != after.st_ino || before.st_size != after.st_size ||
        before.st_mtim.tv_sec != after.st_mtim.tv_sec ||
        before.st_mtim.tv_nsec != after.st_mtim.tv_nsec ||
        before.st_ctim.tv_sec != after.st_ctim.tv_sec ||
        before.st_ctim.tv_nsec != after.st_ctim.tv_nsec ||
        fchmod(sealed, 0500) != 0 ||
        fcntl(sealed, F_ADD_SEALS,
            F_SEAL_WRITE | F_SEAL_GROW | F_SEAL_SHRINK | F_SEAL_SEAL) != 0 ||
        lseek(sealed, 0, SEEK_SET) < 0 || !rt_lg_digest_fd(sealed, expected))
        goto fail;
    close(source); return sealed;
fail:
    close(source); close(sealed); errno = ESTALE; return -1;
#endif
}

static int rt_lg_is_stack_marker_entry(const char *entry, size_t len) {
    static const char hidden[] = "_SIMPLE_STACK_SET=";
    return entry && len >= sizeof(hidden) - 1 &&
        memcmp(entry, hidden, sizeof(hidden) - 1) == 0;
}

static char **rt_lg_filter_stack_marker_environ(char *const *source) {
    size_t count = 0;
    while (source && source[count]) {
        if (count >= SIZE_MAX / sizeof(char*) - 1) {
            errno = ENOMEM;
            return NULL;
        }
        count++;
    }
    char **filtered = (char**)malloc((count + 1) * sizeof(*filtered));
    if (!filtered) {
        errno = ENOMEM;
        return NULL;
    }
    size_t out = 0;
    for (size_t i = 0; i < count; i++) {
        size_t len = strlen(source[i]);
        if (!rt_lg_is_stack_marker_entry(source[i], len))
            filtered[out++] = source[i];
    }
    filtered[out] = NULL;
    return filtered;
}

static char **rt_lg_copy_environment(SplArray *values) {
    int64_t count = values ? rt_array_len(values) : -1;
    if (count < 0 || count > 4096) return NULL;
    char **result = calloc((size_t)count + 1, sizeof(char*));
    if (!result) return NULL;
    size_t out = 0;
    for (int64_t i = 0; i < count; i++) {
        int64_t item = rt_array_get(values, i);
        int64_t len = rt_string_len(item);
        const uint8_t *data = rt_string_data(item);
        if (!data || len < 3 || len > 65535 || memchr(data, 0, (size_t)len) ||
            !memchr(data, '=', (size_t)len)) goto fail;
        if (rt_lg_is_stack_marker_entry((const char *)data, (size_t)len)) continue;
        result[out] = malloc((size_t)len + 1);
        if (!result[out]) goto fail;
        memcpy(result[out], data, (size_t)len); result[out][len] = 0;
        out++;
    }
    result[out] = NULL;
    return result;
fail:
    for (size_t i = 0; i < out; i++) free(result[i]);
    free(result); return NULL;
}

static void rt_lg_free_strings(char **items) {
    if (!items) return;
    for (size_t i = 0; items[i]; i++) free(items[i]);
    free(items);
}

static int rt_lg_populated(int fd, int *populated) {
    char events[256];
    if (!rt_lg_read_at(fd, "cgroup.events", events, sizeof(events))) return 0;
    if (!rt_lg_parse_populated(events, strlen(events), populated)) {
        errno = EPROTO; return 0;
    }
    return 1;
}

static int rt_lg_peak(int fd, int64_t *peak) {
    char data[128];
    return rt_lg_read_at(fd, "memory.peak", data, sizeof(data)) &&
        rt_lg_number(data, peak);
}

static int64_t rt_lg_now_ms(void) {
    struct timespec now;
    if (clock_gettime(CLOCK_MONOTONIC, &now)) return -1;
    return (int64_t)now.tv_sec * 1000 + now.tv_nsec / 1000000;
}

static int rt_lg_kill(RtLinuxGroup *owner) {
    /* Intent survives a failed write. A timeout/cancel latch is not evidence
     * that the kernel received the kill request. */
    owner->kill_pending = 1;
    if (!rt_lg_write_at(owner->group_fd, "cgroup.kill", "1")) return 0;
    owner->kill_pending = 0;
    return 1;
}

/* A controller being available is not a delegation to child groups. Do not
 * create a probe or change subtree_control under an undelegated host parent. */
static int rt_lg_memory_delegated(int parent) {
    char controllers[4096];
    if (!rt_lg_read_at(parent, "cgroup.subtree_control", controllers,
            sizeof(controllers))) return 0;
    const char *at = controllers;
    while (*at) {
        at += strspn(at, " \t\r\n");
        size_t length = strcspn(at, " \t\r\n");
        if (length == 6 && memcmp(at, "memory", 6) == 0) return 1;
        at += length;
    }
    errno = ENOTSUP; return 0;
}

/* V3 requires CPU delegation without changing the host parent's controllers. */
static int rt_lg_cpu_delegated_v3(int parent) {
    char text[4096];
    if (!rt_lg_read_at(parent,"cgroup.subtree_control",text,sizeof(text))) return 0;
    const char *at=text;
    while (*at) {
        at+=strspn(at," \t\r\n"); size_t n=strcspn(at," \t\r\n");
        if(n==3&&!memcmp(at,"cpu",3))return 1;
        at+=n;
    }
    errno=ENOTSUP; return 0;
}

static int rt_lg_delegation_fd(void) {
    struct stat status, named;
    if (!rt_lg_delegation.active) { errno = ENOENT; return -1; }
    if (fstat(rt_lg_delegation.parent_fd, &status) ||
        fstatat(rt_lg_delegation.root_fd, rt_lg_delegation.name, &named,
            AT_SYMLINK_NOFOLLOW) || !S_ISDIR(named.st_mode) ||
        status.st_dev != rt_lg_delegation.device ||
        status.st_ino != rt_lg_delegation.inode ||
        named.st_dev != status.st_dev || named.st_ino != status.st_ino) {
        errno = ESTALE; return -1;
    }
    return fcntl(rt_lg_delegation.parent_fd, F_DUPFD_CLOEXEC, 3);
}

/* Shared fresh-child transaction. root_fd is either the legacy literal
 * cgroup2 mount root or the verified explicit delegated directory. */
static SplArray *rt_lg_parent_acquire_root(int root, const char *attempt,
        const char identity[65], int cpu_required) {
    int64_t answer[4] = {EINVAL, 0, 0, 0};
    char name[80];
    int parent = -1, created = 0;
    struct statfs fs;
    struct stat status = {0};
    if (root < 0 || rt_lg_delegation.active || rt_linux_group.active ||
        rt_lg_next_parent_token == INT64_MAX) goto done;
    if (fstatfs(root, &fs) ||
        (unsigned long)fs.f_type != CGROUP2_SUPER_MAGIC) {
        answer[0] = ENOTSUP; goto done;
    }
    if (!rt_lg_memory_delegated(root) || (cpu_required && !rt_lg_cpu_delegated_v3(root))) { answer[0] = errno ? errno : ENOTSUP; goto done; }
    snprintf(name, sizeof(name), "simple-parent-%s", identity);
    if (mkdirat(root, name, 0700)) { answer[0] = errno; goto done; }
    created = 1;
    parent = openat(root, name, O_RDONLY | O_DIRECTORY | O_CLOEXEC | O_NOFOLLOW);
    int populated = 1;
    memset(&status, 0, sizeof(status));
    if (parent < 0 || fstat(parent, &status)) {
        answer[0] = errno ? errno : EIO; goto done;
    }
    struct stat named;
    if (fstatat(root, name, &named, AT_SYMLINK_NOFOLLOW) || !S_ISDIR(named.st_mode) ||
        named.st_dev != status.st_dev || named.st_ino != status.st_ino) {
        answer[0] = ESTALE; goto done;
    }
    if (!rt_lg_populated(parent, &populated) || populated ||
        !rt_lg_write_at(parent, "cgroup.subtree_control", cpu_required ? "+memory +cpu" : "+memory") ||
        !rt_lg_memory_delegated(parent) || (cpu_required && !rt_lg_cpu_delegated_v3(parent))) {
        answer[0] = errno ? errno : ENOTSUP; goto done;
    }
    rt_lg_delegation.active = 1;
    rt_lg_delegation.token = ++rt_lg_next_parent_token;
    rt_lg_delegation.root_fd = root; rt_lg_delegation.parent_fd = parent;
    rt_lg_delegation.device = status.st_dev; rt_lg_delegation.inode = status.st_ino;
    strcpy(rt_lg_delegation.name, name); strcpy(rt_lg_delegation.identity, identity);
    strcpy(rt_lg_delegation.attempt, attempt);
    answer[0] = 0; answer[1] = rt_lg_delegation.token;
    answer[2] = (int64_t)status.st_dev; answer[3] = (int64_t)status.st_ino;
    return owned_adapter_values(answer, 4);
done:
    /* A positive token with a nonzero status is retained ownership, NOT proof
     * of no allocation. Never discard an unremoved parent after rollback. */
    if (created) {
        struct stat named;
        int same = parent >= 0 && fstat(parent, &status) == 0 &&
            fstatat(root, name, &named, AT_SYMLINK_NOFOLLOW) == 0 &&
            S_ISDIR(named.st_mode) && named.st_dev == status.st_dev && named.st_ino == status.st_ino;
        if (!same) {
            /* mkdir succeeded but no pinned inode can be proven. Do not
             * unlink a possibly substituted sibling or mint a fake token. */
            answer[0] = EOWNERDEAD; answer[1] = -1;
            if (parent >= 0) close(parent);
            if (root >= 0) close(root);
            return owned_adapter_values(answer, 4);
        }
        if (unlinkat(root, name, AT_REMOVEDIR)) {
            answer[0] = errno ? errno : EIO;
        rt_lg_delegation.active = 1;
        rt_lg_delegation.token = ++rt_lg_next_parent_token;
        rt_lg_delegation.root_fd = root; rt_lg_delegation.parent_fd = parent;
        rt_lg_delegation.device = status.st_dev; rt_lg_delegation.inode = status.st_ino;
        strcpy(rt_lg_delegation.name, name); strcpy(rt_lg_delegation.identity, identity);
        strcpy(rt_lg_delegation.attempt, attempt);
        answer[1] = rt_lg_delegation.token;
        answer[2] = (int64_t)status.st_dev; answer[3] = (int64_t)status.st_ino;
        return owned_adapter_values(answer, 4);
        }
    }
    if (parent >= 0) close(parent);
    if (root >= 0) close(root);
    return owned_adapter_values(answer, 4);
}

/* Receipt: status, token, device, inode. V1 deliberately retains its original
 * literal mount-root policy; V2 supplies an already verified delegated fd. */
SplArray *rt_linux_group_parent_acquire_v1(const char *attempt_data, uint64_t attempt_len,
        const char *identity_data, uint64_t identity_len) {
    char attempt[4096], identity[65];
    if (rt_lg_delegation.active || rt_linux_group.active ||
        !rt_lg_copy_text(attempt_data, attempt_len, attempt, sizeof(attempt)) ||
        attempt[0] != '/' || !rt_lg_hex_digest(identity_data, identity_len, identity)) {
        const int64_t error[4] = {EINVAL, 0, 0, 0}; return owned_adapter_values(error, 4);
    }
    int root = open("/", O_RDONLY | O_DIRECTORY | O_CLOEXEC | O_NOFOLLOW);
    const char *components[] = {"sys", "fs", "cgroup"};
    for (size_t i = 0; root >= 0 && i < 3; i++) {
        int next = openat(root, components[i], O_RDONLY | O_DIRECTORY | O_CLOEXEC | O_NOFOLLOW);
        int saved = errno; close(root); root = next; errno = saved;
    }
    return rt_lg_parent_acquire_root(root, attempt, identity, 0);
}

/* V2 proves an explicit current/immediate-parent mapping before any child
 * mkdir. The parent's existing controller set is observed only, never changed. */
static SplArray *rt_lg_parent_acquire_at_mode_v3(const char *path_data, uint64_t path_len,
        const char *attempt_data, uint64_t attempt_len,
        const char *identity_data, uint64_t identity_len, int cpu_required) {
    int64_t failure[4] = {EINVAL, 0, 0, 0};
    char path[4096], attempt[4096], identity[65], mount_path[4096], current_path[4096];
    int root = -1, current = -1;
    struct statfs fs;
    if (rt_lg_delegation.active || rt_linux_group.active ||
        !rt_lg_copy_text(path_data, path_len, path, sizeof(path)) ||
        !rt_lg_copy_text(attempt_data, attempt_len, attempt, sizeof(attempt)) ||
        !rt_lg_hex_digest(identity_data, identity_len, identity) ||
        !rt_lg_canonical_path(path) || !rt_lg_canonical_path(attempt)) goto reject;
    if (!rt_lg_current_mapping(mount_path, sizeof(mount_path), current_path, sizeof(current_path))) {
        failure[0] = errno ? errno : ENOTSUP; goto reject;
    }
    root = rt_lg_open_absolute_dir(path);
    current = rt_lg_open_absolute_dir(current_path);
    int mount = rt_lg_open_absolute_dir(mount_path);
    if (root < 0 || current < 0 || mount < 0 || fstatfs(root, &fs) ||
        (unsigned long)fs.f_type != CGROUP2_SUPER_MAGIC || fstatfs(current, &fs) ||
        (unsigned long)fs.f_type != CGROUP2_SUPER_MAGIC ||
        !rt_lg_is_current_or_parent(root, path, current, current_path)) {
        failure[0] = errno ? errno : EACCES;
        if (mount >= 0) close(mount);
        goto reject;
    }
    struct stat root_stat, current_stat, mount_stat;
    if (fstat(root, &root_stat) || fstat(current, &current_stat) || fstat(mount, &mount_stat)) {
        failure[0] = errno ? errno : EIO; close(mount); goto reject;
    }
    close(mount);
    if (root_stat.st_dev != mount_stat.st_dev || current_stat.st_dev != mount_stat.st_dev) {
        failure[0] = EXDEV; goto reject;
    }
    if (root_stat.st_dev == mount_stat.st_dev && root_stat.st_ino == mount_stat.st_ino) {
        failure[0] = EACCES; goto reject;
    }
    if (!rt_lg_memory_delegated(root)) { failure[0] = errno ? errno : ENOTSUP; goto reject; }
    /* Re-read membership and prove the named delegated path still resolves to
     * the pinned inode immediately before starting the fresh-child transaction. */
    char mount_path_again[4096], current_path_again[4096];
    int named_root = -1, named_current = -1, named_mount = -1;
    if (!rt_lg_current_mapping(mount_path_again, sizeof(mount_path_again),
            current_path_again, sizeof(current_path_again)) ||
        strcmp(mount_path_again, mount_path) != 0 || strcmp(current_path_again, current_path) != 0 ||
        (named_root = rt_lg_open_absolute_dir(path)) < 0 ||
        (named_current = rt_lg_open_absolute_dir(current_path_again)) < 0 ||
        (named_mount = rt_lg_open_absolute_dir(mount_path_again)) < 0) {
        failure[0] = errno ? errno : ESTALE;
        if (named_root >= 0) close(named_root);
        if (named_current >= 0) close(named_current);
        if (named_mount >= 0) close(named_mount);
        goto reject;
    }
    struct stat pinned, named_status, named_current_status, named_mount_status;
    struct statfs named_mount_fs;
    int revalidated = fstat(root, &pinned) == 0 && fstat(named_root, &named_status) == 0 &&
        pinned.st_dev == named_status.st_dev && pinned.st_ino == named_status.st_ino &&
        fstat(named_current, &named_current_status) == 0 &&
        named_current_status.st_dev == mount_stat.st_dev &&
        fstat(named_mount, &named_mount_status) == 0 &&
        named_mount_status.st_dev == mount_stat.st_dev && named_mount_status.st_ino == mount_stat.st_ino &&
        fstatfs(named_mount, &named_mount_fs) == 0 &&
        (unsigned long)named_mount_fs.f_type == CGROUP2_SUPER_MAGIC &&
        rt_lg_is_current_or_parent(named_root, path, named_current, current_path_again);
    close(named_root); close(named_current); close(named_mount);
    if (!revalidated) { failure[0] = ESTALE; goto reject; }
    if (current >= 0) close(current);
    return rt_lg_parent_acquire_root(root, attempt, identity, cpu_required);
reject:
    if (current >= 0) close(current);
    if (root >= 0) close(root);
    return owned_adapter_values(failure, 4);
}

int64_t rt_linux_group_parent_release_v1(int64_t token) {
    if (!rt_lg_delegation.active || token != rt_lg_delegation.token) return EINVAL;
    if (rt_linux_group.active && !rt_linux_group.collected) return EBUSY;
    int pinned = rt_lg_delegation_fd();
    if (pinned < 0) return errno;
    close(pinned);
    if (unlinkat(rt_lg_delegation.root_fd, rt_lg_delegation.name, AT_REMOVEDIR)) return errno;
    close(rt_lg_delegation.parent_fd); close(rt_lg_delegation.root_fd);
    rt_lg_delegation.active = 0;
    return 0;
}

static int rt_lg_capacity_capability(int parent) {
#if !defined(SYS_pidfd_open) || !defined(SYS_clone3) || !defined(SYS_execveat)
    (void)parent; errno = ENOTSUP; return 0;
#else
    if (!rt_lg_memory_delegated(parent)) return 0;
    int pidfd = (int)syscall(SYS_pidfd_open, getpid(), 0);
    if (pidfd < 0) return 0;
    close(pidfd);
    struct timespec now;
    if (clock_gettime(CLOCK_MONOTONIC, &now) != 0) return 0;
    char name[80], value[128];
    snprintf(name, sizeof(name), "simple-native-cap-%ld-%ld-%ld",
        (long)getpid(), (long)now.tv_sec, (long)now.tv_nsec);
    if (mkdirat(parent, name, 0700) != 0) return 0;
    int group = openat(parent, name, O_RDONLY | O_DIRECTORY | O_CLOEXEC | O_NOFOLLOW);
    int kill_fd = group >= 0 ? openat(group, "cgroup.kill", O_WRONLY | O_CLOEXEC | O_NOFOLLOW) : -1;
    int valid = group >= 0 && kill_fd >= 0 &&
        rt_lg_read_at(group, "memory.max", value, sizeof(value)) &&
        rt_lg_read_at(group, "memory.peak", value, sizeof(value)) &&
        rt_lg_read_at(group, "cgroup.events", value, sizeof(value));
    int saved = errno;
    if (kill_fd >= 0) close(kill_fd);
    if (group >= 0) close(group);
    if (unlinkat(parent, name, AT_REMOVEDIR) != 0) valid = 0;
    if (!valid) errno = saved ? saved : ENOTSUP;
    return valid;
#endif
}

SplArray *rt_linux_group_parent_acquire_at_v2(const char *path,uint64_t path_len,
        const char *attempt,uint64_t attempt_len,const char *identity,uint64_t identity_len) {
    return rt_lg_parent_acquire_at_mode_v3(path,path_len,attempt,attempt_len,identity,identity_len,0);
}
SplArray *rt_linux_group_parent_acquire_profiled_at_v3(const char *path,uint64_t path_len,
        const char *attempt,uint64_t attempt_len,const char *identity,uint64_t identity_len) {
    return rt_lg_parent_acquire_at_mode_v3(path,path_len,attempt,attempt_len,identity,identity_len,1);
}

/* Leader-residue policy (thirteenth profile word). What a reaped leader that
 * exited 0 left in its group is frozen, then every member of the frozen group
 * is written to <delegated root>/simple-engine-<identity>. Membership is the
 * only selector. The caller falls through to the unchanged kill, which retires
 * the helper group and anything that was not moved. A move that does not
 * finish kills the engine group it made: no half-filled group stays alive.
 * The engine group takes no limit of its own; it stays under the delegated
 * root's. Its owner finds it by this fixed name and retires it. */
/* A requested move that did not happen is reported as the leader's exit code:
 * the residue then dies with the helper group, so a leader that exited 0 would
 * otherwise look like a clean start. Both values are above every wait status
 * (0..255) and inside the observation's exit bound. PERMISSION is EACCES, EPERM
 * or EROFS on making the engine group or on writing a member into it. */
#define RT_LG_RESIDUE_MOVE_FAILED_EXIT 1000
#define RT_LG_RESIDUE_MOVE_PERMISSION_EXIT 1001
static int rt_lg_residue_refusal(int error) {
    return error == EACCES || error == EPERM || error == EROFS ?
        RT_LG_RESIDUE_MOVE_PERMISSION_EXIT : RT_LG_RESIDUE_MOVE_FAILED_EXIT;
}

/* 0 when every member was moved, else one of the two exit codes above. */
static int rt_lg_move_residue_v3(RtLinuxGroup *owner) {
    static char members[65536];
    char name[80], events[256], *line, *end;
    int engine = -1, frozen = 0, refusal = RT_LG_RESIDUE_MOVE_FAILED_EXIT;
    if (!rt_lg_delegation.active || !owner->stream_mode || owner->stream_identity[0] == 0) return refusal;
    snprintf(name, sizeof(name), "simple-engine-%s", owner->stream_identity);
    if (!rt_lg_write_at(owner->group_fd, "cgroup.freeze", "1")) return refusal;
    for (int attempt = 0; attempt < 200 && !frozen; attempt++) {
        if (!rt_lg_read_at(owner->group_fd, "cgroup.events", events, sizeof(events))) return refusal;
        frozen = strstr(events, "frozen 1\n") != NULL;
        if (!frozen) (void)poll(NULL, 0, 5);
    }
    if (!frozen) return refusal;
    /* Never adopt an existing directory: its membership is not this group's. */
    if (mkdirat(rt_lg_delegation.root_fd, name, 0700) != 0) return rt_lg_residue_refusal(errno);
    engine = openat(rt_lg_delegation.root_fd, name, O_RDONLY | O_DIRECTORY | O_CLOEXEC | O_NOFOLLOW);
    if (engine < 0) goto undo;
    members[0] = 0;
    if (!rt_lg_read_at(owner->group_fd, "cgroup.procs", members, sizeof(members)) && errno != ENODATA) goto undo;
    for (line = members; *line; line = end) {
        int64_t member = 0;
        end = strchr(line, '\n');
        if (!end) goto undo;
        *end++ = 0;
        if (!rt_lg_number(line, &member) || member <= 0) goto undo;
        /* A member that is already gone has nothing to move. */
        if (!rt_lg_write_at(engine, "cgroup.procs", line) && errno != ESRCH) {
            refusal = rt_lg_residue_refusal(errno);
            goto undo;
        }
    }
    members[0] = 0;
    if (rt_lg_read_at(owner->group_fd, "cgroup.procs", members, sizeof(members)) || errno != ENODATA) goto undo;
    refusal = 0;
undo:
    if (refusal) {
        if (engine >= 0) (void)rt_lg_write_at(engine, "cgroup.kill", "1");
        (void)unlinkat(rt_lg_delegation.root_fd, name, AT_REMOVEDIR);
    }
    if (engine >= 0) close(engine);
    return refusal;
}

static int rt_lg_poll(RtLinuxGroup *owner) {
    /* A scope acquired without cloning a child is not a reaped child tree. */
    if(owner->no_child_scope)return EPROTO;
    if(owner->active&&owner->group_fd<0&&owner->parent_fd>=0) {
        owner->group_fd=openat(owner->parent_fd,owner->name,O_RDONLY|O_DIRECTORY|O_CLOEXEC|O_NOFOLLOW);
        if(owner->group_fd<0)return errno?errno:EIO;
    }

    if (!owner->active || owner->collected) return EINVAL;
    int64_t now = rt_lg_now_ms();
    if (now < 0) return EIO;
    if (owner->timeout_ms > 0 && !owner->timed_out && !owner->leader_reaped &&
        now - owner->started_ms >= owner->timeout_ms) {
        owner->timed_out = 1;
        owner->kill_pending = 1;
    }
    if (owner->kill_pending && !rt_lg_kill(owner)) return errno ? errno : EIO;
    if (!owner->leader_reaped) {
        int status = 0;
        pid_t observed = waitpid(owner->pid, &status, WNOHANG);
        if (observed < 0) return errno ? errno : ECHILD;
        if (observed == owner->pid) {
            owner->leader_reaped = 1;
            owner->exit_code = WIFEXITED(status) ? WEXITSTATUS(status) :
                (WIFSIGNALED(status) ? 128 + WTERMSIG(status) : 255);
        }
    }
    int populated = 1;
    char current_text[128];
    if (!rt_lg_populated(owner->group_fd, &populated)) return EIO;
    /* One attempt per group, only for a leader that exited 0 on its own. */
    if (owner->leader_reaped && populated && owner->residue_move && !owner->residue_done) {
        owner->residue_done = 1;
        if (owner->exit_code == 0 && !owner->timed_out && !owner->cancelled && !owner->kill_pending)
            owner->exit_code = rt_lg_move_residue_v3(owner);
        if (!rt_lg_populated(owner->group_fd, &populated)) return EIO;
    }
    /* Retire remaining descendants even when resource telemetry fails.
     * Telemetry errors still retain ownership and block collection. */
    if (owner->leader_reaped && populated) {
        if (!rt_lg_kill(owner)) return errno ? errno : EIO;
    }
    if (!rt_lg_read_at(owner->group_fd, "memory.current", current_text,
            sizeof(current_text)) ||
        !rt_lg_number(current_text, &owner->current) ||
        !rt_lg_peak(owner->group_fd, &owner->peak)) return EIO;
    owner->tree_empty = owner->leader_reaped && !populated;
    return 0;
}

static SplArray *rt_lg_observation(int error) {
    RtLinuxGroup *o = &rt_linux_group;
    const int64_t values[] = {error, o->leader_reaped && o->tree_empty,
        o->leader_reaped, o->tree_empty, o->tree_empty ? 0 : 1,
        o->exit_code, o->timed_out, o->cancelled, o->peak,
        o->leader_reaped && o->tree_empty ? 0 : o->current};
    return owned_adapter_values(values, 10);
}

/* Double-fork leaves the broker independent of manager death. The exact
 * executable inode is opened, hashed, and execveat'd through the same fd. */
static int64_t rt_lg_unix_ms_v2(void) {
    struct timespec now;
    if(clock_gettime(CLOCK_REALTIME,&now)!=0||now.tv_sec<0||now.tv_nsec<0||now.tv_nsec>=1000000000L||
       (uint64_t)now.tv_sec>((uint64_t)INT64_MAX-999U)/1000U)return -1;
    return (int64_t)now.tv_sec*1000+now.tv_nsec/1000000;
}
static int rt_lg_deadline_live_v2(int64_t deadline) {
    int64_t now=rt_lg_unix_ms_v2();
    if(deadline<=0||now<0||now>=deadline){errno=now<0?EIO:ETIMEDOUT;return 0;}
    return 1;
}
/* Deliberately invalid arguments probe kernel/LSM syscall availability without
 * spawning a child or closing any descriptor. Per-launch failures still retain
 * the real lease; this admission is not a promise about future permissions. */
static int rt_lg_stream_kernel_available_v2(void) {
#if defined(SYS_clone3) && defined(SYS_close_range) && defined(SYS_execveat)
    errno=0;
    long clone_status=syscall(SYS_clone3,NULL,0);
    if(clone_status!=-1||(errno!=EINVAL&&errno!=EFAULT)){errno=ENOTSUP;return 0;}
    errno=0;
    long close_status=syscall(SYS_close_range,~0U,0U,0U);
    if(close_status!=-1||errno!=EINVAL){errno=ENOTSUP;return 0;}
    return 1;
#else
    errno=ENOTSUP;return 0;
#endif
}
int64_t rt_linux_group_stream_admit_v2(const char* path,int64_t length) {
    char delegated[4096];
    if(!rt_lg_stream_kernel_available_v2())return errno?errno:ENOTSUP;
    if(!rt_lg_copy_text(path,(uint64_t)length,delegated,sizeof(delegated))||delegated[0]!='/')return EINVAL;
    int fd=open(delegated,O_RDONLY|O_DIRECTORY|O_CLOEXEC|O_NOFOLLOW);
    if(fd<0)return errno?errno:EIO;
    int ok=rt_lg_capacity_capability(fd);int error=ok?0:(errno?errno:ENOTSUP);
    close(fd);return error;
}
/* Exactly twelve tagged integers; no coercion from text/bool/pointers. */
typedef struct RtGroupStreamProfileV3 { int64_t v[13]; char broker[4096], policy[65]; } RtGroupStreamProfileV3;
static int rt_lg_profile_parse_v3(const char* broker,int64_t broker_len,
        const char* policy,int64_t policy_len,SplArray* words,RtGroupStreamProfileV3* out) {
    /* Twelve words, or thirteen whose last is exactly 1: the leader-residue policy. */
    int64_t count=words?rt_array_len(words):0;
    if((count!=12&&count!=13)||!rt_lg_copy_text(broker,(uint64_t)broker_len,out->broker,sizeof(out->broker))||
       !rt_lg_canonical_path(out->broker)||!rt_lg_hex_digest(policy,(uint64_t)policy_len,out->policy))return 0;
    out->v[12]=0;
    for(int i=0;i<count;i++) { int64_t value=rt_array_get(words,i);
        if(!rt_value_is_int(value))return 0;out->v[i]=rt_value_as_int(value); }
    if(count==13&&out->v[12]!=1)return 0;
    int64_t *v=out->v, multiplier=v[0]<10?1000:100, period=v[0]<10?1000000:100000;
    if(v[0]<=0||v[0]>INT64_MAX/multiplier||v[1]!=v[0]*multiplier||v[2]!=period||
       v[3]<0||v[4]<=0||v[5]<=0||v[6]<1000||v[7]<1000||v[7]>1000000||v[8]<=0||
       v[9]<=0||v[10]<=0||v[9]>v[10]||(v[11]!=0&&v[11]!=1))return 0;
    /* ceil(quota*1000/period) without overflowing quota*1000. */
    int64_t whole=v[6]/v[7], rest=v[6]%v[7];
    if(whole>INT64_MAX/1000)return 0;
    int64_t base=whole*1000, fraction=(rest*1000+v[7]-1)/v[7];
    return base<=INT64_MAX-fraction&&base+fraction<=v[8];
}
static int rt_lg_cpu_readback_v3(int fd,int64_t quota,int64_t period) {
    char text[128],extra;long long q=0,p=0;
    return rt_lg_read_at(fd,"cpu.max",text,sizeof(text))&&
        sscanf(text,"%lld %lld %c",&q,&p,&extra)==2&&q==quota&&p==period;
}
/* Returns a retained target descriptor. Current membership is additionally
 * required in the broker, never for the caller service's target admission. */
static int rt_lg_profile_scope_v3(const char* delegated,int64_t length,
        const RtGroupStreamProfileV3* profile,int current) {
    char path[4096],mount[4096],membership[4096];int root=-1,scope=-1,parent=-1;struct stat rs,ss,ps;
    struct statfs fs;int64_t memory=0;char text[128];
    if(!rt_lg_copy_text(delegated,(uint64_t)length,path,sizeof(path))||!rt_lg_canonical_path(path))goto bad;
    root=rt_lg_open_absolute_dir(path);scope=rt_lg_open_absolute_dir(profile->broker);
    if(root<0||scope<0||fstatfs(root,&fs)||(unsigned long)fs.f_type!=CGROUP2_SUPER_MAGIC||
       fstatfs(scope,&fs)||(unsigned long)fs.f_type!=CGROUP2_SUPER_MAGIC||
       fstat(root,&rs)||fstat(scope,&ss)||ss.st_dev!=(dev_t)profile->v[3]||ss.st_ino!=(ino_t)profile->v[4]||
       !rt_lg_memory_delegated(root)||!rt_lg_cpu_delegated_v3(root))goto bad;
    parent=openat(scope,"..",O_RDONLY|O_DIRECTORY|O_CLOEXEC|O_NOFOLLOW);
    if(parent<0||fstat(parent,&ps)||ps.st_dev!=rs.st_dev||ps.st_ino!=rs.st_ino||
       (ss.st_dev==rs.st_dev&&ss.st_ino==rs.st_ino)||
       !rt_lg_cpu_readback_v3(scope,profile->v[6],profile->v[7])||
       !rt_lg_read_at(scope,"memory.max",text,sizeof(text))||!rt_lg_number(text,&memory)||memory!=profile->v[9])goto bad;
    if(current) {
        if(!rt_lg_current_mapping(mount,sizeof(mount),membership,sizeof(membership))||strcmp(membership,profile->broker))goto bad;
        int actual=rt_lg_open_absolute_dir(membership);struct stat observed;
        int ok=actual>=0&&fstat(actual,&observed)==0&&observed.st_dev==ss.st_dev&&observed.st_ino==ss.st_ino;
        if(actual>=0)close(actual);if(!ok)goto bad;
    }
    close(root);close(parent);return scope;
bad:
    {int error=errno?errno:EACCES;if(root>=0)close(root);if(scope>=0)close(scope);if(parent>=0)close(parent);errno=error;return -1;}
}
int64_t rt_linux_group_stream_admit_profiled_v3(const char* delegated,int64_t length,
        const char* broker,int64_t broker_len,const char* policy,int64_t policy_len,SplArray* words) {
    RtGroupStreamProfileV3 profile;
    if(!rt_lg_profile_parse_v3(broker,broker_len,policy,policy_len,words,&profile))return EINVAL;
    if(!rt_lg_stream_kernel_available_v2())return errno?errno:ENOTSUP;
    int fd=rt_lg_profile_scope_v3(delegated,length,&profile,0);
    if(fd<0)return errno?errno:EACCES;close(fd);return 0;
}
int64_t rt_linux_group_stream_verify_broker_profiled_v3(const char* delegated,int64_t length,
        const char* broker,int64_t broker_len,const char* policy,int64_t policy_len,SplArray* words) {
    RtGroupStreamProfileV3 profile;
    if(!rt_lg_profile_parse_v3(broker,broker_len,policy,policy_len,words,&profile))return EINVAL;
    int fd=rt_lg_profile_scope_v3(delegated,length,&profile,1);
    if(fd<0)return errno?errno:EACCES;close(fd);return 0;
}
/* Explicit admin-trust mode observes and hashes the original no-follow image.
 * It does not promise immutability after observation or pin interpreter/DSOs. */
static int rt_lg_admin_image_v3(const char* path,const char* digest) {
    int fd=open(path,O_RDONLY|O_CLOEXEC|O_NOFOLLOW);struct stat before,after;
    if(fd<0)return -1;
    if(fstat(fd,&before)||!S_ISREG(before.st_mode)||!(before.st_mode&0111)||before.st_size<=0||
       before.st_size>536870912||!rt_lg_digest_fd(fd,digest)||fstat(fd,&after)||
       before.st_dev!=after.st_dev||before.st_ino!=after.st_ino||before.st_size!=after.st_size||
       before.st_mtim.tv_sec!=after.st_mtim.tv_sec||before.st_mtim.tv_nsec!=after.st_mtim.tv_nsec||
       before.st_ctim.tv_sec!=after.st_ctim.tv_sec||before.st_ctim.tv_nsec!=after.st_ctim.tv_nsec||lseek(fd,0,SEEK_SET)<0) {
        int error=errno?errno:ESTALE;close(fd);errno=error;return -1;
    }
    return fd;
}

static int rt_lg_stream_request_pinned_v2(int root,const char* identity) {
    int claim=openat(root,"broker.claim",O_RDONLY|O_CLOEXEC|O_NOFOLLOW);
    int request=openat(root,"broker.request.sdn",O_RDONLY|O_CLOEXEC|O_NOFOLLOW);
    struct stat cs,rs;char bytes[65];int valid=0;
    if(claim>=0&&request>=0&&fstat(claim,&cs)==0&&fstat(request,&rs)==0&&
       S_ISREG(cs.st_mode)&&S_ISREG(rs.st_mode)&&cs.st_uid==geteuid()&&rs.st_uid==geteuid()&&
       !(cs.st_mode&0022)&&!(rs.st_mode&0022)&&cs.st_size==64&&rs.st_size>0&&rs.st_size<=16777216&&
       read(claim,bytes,sizeof(bytes))==64&&memcmp(bytes,identity,64)==0&&rt_lg_digest_fd(request,identity))valid=1;
    if(claim>=0)close(claim);
    if(request>=0)close(request);
    return valid;
}
static SplArray *rt_lg_launch_broker_mode_v2(const char *program_data, uint64_t program_len,
        const char *digest_data,uint64_t digest_len,SplArray *args,int64_t stream_generation,
        const char* stream_root,int64_t root_len,const char* stream_identity,int64_t identity_len,
        int64_t launch_deadline, int broker_scope, const RtGroupStreamProfileV3* profile) {
    int64_t answer[2] = {0, EINVAL};
    char program[4096], expected[65];
    int64_t argc = 0; int copy_error = 0;
    char **argv = NULL;
    char **broker_envp = NULL;
    int image = -1, pipefd[2] = {-1, -1};
    int stream_in=-1,stream_out=-1,stream_directory=-1;
    if (!rt_lg_copy_text(program_data, program_len, program, sizeof(program)) ||
        !rt_lg_hex_digest(digest_data, digest_len, expected) ||
        program[0] != '/') goto done;
    argv = owned_adapter_copy_argv(program_data, program_len, args, &argc, &copy_error);
    if (!argv) { answer[1] = copy_error ? copy_error : EINVAL; goto done; }
    image = rt_lg_pin_image(program, expected);
    if (image < 0) {
        answer[1] = errno ? errno : ESTALE; goto done;
    }
#if defined(SYS_execveat) && defined(SYS_close_range)
    if (pipe(pipefd) != 0 || fcntl(pipefd[0], F_SETFD, FD_CLOEXEC) < 0 ||
        fcntl(pipefd[1], F_SETFD, FD_CLOEXEC) < 0) {
        answer[1] = errno ? errno : EIO; goto done;
    }
    if(stream_generation>0) {
        if(!rt_lg_deadline_live_v2(launch_deadline)){answer[1]=errno;goto done;}
        int error=rt_process_stream_claim_launch_v2(stream_generation,stream_root,root_len,
            stream_identity,identity_len,&stream_in,&stream_out,&stream_directory);
        if(error){answer[1]=error;goto done;}
        if(!rt_lg_stream_request_pinned_v2(stream_directory,stream_identity)) {
            answer[1]=ESTALE;
            (void)rt_process_stream_launch_not_started_v2(stream_generation,stream_root,root_len,stream_identity,identity_len);
            goto done;
        }
        int moved=fcntl(image,F_DUPFD_CLOEXEC,6);
        if(moved<0){answer[1]=errno;
            (void)rt_process_stream_launch_not_started_v2(stream_generation,stream_root,root_len,stream_identity,identity_len);goto done;}
        close(image);image=moved;
        if(!rt_lg_deadline_live_v2(launch_deadline)){answer[1]=errno;
            (void)rt_process_stream_launch_not_started_v2(stream_generation,stream_root,root_len,stream_identity,identity_len);goto done;}
    }
    /* Recheck the retained target immediately before the first clone. The
     * profile wrapper already checked its identity and sibling relationship. */
    if(broker_scope>=0) {
        struct statfs fs;char cap[128];int64_t memory=0;
        if(!profile||fstatfs(broker_scope,&fs)||(unsigned long)fs.f_type!=CGROUP2_SUPER_MAGIC||
           !rt_lg_cpu_readback_v3(broker_scope,profile->v[6],profile->v[7])||
           !rt_lg_read_at(broker_scope,"memory.max",cap,sizeof(cap))||!rt_lg_number(cap,&memory)||memory!=profile->v[9]) {
            answer[1]=errno?errno:ESTALE;
            if(stream_generation>0)(void)rt_process_stream_launch_not_started_v2(stream_generation,
                stream_root,root_len,stream_identity,identity_len);
            goto done;
        }
    }
    broker_envp = rt_lg_filter_stack_marker_environ(environ);
    if (!broker_envp) {
        answer[1] = ENOMEM;
        if(stream_generation>0)(void)rt_process_stream_launch_not_started_v2(stream_generation,
            stream_root,root_len,stream_identity,identity_len);
        goto done;
    }
    pid_t intermediate;
    if(broker_scope>=0) {
#if defined(SYS_clone3) && defined(CLONE_INTO_CGROUP)
        struct clone_args placement={0};placement.flags=CLONE_INTO_CGROUP;
        placement.cgroup=(uint64_t)broker_scope;placement.exit_signal=SIGCHLD;
        intermediate=(pid_t)syscall(SYS_clone3,&placement,sizeof(placement));
#else
        errno=ENOTSUP;intermediate=-1;
#endif
    } else intermediate=fork();
    if (intermediate == 0) {
        close(pipefd[0]);
        pid_t broker = fork();
        if (broker == 0) {
            close(pipefd[1]);
            if (setsid() < 0) _exit(126);
            int null_fd = open("/dev/null", O_RDWR | O_CLOEXEC);
            if (null_fd < 0 || dup2(null_fd, 0) < 0 || dup2(null_fd, 1) < 0 ||
                dup2(null_fd, 2) < 0 || image < 3) _exit(126);
            if (image != 3 && dup2(image, 3) < 0) _exit(126);
            if(fcntl(3,F_SETFD,FD_CLOEXEC)<0)_exit(126);
            if(stream_generation>0) {
                if(dup2(stream_in,4)<0||dup2(stream_out,5)<0||
                   syscall(SYS_close_range,6U,~0U,0U)!=0||!rt_lg_deadline_live_v2(launch_deadline))_exit(126);
            } else if(syscall(SYS_close_range,4U,~0U,0U)!=0)_exit(126);
            syscall(SYS_execveat, 3, "", argv, broker_envp, AT_EMPTY_PATH);
            _exit(127);
        }
        if (broker <= 0 || write(pipefd[1], &broker, sizeof(broker)) != sizeof(broker))
            _exit(125);
        _exit(0);
    }
    if (intermediate < 0) { answer[1] = errno;
        if(stream_generation>0)(void)rt_process_stream_launch_not_started_v2(stream_generation,
            stream_root,root_len,stream_identity,identity_len);
        goto done; }
    close(pipefd[1]); pipefd[1] = -1;
    pid_t broker = 0;
    ssize_t bytes = read(pipefd[0], &broker, sizeof(broker));
    int status = 0;
    pid_t reaped = waitpid(intermediate, &status, 0);
    if (bytes != sizeof(broker) || broker <= 0 || reaped != intermediate ||
        !WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        answer[1] = ECHILD; goto done;
    }
    answer[0] = broker; answer[1] = 0;
    if(stream_generation>0)answer[1]=rt_process_stream_publish_broker_v2(stream_generation,
        stream_root,root_len,stream_identity,identity_len,broker);
#else
    answer[1] = ENOTSUP;
#endif
done:
    if(stream_in>=0)close(stream_in);
    if(stream_out>=0)close(stream_out);
    if(stream_directory>=0)close(stream_directory);
    if (pipefd[0] >= 0) close(pipefd[0]);
    if (pipefd[1] >= 0) close(pipefd[1]);
    if (image >= 0) close(image);
    free(broker_envp);
    owned_adapter_free_argv(argv, argc);
    return owned_adapter_values(answer, 2);
}

SplArray *rt_linux_group_launch_broker_v1(const char* program,uint64_t program_len,
        const char* digest,uint64_t digest_len,SplArray* args) {
    return rt_lg_launch_broker_mode_v2(program,program_len,digest,digest_len,args,0,NULL,0,NULL,0,0,-1,NULL);
}
SplArray *rt_linux_group_launch_stream_broker_v2(const char* program,int64_t program_len,
        const char* digest,int64_t digest_len,SplArray* args,int64_t generation,
        const char* root,int64_t root_len,const char* identity,int64_t identity_len,
        const char* delegated,int64_t delegated_len,int64_t deadline) {
    int64_t error=rt_lg_deadline_live_v2(deadline)?rt_linux_group_stream_admit_v2(delegated,delegated_len):errno;
    if(error||generation<=0){int64_t result[2]={0,error?error:EINVAL};return owned_adapter_values(result,2);}
    return rt_lg_launch_broker_mode_v2(program,(uint64_t)program_len,digest,(uint64_t)digest_len,
        args,generation,root,root_len,identity,identity_len,deadline,-1,NULL);
}

SplArray *rt_linux_group_launch_stream_broker_profiled_v3(const char* program,int64_t program_len,
        const char* digest,int64_t digest_len,SplArray* args,int64_t generation,
        const char* root,int64_t root_len,const char* identity,int64_t identity_len,
        const char* delegated,int64_t delegated_len,int64_t deadline,
        const char* broker,int64_t broker_len,const char* policy,int64_t policy_len,SplArray* words) {
    RtGroupStreamProfileV3 profile;int64_t failure[2]={0,EINVAL};
    if(generation<=0||!rt_lg_profile_parse_v3(broker,broker_len,policy,policy_len,words,&profile))
        return owned_adapter_values(failure,2);
    if(!rt_lg_deadline_live_v2(deadline)||!rt_lg_stream_kernel_available_v2()) {
        failure[1]=errno?errno:ENOTSUP;return owned_adapter_values(failure,2);
    }
    int scope=rt_lg_profile_scope_v3(delegated,delegated_len,&profile,0);
    if(scope<0){failure[1]=errno?errno:EACCES;return owned_adapter_values(failure,2);}
    /* Exact verified cgroup descriptor stays open through CLONE_INTO_CGROUP. */
    SplArray* result=rt_lg_launch_broker_mode_v2(program,(uint64_t)program_len,digest,(uint64_t)digest_len,
        args,generation,root,root_len,identity,identity_len,deadline,scope,&profile);
    close(scope);return result;
}

static void rt_lg_stream_exec_failed_v2(int fd,int error) {
    int value=error>0?error:EIO;ssize_t count;
    do count=write(fd,&value,sizeof(value));while(count<0&&errno==EINTR);
    (void)count;_exit(126);
}
static void rt_lg_retain_unlaunched_scope_v2(int parent_fd,int group_fd,const char* name,
        const char* root,const char* identity,int64_t started_ms) {
    rt_linux_group=(RtLinuxGroup){.active=1,.parent_fd=parent_fd,.group_fd=group_fd,
        .pidfd=-1,.pid=0,.leader_reaped=0,.no_child_scope=1,.stream_mode=1,
        .started_ms=started_ms<0?0:started_ms,.timeout_ms=0};
    memcpy(rt_linux_group.name,name,strlen(name)+1);
    memcpy(rt_linux_group.stream_root,root,strlen(root)+1);
    memcpy(rt_linux_group.stream_identity,identity,65);
}
static SplArray *rt_lg_start_mode_v2(const char *program_data,uint64_t program_len,
        const char *digest_data,uint64_t digest_len,SplArray *args,SplArray *environment,
        const char *directory_data,uint64_t directory_len,const char *root_data,uint64_t root_len,
        const char *identity_data,uint64_t identity_len,int64_t memory_limit,int64_t timeout_ms,
        const char *stdout_data,uint64_t stdout_len,const char *stderr_data,uint64_t stderr_len,
        int stream,int64_t launch_deadline,const RtGroupStreamProfileV3* profile) {
    int64_t answer[2] = {0, EINVAL};
    /* Reserve the complete language receipt before any admission/fork effect. */
    SplArray* projected=stream?rt_array_new(2):NULL;
    if(stream&&!projected)return NULL;
    char program[4096], directory[4096], root[4096], stdout_path[4096], stderr_path[4096];
    char expected[65], identity[65], memory_text[64], verify[128];
    int64_t readback = 0, started_ms = -1;
    char **argv = NULL, **envp = NULL;
    int64_t argc = 0; int copy_error = 0;
    int parent_fd = -1, group_fd = -1, exec_fd = -1, cwd_fd = -1, out_fd = -1, err_fd = -1;
    int created = 0, pidfd = -1, in_fd=-1,exec_report[2]={-1,-1};
    pid_t pid = -1;
    if (rt_linux_group.active || memory_limit < 0 || memory_limit > 1125899906842624LL ||
        timeout_ms < 0 || timeout_ms > 604800000 ||
        !rt_lg_copy_text(program_data, program_len, program, sizeof(program)) ||
        !rt_lg_copy_text(directory_data, directory_len, directory, sizeof(directory)) ||
        !rt_lg_copy_text(root_data, root_len, root, sizeof(root)) ||
        (!stream && !rt_lg_copy_text(stdout_data, stdout_len, stdout_path, sizeof(stdout_path))) ||
        (!stream && !rt_lg_copy_text(stderr_data, stderr_len, stderr_path, sizeof(stderr_path))) ||
        !rt_lg_hex_digest(digest_data, digest_len, expected) ||
        !rt_lg_hex_digest(identity_data, identity_len, identity) ||
        program[0] != '/' || directory[0] != '/' || root[0] != '/' ||
        (!stream && (stdout_path[0] != '/' || stderr_path[0] != '/'))) goto done;
    if(stream&&!rt_lg_deadline_live_v2(launch_deadline)){answer[1]=errno;goto done;}
    argv = owned_adapter_copy_argv(program_data, program_len, args, &argc, &copy_error);
    envp = rt_lg_copy_environment(environment);
    if (!argv || !envp) { answer[1] = copy_error ? copy_error : ENOMEM; goto done; }
    exec_fd = profile&&profile->v[11]==1 ? rt_lg_admin_image_v3(program,expected) : rt_lg_pin_image(program, expected);
    cwd_fd = open(directory, O_RDONLY | O_DIRECTORY | O_CLOEXEC | O_NOFOLLOW);
    if (exec_fd < 0 || cwd_fd < 0) {
        answer[1] = errno ? errno : ESTALE; goto done;
    }
    if (rt_lg_delegation.active &&
        (strcmp(root, rt_lg_delegation.attempt) ||
         strcmp(identity, rt_lg_delegation.identity))) { answer[1] = ESTALE; goto done; }
    parent_fd = rt_lg_delegation.active ? rt_lg_delegation_fd() : rt_lg_parent();
    if (parent_fd < 0) { answer[1] = errno ? errno : ENOTSUP; goto done; }
    if (!rt_lg_memory_delegated(parent_fd)) {
        answer[1] = errno ? errno : ENOTSUP; goto done;
    }
    if(profile) {
        char mount[4096],membership[4096],text[128];struct stat expected_root,actual_parent,scope_stat,current_stat;
        int scope=rt_lg_open_absolute_dir(profile->broker),scope_parent=-1,current=-1;
        int64_t observed_memory=0;
        if(scope>=0)scope_parent=openat(scope,"..",O_RDONLY|O_DIRECTORY|O_CLOEXEC|O_NOFOLLOW);
        int valid=rt_lg_delegation.active&&memory_limit>0&&rt_lg_cpu_delegated_v3(parent_fd)&&
            scope>=0&&scope_parent>=0&&fstat(scope,&scope_stat)==0&&
            scope_stat.st_dev==(dev_t)profile->v[3]&&scope_stat.st_ino==(ino_t)profile->v[4]&&
            fstat(rt_lg_delegation.root_fd,&expected_root)==0&&fstat(scope_parent,&actual_parent)==0&&
            expected_root.st_dev==actual_parent.st_dev&&expected_root.st_ino==actual_parent.st_ino&&
            rt_lg_current_mapping(mount,sizeof(mount),membership,sizeof(membership))&&!strcmp(membership,profile->broker)&&
            (current=rt_lg_open_absolute_dir(membership))>=0&&fstat(current,&current_stat)==0&&
            current_stat.st_dev==scope_stat.st_dev&&current_stat.st_ino==scope_stat.st_ino&&
            rt_lg_cpu_readback_v3(scope,profile->v[6],profile->v[7])&&
            rt_lg_read_at(scope,"memory.max",text,sizeof(text))&&rt_lg_number(text,&observed_memory)&&observed_memory==profile->v[9];
        if(scope>=0)close(scope);if(scope_parent>=0)close(scope_parent);if(current>=0)close(current);
        if(!valid){answer[1]=errno?errno:EACCES;goto done;}
    }
    char name[80]; snprintf(name, sizeof(name), "simple-native-%s", identity);
    if (mkdirat(parent_fd, name, 0700) != 0) { answer[1] = errno; goto done; }
    created = 1;
    group_fd = openat(parent_fd, name, O_RDONLY | O_DIRECTORY | O_CLOEXEC | O_NOFOLLOW);
    if (group_fd < 0) { answer[1] = errno; goto done; }
    if (memory_limit == 0) snprintf(memory_text, sizeof(memory_text), "max");
    else snprintf(memory_text, sizeof(memory_text), "%lld", (long long)memory_limit);
    if (!rt_lg_write_at(group_fd, "memory.max", memory_text) ||
        !rt_lg_read_at(group_fd, "memory.max", verify, sizeof(verify)) ||
        (memory_limit == 0 ? (strcmp(verify, "max") != 0 && strcmp(verify, "max\n") != 0) :
            (!rt_lg_number(verify, &readback) || readback != memory_limit)) ||
        !rt_lg_write_at(group_fd, "memory.swap.max", memory_limit == 0 ? "max" : "0") ||
        !rt_lg_read_at(group_fd, "memory.swap.max", verify, sizeof(verify)) ||
        (memory_limit == 0 ? (strcmp(verify, "max") != 0 && strcmp(verify, "max\n") != 0) :
            (!rt_lg_number(verify, &readback) || readback != 0)) ||
        !rt_lg_write_at(group_fd, "memory.oom.group", "1") ||
        !rt_lg_read_at(group_fd, "memory.oom.group", verify, sizeof(verify)) ||
        !rt_lg_number(verify, &readback) || readback != 1 ||
        !rt_lg_read_at(group_fd, "memory.peak", verify, sizeof(verify))) {
        answer[1] = errno ? errno : ENOTSUP; goto done;
    }
    if(profile) {
        char cpu_text[96];snprintf(cpu_text,sizeof(cpu_text),"%lld %lld",(long long)profile->v[1],(long long)profile->v[2]);
        if(!rt_lg_write_at(group_fd,"cpu.max",cpu_text)||!rt_lg_cpu_readback_v3(group_fd,profile->v[1],profile->v[2])) {
            answer[1]=errno?errno:ENOTSUP;goto done;
        }
    }
    if(stream) {
        struct stat input_stat,output_stat;
        int input_flags=fcntl(4,F_GETFL),output_flags=fcntl(5,F_GETFL);
        if(input_flags<0||output_flags<0||fstat(4,&input_stat)||fstat(5,&output_stat)||
           !S_ISFIFO(input_stat.st_mode)||!S_ISFIFO(output_stat.st_mode)||
           (input_flags&O_ACCMODE)!=O_RDONLY||(output_flags&O_ACCMODE)!=O_WRONLY){answer[1]=EINVAL;goto done;}
        in_fd=fcntl(4,F_DUPFD_CLOEXEC,7);out_fd=fcntl(5,F_DUPFD_CLOEXEC,7);err_fd=fcntl(5,F_DUPFD_CLOEXEC,7);
        int moved=fcntl(exec_fd,F_DUPFD_CLOEXEC,7);
        if(in_fd<0||out_fd<0||err_fd<0||moved<0){if(moved>=0)close(moved);answer[1]=errno?errno:EIO;goto done;}
        close(exec_fd);exec_fd=moved;
        int report[2];
        if(pipe(report)!=0){answer[1]=errno;goto done;}
        exec_report[0]=fcntl(report[0],F_DUPFD_CLOEXEC,7);
        exec_report[1]=fcntl(report[1],F_DUPFD_CLOEXEC,7);
        close(report[0]);close(report[1]);
        if(exec_report[0]<0||exec_report[1]<0){answer[1]=errno;goto done;}
    } else {
        out_fd = open(stdout_path, O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC | O_NOFOLLOW, 0600);
        err_fd = open(stderr_path, O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC | O_NOFOLLOW, 0600);
    }
    if (out_fd < 0 || err_fd < 0) { answer[1] = errno; goto done; }
    /* Finish fallible admission before clone: a clock failure must never
     * launch a child and then discard its cleanup authority. */
    started_ms = rt_lg_now_ms();
    if (started_ms < 0) { answer[1] = EIO; goto done; }
#if defined(SYS_clone3) && defined(SYS_execveat) && defined(SYS_close_range)
    if(stream&&!rt_lg_deadline_live_v2(launch_deadline)){answer[1]=errno;goto done;}
    struct clone_args clone = {0};
    clone.flags = CLONE_PIDFD | CLONE_INTO_CGROUP;
    clone.pidfd = (uint64_t)(uintptr_t)&pidfd;
    clone.cgroup = (uint64_t)group_fd;
    clone.exit_signal = SIGCHLD;
    pid = (pid_t)syscall(SYS_clone3, &clone, sizeof(clone));
    if (pid == 0) {
        if(stream) {
            close(exec_report[0]);
            if(dup2(exec_report[1],6)<0)rt_lg_stream_exec_failed_v2(exec_report[1],errno);
            if(fcntl(6,F_SETFD,FD_CLOEXEC)<0)rt_lg_stream_exec_failed_v2(6,errno);
            if(fchdir(cwd_fd)||dup2(in_fd,0)<0||dup2(out_fd,1)<0||dup2(err_fd,2)<0||
               dup2(exec_fd,3)<0||fcntl(3,F_SETFD,FD_CLOEXEC)<0)
                rt_lg_stream_exec_failed_v2(6,errno);
            if(syscall(SYS_close_range,4U,5U,0U)!=0||syscall(SYS_close_range,7U,~0U,0U)!=0)
                rt_lg_stream_exec_failed_v2(6,errno);
            if(!rt_lg_deadline_live_v2(launch_deadline))rt_lg_stream_exec_failed_v2(6,errno);
            syscall(SYS_execveat,3,"",argv,envp,AT_EMPTY_PATH);
            rt_lg_stream_exec_failed_v2(6,errno);
        }
        int input_fd = open("/dev/null", O_RDONLY | O_CLOEXEC);
        if (input_fd < 0 || dup2(input_fd, STDIN_FILENO) < 0) _exit(126);
        if (fchdir(cwd_fd) || dup2(out_fd, STDOUT_FILENO) < 0 ||
            dup2(err_fd, STDERR_FILENO) < 0 || exec_fd < 3) _exit(126);
        if (exec_fd != 3 && dup2(exec_fd, 3) < 0) _exit(126);
        if (fcntl(3, F_SETFD, FD_CLOEXEC) < 0) _exit(126);
        if (syscall(SYS_close_range, 4U, ~0U, 0U) != 0) _exit(126);
        syscall(SYS_execveat, 3, "", argv, envp, AT_EMPTY_PATH);
        _exit(127);
    }
#else
    answer[1] = ENOTSUP; goto done;
#endif
    if (pid < 0) { answer[1] = errno ? errno : ENOTSUP; goto done; }
    /* CLONE_PIDFD stores the allocated descriptor before clone3 returns
     * success (clone(2)). No fallible work belongs between this successful
     * spawn and returning the lease. Cancellation/collection failures keep
     * these handles owned, instead of entering a blocking best-effort reap. */
    rt_linux_group = (RtLinuxGroup){.active=1, .parent_fd=parent_fd,
        .group_fd=group_fd, .pidfd=pidfd, .pid=pid,
        .started_ms=started_ms, .timeout_ms=timeout_ms};
    memcpy(rt_linux_group.name, name, strlen(name) + 1);
    if(stream){rt_linux_group.stream_mode=1;
        memcpy(rt_linux_group.stream_root,root,strlen(root)+1);
        memcpy(rt_linux_group.stream_identity,identity,65);
        rt_linux_group.residue_move=profile&&profile->v[12]==1;}
    answer[0] = 1; answer[1] = 0;
    parent_fd = group_fd = pidfd = -1; created = 0;
    if(stream) {
        /* The active cgroup/pidfd lease is installed BEFORE exec confirmation.
         * An error receipt still carries token1 and must be drained/collected. */
        close(4);close(5);close(exec_report[1]);exec_report[1]=-1;
        struct pollfd ready={exec_report[0],POLLIN|POLLHUP,0};
        int observed=poll(&ready,1,5000);
        int exec_error=0;ssize_t count=observed>0?read(exec_report[0],&exec_error,sizeof(exec_error)):-1;
        if(observed<=0||count<0)answer[1]=observed==0?ETIMEDOUT:(errno?errno:EIO);
        else if(count!=0)answer[1]=count==sizeof(exec_error)&&exec_error>0?exec_error:EPROTO;
    }
done:
    if(stream&&created&&parent_fd>=0) {
        /* If rollback fails after creating a scope, keep the real FD owner and
         * return its token even though no child cloned. Never label this a
         * no-effect rejection or lose cleanup authority on permission failure. */
        if(unlinkat(parent_fd,name,AT_REMOVEDIR)!=0) {
            rt_lg_retain_unlaunched_scope_v2(parent_fd,group_fd,name,root,identity,started_ms);
            answer[0]=1;if(!answer[1])answer[1]=errno?errno:EIO;
            parent_fd=group_fd=-1;
        }
        created=0;
    }
    if(in_fd>=0)close(in_fd);
    if(exec_report[0]>=0)close(exec_report[0]);
    if(exec_report[1]>=0)close(exec_report[1]);
    if (out_fd >= 0) close(out_fd);
    if (err_fd >= 0) close(err_fd);
    if (exec_fd >= 0) close(exec_fd);
    if (cwd_fd >= 0) close(cwd_fd);
    if (group_fd >= 0) close(group_fd);
    if (created && parent_fd >= 0) (void)unlinkat(parent_fd, name, AT_REMOVEDIR);
    if (parent_fd >= 0) close(parent_fd);
    owned_adapter_free_argv(argv, argc);
    rt_lg_free_strings(envp);
    if(stream) {
        if(answer[0]>0)rt_linux_group.stream_start_error=(int)answer[1];
        if(!owned_adapter_fill_reserved_values(projected,answer,2)){rt_array_free(projected);return NULL;}
        return projected;
    }
    return owned_adapter_values(answer, 2);
}

SplArray *rt_linux_group_start_v1(const char* program,uint64_t program_len,const char* digest,
        uint64_t digest_len,SplArray* args,SplArray* environment,const char* directory,uint64_t directory_len,
        const char* root,uint64_t root_len,const char* identity,uint64_t identity_len,int64_t memory,
        int64_t timeout,const char* output,uint64_t output_len,const char* error,uint64_t error_len) {
    return rt_lg_start_mode_v2(program,program_len,digest,digest_len,args,environment,directory,directory_len,
        root,root_len,identity,identity_len,memory,timeout,output,output_len,error,error_len,0,0,NULL);
}
SplArray *rt_linux_group_start_stream_v2(const char* program,int64_t program_len,const char* digest,
        int64_t digest_len,SplArray* args,SplArray* environment,const char* directory,int64_t directory_len,
        const char* root,int64_t root_len,const char* identity,int64_t identity_len,int64_t memory,
        int64_t timeout,int64_t deadline) {
    return rt_lg_start_mode_v2(program,(uint64_t)program_len,digest,(uint64_t)digest_len,args,environment,
        directory,(uint64_t)directory_len,root,(uint64_t)root_len,identity,(uint64_t)identity_len,
        memory,timeout,NULL,0,NULL,0,1,deadline,NULL);
}

SplArray *rt_linux_group_start_stream_profiled_v3(const char* program,int64_t program_len,const char* digest,
        int64_t digest_len,SplArray* args,SplArray* environment,const char* directory,int64_t directory_len,
        const char* root,int64_t root_len,const char* identity,int64_t identity_len,int64_t memory,
        int64_t timeout,int64_t deadline,const char* broker,int64_t broker_len,
        const char* policy,int64_t policy_len,SplArray* words) {
    RtGroupStreamProfileV3 profile;
    if(!rt_lg_profile_parse_v3(broker,broker_len,policy,policy_len,words,&profile)) {
        int64_t failure[2]={0,EINVAL};return owned_adapter_values(failure,2);
    }
    return rt_lg_start_mode_v2(program,(uint64_t)program_len,digest,(uint64_t)digest_len,args,environment,
        directory,(uint64_t)directory_len,root,(uint64_t)root_len,identity,(uint64_t)identity_len,
        memory,timeout,NULL,0,NULL,0,1,deadline,&profile);
}

SplArray *rt_linux_group_poll_v1(int64_t token) {
    if (token != 1 || !rt_linux_group.active) return rt_lg_observation(EINVAL);
    return rt_lg_observation(rt_lg_poll(&rt_linux_group));
}

int64_t rt_linux_group_cancel_v1(int64_t token) {
    if (token != 1 || !rt_linux_group.active || rt_linux_group.collected) return EINVAL;
    rt_linux_group.cancelled = 1;
    return rt_lg_kill(&rt_linux_group) ? 0 : (errno ? errno : EIO);
}

SplArray *rt_linux_group_collect_v1(int64_t token) {
    if (token != 1 || !rt_linux_group.active || rt_linux_group.collected)
        return rt_lg_observation(EINVAL);
    int error = rt_lg_poll(&rt_linux_group);
    if (error) return rt_lg_observation(error);
    if (!rt_linux_group.leader_reaped || !rt_linux_group.tree_empty)
        return rt_lg_observation(EBUSY);
    if (unlinkat(rt_linux_group.parent_fd, rt_linux_group.name, AT_REMOVEDIR) != 0)
        return rt_lg_observation(errno ? errno : EIO);
    close(rt_linux_group.pidfd);
    close(rt_linux_group.group_fd);
    close(rt_linux_group.parent_fd);
    rt_linux_group.collected = 1;
    return rt_lg_observation(0);
}

/* Projection only: retain actual collected evidence after destructive cleanup.
 * No poll, wait, cgroup or file operation is performed by this query. */
int64_t rt_linux_group_stream_recover_lease_v2(const char* root_data,int64_t root_len,
        const char* identity_data,int64_t identity_len) {
    char root[4096],identity[65];
    if(!rt_lg_copy_text(root_data,(uint64_t)root_len,root,sizeof(root))||
       !rt_lg_hex_digest(identity_data,(uint64_t)identity_len,identity))return -2;
    if(!rt_linux_group.active)return 0;
    if(!rt_linux_group.stream_mode||strcmp(rt_linux_group.stream_root,root)||
       strcmp(rt_linux_group.stream_identity,identity))return -2;
    return 1;
}
/* Classification is a projection of actual retained native scope state.
 * A no-child scope can never be used as a reaped-leader observation. */
int64_t rt_linux_group_stream_no_child_scope_v2(const char* root,int64_t root_len,
        const char* identity,int64_t identity_len) {
    int64_t matched=rt_linux_group_stream_recover_lease_v2(root,root_len,identity,identity_len);
    if(matched<=0)return -2;
    if(!rt_linux_group.no_child_scope)return 0;
    return rt_linux_group.collected?2:1;
}
int64_t rt_linux_group_stream_collect_no_child_v2(const char* root,int64_t root_len,
        const char* identity,int64_t identity_len) {
    int64_t kind=rt_linux_group_stream_no_child_scope_v2(root,root_len,identity,identity_len);
    if(kind==2)return 0; /* retained actual no-child cleanup, not a second collect */
    if(kind!=1)return ESTALE;
    RtLinuxGroup* owner=&rt_linux_group;
    if(owner->group_fd<0) {
        owner->group_fd=openat(owner->parent_fd,owner->name,O_RDONLY|O_DIRECTORY|O_CLOEXEC|O_NOFOLLOW);
        if(owner->group_fd<0)return errno?errno:EIO;
    }
    int populated=1;
    if(!rt_lg_populated(owner->group_fd,&populated))return errno?errno:EIO;
    if(populated) {
        if(!rt_lg_kill(owner))return errno?errno:EIO;
        return EBUSY; /* wait for actual cgroup.events empty on a later turn */
    }
    if(unlinkat(owner->parent_fd,owner->name,AT_REMOVEDIR)!=0)return errno?errno:EIO;
    close(owner->group_fd);close(owner->parent_fd);
    owner->group_fd=owner->parent_fd=-1;owner->collected=1;owner->tree_empty=1;
    /* leader_reaped remains false: no child ever existed in this owner. */
    return 0;
}
SplArray *rt_linux_group_collected_stream_v2(int64_t token) {
    return rt_lg_observation(token==1&&rt_linux_group.active&&rt_linux_group.collected&&
        !rt_linux_group.no_child_scope?0:EINVAL);
}
int64_t rt_linux_group_stream_release_inherited_v2(void) {
    if(rt_linux_group.active&&!rt_linux_group.collected)return EBUSY;
    if(close(4)!=0&&errno!=EBADF)return errno;
    if(close(5)!=0&&errno!=EBADF)return errno;
    return 0;
}

SplArray *rt_linux_group_available_capacity_v1(const char *path_data, uint64_t path_len) {
    int64_t result[3] = {EINVAL, 0, 0};
    char path[4096], line[256];
    if (!rt_lg_copy_text(path_data, path_len, path, sizeof(path)) || path[0] != '/')
        return owned_adapter_values(result, 3);
    FILE *file = fopen("/proc/meminfo", "re");
    if (!file) { result[0] = errno; return owned_adapter_values(result, 3); }
    int64_t available = 0;
    while (fgets(line, sizeof(line), file)) {
        if (strncmp(line, "MemAvailable:", 13) == 0) {
            long long kb = 0;
            if (sscanf(line, "MemAvailable: %lld kB", &kb) == 1 &&
                kb > 0 && kb <= INT64_MAX / 1024) available = (int64_t)kb * 1024;
            break;
        }
    }
    fclose(file);
    int parent = rt_lg_delegation.active ? rt_lg_delegation_fd() : rt_lg_parent();
    if (parent < 0 || available <= 0) {
        if (parent >= 0) close(parent);
        result[0] = ENOTSUP; return owned_adapter_values(result, 3);
    }
    if (!rt_lg_capacity_capability(parent)) {
        result[0] = errno ? errno : ENOTSUP;
        close(parent); return owned_adapter_values(result, 3);
    }
    char maximum[128], current[128]; int64_t max_bytes = 0, used = 0;
    if (!rt_lg_read_at(parent, "memory.max", maximum, sizeof(maximum)) ||
        !rt_lg_read_at(parent, "memory.current", current, sizeof(current)) ||
        !rt_lg_number(current, &used)) {
        close(parent); result[0] = ENOTSUP; return owned_adapter_values(result, 3);
    }
    close(parent);
    if (strcmp(maximum, "max\n") != 0 && strcmp(maximum, "max") != 0) {
        if (!rt_lg_number(maximum, &max_bytes)) {
            result[0] = EPROTO; return owned_adapter_values(result, 3);
        }
        int64_t headroom = max_bytes > used ? max_bytes - used : 0;
        if (headroom < available) available = headroom;
    }
    struct statvfs volume;
    if (available <= 0 || statvfs(path, &volume) != 0 ||
        volume.f_frsize == 0 || volume.f_bavail > INT64_MAX / volume.f_frsize) {
        result[0] = errno ? errno : ENOSPC; return owned_adapter_values(result, 3);
    }
    result[0] = 0; result[1] = available;
    result[2] = (int64_t)(volume.f_bavail * volume.f_frsize);
    return owned_adapter_values(result, 3);
}
