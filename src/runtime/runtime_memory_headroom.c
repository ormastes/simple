/* Shared narrow host provider: also linked into the Rust runtime archive.
 * Preserve windows_capacity_headroom_v1 semantics: min(AvailPhys, AvailPageFile).
 * On Darwin (macOS), report reclaimable/free physical headroom bytes via Mach
 * host_statistics64(HOST_VM_INFO64) bounded by sysctlbyname("hw.memsize").
 * On Linux, report /proc/meminfo MemAvailable (fallback MemFree) bounded by the
 * tightest enclosing cgroup v2 memory.max - (memory.current - inactive_file)
 * (and cgroup v1 memory.limit_in_bytes - memory.usage_in_bytes when mounted).
 */
#include "runtime.h"
#include <limits.h>
#include <string.h>
#if defined(_WIN32)
#include <windows.h>
#include <psapi.h>
#elif defined(__APPLE__)
#include <mach/mach_host.h>
#include <mach/mach_init.h>
#include <mach/mach_port.h>
#include <mach/vm_statistics.h>
#include <sys/sysctl.h>
#elif defined(__linux__)
#include <fcntl.h>
#include <unistd.h>
#endif

#if defined(__linux__)
static ssize_t rt_mem_read_file_v1(const char *path, char *buf, size_t cap) {
    if (!path || !buf || cap < 2) return -1;
    int open_flags = O_RDONLY;
#ifdef O_CLOEXEC
    open_flags |= O_CLOEXEC;
#endif
    int fd = open(path, open_flags);
    if (fd < 0) return -1;
    size_t off = 0;
    while (off + 1 < cap) {
        ssize_t n = read(fd, buf + off, cap - 1 - off);
        if (n < 0) {
            close(fd);
            return -1;
        }
        if (n == 0) break;
        off += (size_t)n;
    }
    close(fd);
    buf[off] = '\0';
    return (ssize_t)off;
}

static int rt_mem_parse_u64_prefix_v1(const char *p, uint64_t *out) {
    while (*p == ' ' || *p == '\t') p++;
    if (*p < '0' || *p > '9') return 0;
    uint64_t val = 0;
    while (*p >= '0' && *p <= '9') {
        uint64_t digit = (uint64_t)(*p - '0');
        if (val > (UINT64_MAX - digit) / 10ULL) return 0;
        val = val * 10ULL + digit;
        p++;
    }
    *out = val;
    return 1;
}

static int rt_mem_read_u64_file_v1(const char *path, uint64_t *out) {
    char buf[128];
    if (rt_mem_read_file_v1(path, buf, sizeof(buf)) <= 0) return 0;
    return rt_mem_parse_u64_prefix_v1(buf, out);
}

static int rt_mem_find_key_u64_v1(const char *buf, const char *key, uint64_t *out) {
    size_t klen = strlen(key);
    const char *line = buf;
    while (*line != '\0') {
        const char *eol = strchr(line, '\n');
        size_t len = eol ? (size_t)(eol - line) : strlen(line);
        if (len > klen && strncmp(line, key, klen) == 0) {
            if (rt_mem_parse_u64_prefix_v1(line + klen, out)) return 1;
        }
        if (!eol) break;
        line = eol + 1;
    }
    return 0;
}

static uint64_t rt_mem_clamp_cgroup_v2_v1(uint64_t headroom, const char *cg_buf) {
    const char *line = cg_buf;
    const char *rel = NULL;
    size_t rel_len = 0;
    while (*line != '\0') {
        const char *eol = strchr(line, '\n');
        size_t len = eol ? (size_t)(eol - line) : strlen(line);
        while (len > 0 && line[len - 1] == '\r') len--;
        if (len >= 4 && strncmp(line, "0::/", 4) == 0) {
            rel = line + 3;
            rel_len = len - 3;
            break;
        }
        if (!eol) break;
        line = eol + 1;
    }
    if (!rel || rel_len == 0) return headroom;

    const char *root = "/sys/fs/cgroup";
    size_t root_len = strlen(root);
    char dir[1024];
    if (root_len + rel_len + 32 >= sizeof(dir)) return headroom;
    memcpy(dir, root, root_len);
    if (rel_len == 1 && rel[0] == '/') {
        dir[root_len] = '\0';
    } else {
        memcpy(dir + root_len, rel, rel_len);
        dir[root_len + rel_len] = '\0';
        size_t dlen = strlen(dir);
        while (dlen > root_len && dir[dlen - 1] == '/') {
            dir[--dlen] = '\0';
        }
    }
    if (strstr(dir, "..") != NULL) return headroom;

    for (;;) {
        char path[1088];
        size_t dlen = strlen(dir);
        if (dlen + 24 < sizeof(path)) {
            memcpy(path, dir, dlen);
            memcpy(path + dlen, "/memory.max", 12);
            uint64_t cg_max = 0;
            if (rt_mem_read_u64_file_v1(path, &cg_max) && cg_max > 0) {
                uint64_t cg_cur = 0;
                memcpy(path + dlen, "/memory.current", 16);
                (void)rt_mem_read_u64_file_v1(path, &cg_cur);

                uint64_t inactive_file = 0;
                char stat_buf[4096];
                memcpy(path + dlen, "/memory.stat", 13);
                if (rt_mem_read_file_v1(path, stat_buf, sizeof(stat_buf)) > 0) {
                    (void)rt_mem_find_key_u64_v1(stat_buf, "inactive_file ", &inactive_file);
                }
                uint64_t used = (cg_cur > inactive_file) ? (cg_cur - inactive_file) : 0;
                /* Floor an exhausted cgroup at 1 KiB (> 0) so Simple callers do
                 * not mistake 0 for "provider unavailable" and fall back to
                 * uncapped host /proc/meminfo. */
                uint64_t spare = (cg_max > used) ? (cg_max - used) : 1024ULL;
                if (spare < 1024ULL && cg_max >= 1024ULL) spare = 1024ULL;
                if (spare < headroom) headroom = spare;
            }
        }
        if (dlen <= root_len) break;
        char *slash = strrchr(dir, '/');
        if (!slash || (size_t)(slash - dir) < root_len) break;
        *slash = '\0';
    }
    return headroom;
}

static uint64_t rt_mem_clamp_cgroup_v1_v1(uint64_t headroom) {
    uint64_t limit = 0;
    if (!rt_mem_read_u64_file_v1("/sys/fs/cgroup/memory/memory.limit_in_bytes", &limit)) {
        return headroom;
    }
    /* Kernel unlimited sentinel on 64-bit is ~PAGE_ALIGN(LONG_MAX) (>= 1<<60). */
    if (limit == 0 || limit >= (1ULL << 60)) return headroom;
    uint64_t usage = 0;
    (void)rt_mem_read_u64_file_v1("/sys/fs/cgroup/memory/memory.usage_in_bytes", &usage);
    uint64_t spare = (limit > usage) ? (limit - usage) : 1024ULL;
    if (spare < 1024ULL && limit >= 1024ULL) spare = 1024ULL;
    if (spare < headroom) headroom = spare;
    return headroom;
}
#endif

int64_t rt_host_memory_headroom_bytes_v1(void) {
#if defined(_WIN32)
    MEMORYSTATUSEX status;
    memset(&status, 0, sizeof(status));
    status.dwLength = sizeof(status);
    if (!GlobalMemoryStatusEx(&status)) return 0;
    if (status.ullAvailPhys > (uint64_t)INT64_MAX) return 0;
    if (status.ullAvailPageFile > (uint64_t)INT64_MAX) return 0;
    uint64_t headroom = status.ullAvailPhys < status.ullAvailPageFile
        ? status.ullAvailPhys
        : status.ullAvailPageFile;
    return (int64_t)headroom;
#elif defined(__APPLE__)
    uint64_t total_mem = 0;
    size_t total_len = sizeof(total_mem);
    if (sysctlbyname("hw.memsize", &total_mem, &total_len, NULL, 0) != 0 ||
        total_len != sizeof(total_mem) || total_mem == 0) {
        total_mem = 0;
    }

    mach_port_t host = mach_host_self();
    vm_size_t page_size = 0;
    kern_return_t page_kr = host_page_size(host, &page_size);
    vm_statistics64_data_t vmstat;
    memset(&vmstat, 0, sizeof(vmstat));
    mach_msg_type_number_t count = HOST_VM_INFO64_COUNT;
    kern_return_t stat_kr = host_statistics64(
        host, HOST_VM_INFO64, (host_info64_t)&vmstat, &count);
    mach_port_deallocate(mach_task_self(), host);

    if (page_kr != KERN_SUCCESS || stat_kr != KERN_SUCCESS || page_size == 0) {
        return 0;
    }
    uint64_t avail_pages = (uint64_t)vmstat.free_count
        + (uint64_t)vmstat.inactive_count
        + (uint64_t)vmstat.speculative_count
        + (uint64_t)vmstat.purgeable_count;
    if (avail_pages > (uint64_t)INT64_MAX / (uint64_t)page_size) {
        return 0;
    }
    uint64_t headroom = avail_pages * (uint64_t)page_size;
    if (total_mem > 0 && headroom > total_mem) {
        headroom = total_mem;
    }
    if (headroom > (uint64_t)INT64_MAX) {
        return 0;
    }
    return (int64_t)headroom;
#elif defined(__linux__)
    char meminfo[4096];
    if (rt_mem_read_file_v1("/proc/meminfo", meminfo, sizeof(meminfo)) <= 0) {
        return 0;
    }
    uint64_t avail_kib = 0;
    if (!rt_mem_find_key_u64_v1(meminfo, "MemAvailable:", &avail_kib) || avail_kib == 0) {
        if (!rt_mem_find_key_u64_v1(meminfo, "MemFree:", &avail_kib) || avail_kib == 0) {
            return 0;
        }
    }
    if (avail_kib > (uint64_t)INT64_MAX / 1024ULL) {
        return 0;
    }
    uint64_t headroom = avail_kib * 1024ULL;
    char cg_buf[2048];
    if (rt_mem_read_file_v1("/proc/self/cgroup", cg_buf, sizeof(cg_buf)) > 0) {
        headroom = rt_mem_clamp_cgroup_v2_v1(headroom, cg_buf);
    }
    headroom = rt_mem_clamp_cgroup_v1_v1(headroom);
    if (headroom > (uint64_t)INT64_MAX) {
        headroom = (uint64_t)INT64_MAX;
    }
    return (int64_t)headroom;
#else
    return 0;
#endif
}

/* Commit headroom (CommitLimit - CommitTotal) * PageSize via
 * K32GetPerformanceInfo, resolved with GetProcAddress because the symbol
 * lives in kernel32 on modern Windows. Use the SDK's typed layout: PageSize is at
 * offset 80 on Win64; offset 88 contains HandleCount and ProcessCount.
 * Same interpreter-first rationale as rt_host_memory_headroom_bytes_v1.
 * Returns 0 when unavailable; callers keep the extern path as fallback. */
int64_t rt_host_commit_headroom_bytes_v1(void) {
#if defined(_WIN32)
    HMODULE kernel32 = GetModuleHandleW(L"kernel32");
    if (!kernel32) return 0;
    typedef BOOL (WINAPI *QueryCommitFn)(PPERFORMANCE_INFORMATION, DWORD);
    QueryCommitFn query = (QueryCommitFn)(void (*)(void))GetProcAddress(kernel32, "K32GetPerformanceInfo");
    if (!query) return 0;
    PERFORMANCE_INFORMATION info;
    memset(&info, 0, sizeof(info));
    info.cb = (uint32_t)sizeof(info);
    if (query(&info, (DWORD)sizeof(info)) == 0) return 0;
    uint64_t commit_total = info.CommitTotal;
    uint64_t commit_limit = info.CommitLimit;
    uint64_t page_size = info.PageSize;
    if (commit_limit < commit_total || page_size == 0) return 0;
    uint64_t headroom_pages = commit_limit - commit_total;
    if (headroom_pages > (uint64_t)INT64_MAX / page_size) return 0;
    return (int64_t)(headroom_pages * page_size);
#else
    return 0;
#endif
}
