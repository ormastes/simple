/* Non-Windows test: POSIX root-owned no-follow authority walk & read. */
#if defined(_WIN32)
#include <stdio.h>
int main(void) {
    puts("SKIP: rt_root_owned_read_selfcheck is POSIX-only; no Windows build");
    return 77;
}
#else
#define _GNU_SOURCE
#include <assert.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

typedef struct SplArray SplArray;
extern int64_t rt_dir_is_root_owned_no_follow_tagged_v1(int64_t path_value);
extern int64_t rt_file_read_root_owned_no_follow_bounded_tagged_v1(int64_t path_value, int64_t max_bytes);
extern int64_t rt_file_read_regular_no_follow_last_failure(void);
extern int64_t rt_string_new(const uint8_t* data, uint64_t len);
extern int64_t rt_array_bytes_basis_len(SplArray* a);
extern int64_t rt_array_bytes_basis_ptr(SplArray* a);
extern void rt_array_free(SplArray* a);
extern int64_t rt_string_free(int64_t s);
extern int __real_fstat(int fd, struct stat* st);

enum FaultMode {
    FAULT_NONE = 0,
    FAULT_FAKE_ROOT_ALL,
    FAULT_DIR_GROUP_WRITABLE,
    FAULT_DIR_WORLD_WRITABLE,
    FAULT_DIR_NON_ROOT,
    FAULT_FILE_NON_ROOT,
    FAULT_FILE_GROUP_WRITABLE,
    FAULT_POST_READ_CHMOD,
    FAULT_POST_READ_INO_SWAP
};

static int g_active = 0;
static enum FaultMode g_fault = FAULT_NONE;
static dev_t g_test_root_dev = 0;
static ino_t g_test_root_ino = 0;
static ino_t g_bad_dir_ino = 0;
static ino_t g_file_ino = 0;
static int g_file_fstat_calls = 0;

int __wrap_fstat(int fd, struct stat* st) {
    int rc = __real_fstat(fd, st);
    if (rc != 0 || !g_active || g_fault == FAULT_NONE) {
        return rc;
    }
    if (S_ISDIR(st->st_mode)) {
        /* Spoof walked directories as UID 0 and non-group/non-world-writable
         * unless the targeted test inode is injecting a specific fault. */
        st->st_uid = 0;
        st->st_mode &= ~(S_IWGRP | S_IWOTH);
        if (g_bad_dir_ino != 0 && st->st_ino == g_bad_dir_ino && st->st_dev == g_test_root_dev) {
            if (g_fault == FAULT_DIR_GROUP_WRITABLE) st->st_mode |= S_IWGRP;
            else if (g_fault == FAULT_DIR_WORLD_WRITABLE) st->st_mode |= S_IWOTH;
            else if (g_fault == FAULT_DIR_NON_ROOT) st->st_uid = 1000;
        }
        if (g_test_root_ino != 0 && st->st_ino == g_test_root_ino && st->st_dev == g_test_root_dev &&
            g_fault == FAULT_DIR_NON_ROOT && g_bad_dir_ino == 0) {
            st->st_uid = 1000;
        }
    } else if (S_ISREG(st->st_mode) && g_file_ino != 0 &&
               st->st_ino == g_file_ino && st->st_dev == g_test_root_dev) {
        g_file_fstat_calls++;
        st->st_uid = 0;
        st->st_mode &= ~(S_IWGRP | S_IWOTH);
        if (g_fault == FAULT_FILE_NON_ROOT) {
            st->st_uid = 1000;
        } else if (g_fault == FAULT_FILE_GROUP_WRITABLE) {
            st->st_mode |= S_IWGRP;
        } else if (g_fault == FAULT_POST_READ_CHMOD && g_file_fstat_calls >= 2) {
            st->st_mode |= S_IWOTH;
        } else if (g_fault == FAULT_POST_READ_INO_SWAP && g_file_fstat_calls >= 2) {
            st->st_ino += 1;
        }
    }
    return 0;
}

static void assert_read_fails(const char* path, int64_t expected_arm) {
    const int64_t rt_nil = 3;
    int64_t rv = rt_file_read_root_owned_no_follow_bounded_tagged_v1((int64_t)(uintptr_t)path, 4096);
    assert(rv == rt_nil);
    assert(rt_file_read_regular_no_follow_last_failure() == expected_arm);
}

int main(void) {
    char tmpl[] = "/var/tmp/simple-ro-check-XXXXXX";
    char base[512];
    char* root = mkdtemp(tmpl);
    if (!root) {
        fprintf(stderr, "mkdtemp in /var/tmp failed\n");
        return 1;
    }
    assert(strlen(root) < sizeof(base) - 128);
    strcpy(base, root);

    char sub[512], file_path[512], link_dir[512], link_file[512];
    snprintf(sub, sizeof(sub), "%s/staged-plans", base);
    snprintf(file_path, sizeof(file_path), "%s/record.wire", sub);
    snprintf(link_dir, sizeof(link_dir), "%s/alias-dir", base);
    snprintf(link_file, sizeof(link_file), "%s/alias.wire", sub);

    assert(mkdir(sub, 0755) == 0);
    int fd = open(file_path, O_WRONLY | O_CREAT | O_EXCL, 0644);
    assert(fd >= 0);
    const char payload[] = "issued-plan-payload-v1\n";
    assert(write(fd, payload, sizeof(payload) - 1) == (ssize_t)(sizeof(payload) - 1));
    close(fd);
    assert(symlink(sub, link_dir) == 0);
    assert(symlink(file_path, link_file) == 0);

    struct stat st;
    assert(lstat(base, &st) == 0);
    g_test_root_dev = st.st_dev;
    g_test_root_ino = st.st_ino;
    assert(lstat(sub, &st) == 0);
    g_bad_dir_ino = st.st_ino;
    assert(lstat(file_path, &st) == 0);
    g_file_ino = st.st_ino;

    /* Note: /var/tmp itself is sticky 1777 (world-writable), so real walk
     * without spoofing /var/tmp must fail on real host even for /etc/hosts vs /var/tmp! */
    assert(rt_dir_is_root_owned_no_follow_tagged_v1((int64_t)(uintptr_t)"/tmp") == 0);
    assert(rt_dir_is_root_owned_no_follow_tagged_v1((int64_t)(uintptr_t)base) == 0);
    assert_read_fails(file_path, 1);

    /* Real host positive/negative checks on /etc/hosts and /etc/os-release (if present). */
    struct stat etc_st;
    if (lstat("/etc", &etc_st) == 0 && S_ISDIR(etc_st.st_mode) && etc_st.st_uid == 0 &&
        (etc_st.st_mode & (S_IWGRP | S_IWOTH)) == 0) {
        assert(rt_dir_is_root_owned_no_follow_tagged_v1((int64_t)(uintptr_t)"/etc") == 1);
        if (lstat("/etc/hosts", &etc_st) == 0 && S_ISREG(etc_st.st_mode) && etc_st.st_uid == 0 &&
            (etc_st.st_mode & (S_IWGRP | S_IWOTH)) == 0) {
            int64_t rv = rt_file_read_root_owned_no_follow_bounded_tagged_v1(
                (int64_t)(uintptr_t)"/etc/hosts", 65536);
            assert(rv != 3);
            assert(rt_file_read_regular_no_follow_last_failure() == 100);
            assert(rt_array_bytes_basis_len((SplArray*)(uintptr_t)rv) > 0);
            rt_array_free((SplArray*)(uintptr_t)rv);
        }
    }

    /* Fault-injected checks (simulate safe root-owned /var/tmp ancestors + target). */
    g_active = 1;
    g_fault = FAULT_FAKE_ROOT_ALL;
    assert(rt_dir_is_root_owned_no_follow_tagged_v1((int64_t)(uintptr_t)sub) == 1);
    {
        int64_t tagged = rt_string_new((const uint8_t*)file_path, (uint64_t)strlen(file_path));
        int64_t rv = rt_file_read_root_owned_no_follow_bounded_tagged_v1(tagged, 4096);
        assert(rv != 3);
        assert(rt_file_read_regular_no_follow_last_failure() == 100);
        SplArray* arr = (SplArray*)(uintptr_t)rv;
        assert(rt_array_bytes_basis_len(arr) == (int64_t)(sizeof(payload) - 1));
        assert(memcmp((const void*)(uintptr_t)rt_array_bytes_basis_ptr(arr), payload, sizeof(payload) - 1) == 0);
        rt_array_free(arr);
        rt_string_free(tagged);
    }

    /* Symlink directory and symlink leaf must fail even under root-owned parents. */
    {
        char via_link_dir[512];
        snprintf(via_link_dir, sizeof(via_link_dir), "%s/record.wire", link_dir);
        assert(rt_dir_is_root_owned_no_follow_tagged_v1((int64_t)(uintptr_t)link_dir) == 0);
        assert_read_fails(via_link_dir, 8);
        assert_read_fails(link_file, 8);
    }

    /* Embedded NUL in tagged RuntimeValue text must be rejected (arm 2). */
    {
        char nul_path[512];
        size_t flen = strlen(file_path);
        memcpy(nul_path, file_path, flen);
        nul_path[flen] = '\0';
        nul_path[flen + 1] = 'x';
        int64_t nul_tagged = rt_string_new((const uint8_t*)nul_path, (uint64_t)(flen + 2));
        assert(rt_dir_is_root_owned_no_follow_tagged_v1(nul_tagged) == 0);
        assert(rt_file_read_root_owned_no_follow_bounded_tagged_v1(nul_tagged, 4096) == 3);
        assert(rt_file_read_regular_no_follow_last_failure() == 2);
        rt_string_free(nul_tagged);
    }

    g_fault = FAULT_DIR_GROUP_WRITABLE;
    assert(rt_dir_is_root_owned_no_follow_tagged_v1((int64_t)(uintptr_t)sub) == 0);
    assert_read_fails(file_path, 1);

    g_fault = FAULT_DIR_WORLD_WRITABLE;
    assert(rt_dir_is_root_owned_no_follow_tagged_v1((int64_t)(uintptr_t)sub) == 0);
    assert_read_fails(file_path, 1);

    g_fault = FAULT_DIR_NON_ROOT;
    assert(rt_dir_is_root_owned_no_follow_tagged_v1((int64_t)(uintptr_t)sub) == 0);
    assert_read_fails(file_path, 1);

    g_fault = FAULT_FILE_NON_ROOT;
    assert_read_fails(file_path, 1);

    g_fault = FAULT_FILE_GROUP_WRITABLE;
    assert_read_fails(file_path, 1);

    g_fault = FAULT_POST_READ_CHMOD;
    g_file_fstat_calls = 0;
    assert_read_fails(file_path, 1);

    g_fault = FAULT_POST_READ_INO_SWAP;
    g_file_fstat_calls = 0;
    assert_read_fails(file_path, 1);

    g_active = 0;
    unlink(link_file);
    unlink(link_dir);
    unlink(file_path);
    rmdir(sub);
    rmdir(base);
    puts("rt_root_owned_read_selfcheck: PASS (12/12 cases)");
    return 0;
}
#endif
