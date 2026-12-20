/*
 * simple_landlock_exec.c — Unprivileged Linux Landlock worker write confinement.
 *
 * Implements Section 5.4 of doc/03_plan/infra/workspace/workspace_directory_release_architecture.md:
 *   - Queries running kernel Landlock ABI (requires ABI >= 3 for REFER + TRUNCATE).
 *   - Sanitizes inherited FDs > 2 before confinement so leaked writable source handles
 *     cannot bypass Landlock path enforcement.
 *   - Sets PR_SET_NO_NEW_PRIVS and applies landlock_restrict_self once per worker tree
 *     so descendants inherit confinement without per-exec ruleset stacking.
 *   - Truthfully reports metadata_immutability=false (Landlock does not restrict chmod/utime).
 */

#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <linux/landlock.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/prctl.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>

#ifndef LANDLOCK_ACCESS_FS_REFER
#define LANDLOCK_ACCESS_FS_REFER (1ULL << 13)
#endif

#ifndef LANDLOCK_ACCESS_FS_TRUNCATE
#define LANDLOCK_ACCESS_FS_TRUNCATE (1ULL << 14)
#endif

static int ll_create_ruleset(const struct landlock_ruleset_attr *attr, size_t size, __u32 flags) {
    return (int)syscall(__NR_landlock_create_ruleset, attr, size, flags);
}

static int ll_add_rule(int ruleset_fd, enum landlock_rule_type rule_type,
                       const void *rule_attr, __u32 flags) {
    return (int)syscall(__NR_landlock_add_rule, ruleset_fd, rule_type, rule_attr, flags);
}

static int ll_restrict_self(int ruleset_fd, __u32 flags) {
    return (int)syscall(__NR_landlock_restrict_self, ruleset_fd, flags);
}

static void sanitize_inherited_fds(void) {
#ifdef __NR_close_range
    if (syscall(__NR_close_range, 3U, ~0U, 0U) == 0) {
        return;
    }
#endif
    long max_fd = sysconf(_SC_OPEN_MAX);
    if (max_fd < 0 || max_fd > 65536) {
        max_fd = 4096;
    }
    for (int fd = 3; fd < (int)max_fd; fd++) {
        close(fd);
    }
}

static int add_path_rule(int ruleset_fd, const char *path, __u64 allowed_access, int optional) {
    int fd = open(path, O_PATH | O_CLOEXEC);
    if (fd < 0) {
        if (optional && (errno == ENOENT || errno == ENOTDIR)) {
            return 0;
        }
        fprintf(stderr, "simple_landlock_exec: open(%s) failed: %s\n", path, strerror(errno));
        return -1;
    }
    struct stat st;
    if (fstat(fd, &st) != 0) {
        fprintf(stderr, "simple_landlock_exec: fstat(%s) failed: %s\n", path, strerror(errno));
        close(fd);
        return -1;
    }
    __u64 effective = allowed_access;
    if (!S_ISDIR(st.st_mode)) {
        /* Non-directory rules may only grant file-applicable rights. */
        __u64 file_mask = LANDLOCK_ACCESS_FS_EXECUTE |
                          LANDLOCK_ACCESS_FS_WRITE_FILE |
                          LANDLOCK_ACCESS_FS_READ_FILE |
                          LANDLOCK_ACCESS_FS_TRUNCATE;
        effective &= file_mask;
    }
    struct landlock_path_beneath_attr attr;
    memset(&attr, 0, sizeof(attr));
    attr.allowed_access = effective;
    attr.parent_fd = fd;
    int rc = ll_add_rule(ruleset_fd, LANDLOCK_RULE_PATH_BENEATH, &attr, 0);
    int saved = errno;
    close(fd);
    if (rc < 0) {
        fprintf(stderr, "simple_landlock_exec: landlock_add_rule(%s) failed: %s\n", path, strerror(saved));
        return -1;
    }
    return 0;
}

int main(int argc, char **argv) {
    int abi = ll_create_ruleset(NULL, 0, LANDLOCK_CREATE_RULESET_VERSION);

    if (argc >= 2 && strcmp(argv[1], "--probe") == 0) {
        if (abi < 0) {
            printf("landlock_abi=0\nstatus=degraded\nmetadata_immutability=false\nreason=%s\n",
                   strerror(errno));
            return 0;
        }
        printf("landlock_abi=%d\n", abi);
        if (abi >= 3) {
            printf("status=confined\n");
        } else {
            printf("status=degraded\n");
        }
        printf("supports_refer=%s\n", abi >= 2 ? "true" : "false");
        printf("supports_truncate=%s\n", abi >= 3 ? "true" : "false");
        printf("metadata_immutability=false\n");
        return 0;
    }

    if (abi < 3) {
        fprintf(stderr, "simple_landlock_exec: kernel Landlock ABI >= 3 required (got %d)\n", abi);
        return 2;
    }

    const char *ro_paths[128];
    const char *rw_paths[128];
    int ro_count = 0;
    int rw_count = 0;
    int cmd_idx = -1;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--ro") == 0 && i + 1 < argc) {
            if (ro_count >= 128) {
                fprintf(stderr, "simple_landlock_exec: too many --ro paths\n");
                return 2;
            }
            ro_paths[ro_count++] = argv[++i];
        } else if (strcmp(argv[i], "--rw") == 0 && i + 1 < argc) {
            if (rw_count >= 128) {
                fprintf(stderr, "simple_landlock_exec: too many --rw paths\n");
                return 2;
            }
            rw_paths[rw_count++] = argv[++i];
        } else if (strcmp(argv[i], "--") == 0) {
            cmd_idx = i + 1;
            break;
        } else {
            fprintf(stderr, "simple_landlock_exec: unknown argument: %s\n", argv[i]);
            return 2;
        }
    }

    if (cmd_idx < 0 || cmd_idx >= argc) {
        fprintf(stderr, "usage: simple_landlock_exec [--probe | --ro PATH... --rw PATH... -- CMD...]\n");
        return 2;
    }

    /* Close all inherited file descriptors > 2 before setting up Landlock (Section 5.4). */
    sanitize_inherited_fds();

    __u64 handled = LANDLOCK_ACCESS_FS_EXECUTE |
                    LANDLOCK_ACCESS_FS_WRITE_FILE |
                    LANDLOCK_ACCESS_FS_READ_FILE |
                    LANDLOCK_ACCESS_FS_READ_DIR |
                    LANDLOCK_ACCESS_FS_REMOVE_DIR |
                    LANDLOCK_ACCESS_FS_REMOVE_FILE |
                    LANDLOCK_ACCESS_FS_MAKE_CHAR |
                    LANDLOCK_ACCESS_FS_MAKE_DIR |
                    LANDLOCK_ACCESS_FS_MAKE_REG |
                    LANDLOCK_ACCESS_FS_MAKE_SOCK |
                    LANDLOCK_ACCESS_FS_MAKE_FIFO |
                    LANDLOCK_ACCESS_FS_MAKE_BLOCK |
                    LANDLOCK_ACCESS_FS_MAKE_SYM |
                    LANDLOCK_ACCESS_FS_REFER |
                    LANDLOCK_ACCESS_FS_TRUNCATE;

    __u64 ro_rights = LANDLOCK_ACCESS_FS_EXECUTE |
                      LANDLOCK_ACCESS_FS_READ_FILE |
                      LANDLOCK_ACCESS_FS_READ_DIR;

    __u64 rw_rights = handled;

    struct landlock_ruleset_attr ruleset_attr;
    memset(&ruleset_attr, 0, sizeof(ruleset_attr));
    ruleset_attr.handled_access_fs = handled;

    int ruleset_fd = ll_create_ruleset(&ruleset_attr, sizeof(ruleset_attr), 0);
    if (ruleset_fd < 0) {
        fprintf(stderr, "simple_landlock_exec: landlock_create_ruleset failed: %s\n", strerror(errno));
        return 2;
    }

    for (int i = 0; i < ro_count; i++) {
        if (add_path_rule(ruleset_fd, ro_paths[i], ro_rights, 0) != 0) {
            close(ruleset_fd);
            return 2;
        }
    }
    for (int i = 0; i < rw_count; i++) {
        if (add_path_rule(ruleset_fd, rw_paths[i], rw_rights, 0) != 0) {
            close(ruleset_fd);
            return 2;
        }
    }
    /* Standard sink devices needed by compilers/shells. */
    (void)add_path_rule(ruleset_fd, "/dev/null", LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_WRITE_FILE | LANDLOCK_ACCESS_FS_TRUNCATE, 1);

    if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0) {
        fprintf(stderr, "simple_landlock_exec: prctl(PR_SET_NO_NEW_PRIVS) failed: %s\n", strerror(errno));
        close(ruleset_fd);
        return 2;
    }
    if (ll_restrict_self(ruleset_fd, 0) != 0) {
        fprintf(stderr, "simple_landlock_exec: landlock_restrict_self failed: %s\n", strerror(errno));
        close(ruleset_fd);
        return 2;
    }
    close(ruleset_fd);

    execvp(argv[cmd_idx], &argv[cmd_idx]);
    fprintf(stderr, "simple_landlock_exec: execvp(%s) failed: %s\n", argv[cmd_idx], strerror(errno));
    return 127;
}
