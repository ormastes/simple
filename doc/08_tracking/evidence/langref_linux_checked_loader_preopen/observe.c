/* A native C caller. The unmodified stock selfcheck supplies rt_interp_cstr. */
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include "runtime.h"

static void require(int ok, const char *what) {
    if (!ok) {
        fprintf(stderr, "FAIL %s\n", what);
        exit(1);
    }
}

static int marker_absent(void) {
    struct stat st;
    return lstat("provider.marker", &st) == -1 && errno == ENOENT;
}

static void require_marker(void) {
    static const char expected[] = "constructor-ran\n";
    struct stat st;
    require(lstat("provider.marker", &st) == 0 && S_ISREG(st.st_mode), "regular marker");
    unsigned char bytes[sizeof expected];
    FILE *f = fopen("provider.marker", "rb");
    require(f != NULL, "read marker");
    size_t n = fread(bytes, 1, sizeof bytes, f);
    require(n == sizeof expected - 1 && feof(f) && !ferror(f) &&
            memcmp(bytes, expected, n) == 0 && fclose(f) == 0, "exact marker bytes");
}

static int64_t admit(const char *pin, int64_t *out) {
    return spl_dynlib_admit_exact_checked_v1((int64_t)(intptr_t)"active.so",
                                            (int64_t)(intptr_t)pin, out);
}

static int64_t lookup(int64_t handle, const char *name) {
    int64_t result = 0;
    require(spl_dlsym_checked(handle, (int64_t)(intptr_t)name, &result) == 0 && result != 0,
            "resolve expected provider symbol");
    return result;
}

static int call_a(int64_t handle) {
    typedef int (*provider_fn)(int (*)(void *), void *);
    provider_fn f = (provider_fn)(intptr_t)lookup(handle, "lifecycle_value");
    int result = f(NULL, NULL);
    require(result == 42, "original provider must still return 42");
    return result;
}

int main(int argc, char **argv) {
    require(argc == 3 && strcmp(argv[1], argv[2]) != 0, "two distinct pins");
    int64_t a = 0, b = 0, rejected = -1;
    require(marker_absent(), "fresh marker path");
    require(admit(argv[1], &a) == 0 && a, "admit A with its own digest");
    int before = call_a(a);
    require(rename("replacement.so", "active.so") == 0, "replace active path with B");
    require(marker_absent(), "marker absent before stale admission");
    int64_t status = admit(argv[1], &rejected);
    require(marker_absent(), "marker absent immediately after stale admission");
    require(status == 4 && rejected == 0, "stale A digest rejects B and clears handle");
    int after_refusal = call_a(a);
    require(marker_absent(), "marker absent before correct B admission");
    printf("stale_digest_status=%lld stale_handle=%lld marker=absent a_before=%d a_after_refusal=%d\n",
           (long long)status, (long long)rejected, before, after_refusal);
    require(admit(argv[2], &b) == 0 && b && a != b, "admit B with its own digest");
    require_marker();
    (void)lookup(b, "simple_provider_query_v1");
    int after_admission = call_a(a);
    require(spl_dlclose(b) == 0 && spl_dlclose(a) == 0, "close B and A");
    printf("correct_digest_status=0 marker=exact_before_lookup a_after_admission=%d closes=ok\n",
           after_admission);
    return 0;
}
