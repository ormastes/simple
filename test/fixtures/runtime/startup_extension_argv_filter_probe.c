#include <stdlib.h>
#include <string.h>
#include <stdio.h>

static unsigned allocations, comparisons;

static void *count_malloc(size_t bytes) {
    ++allocations;
    return malloc(bytes);
}

static int count_strncmp(const char *a, const char *b, size_t length) {
    ++comparisons;
    return strncmp(a, b, length);
}

#define malloc count_malloc
#define strncmp count_strncmp
#include "runtime_startup_args.h"
#undef strncmp
#undef malloc

static int check(int argc, char **argv, int expected_argc, char **expected) {
    char **owned = NULL;
    char **visible = NULL;
    int count = simple_runtime_filter_startup_args(argc, argv, &owned, &visible);
    int ok = count == expected_argc && visible[count] == NULL;
    for (int i = 0; ok && i < expected_argc; ++i)
        ok = strcmp(visible[i], expected[i]) == 0;
    /* A previously published view can itself become the next input. This
     * covers both inline aliasing and owned heap replacement. */
    count = simple_runtime_filter_startup_args(count, visible, &owned, &visible);
    ok = ok && count == expected_argc && visible[count] == NULL;
    for (int i = 0; ok && i < expected_argc; ++i)
        ok = strcmp(visible[i], expected[i]) == 0;
    free(owned);
    return ok;
}

int main(void) {
    char *equals[] = {"app", "--startup-extension=a.so", "user", NULL};
    char *split[] = {"app", "--startup-extension", "a.so", "user", NULL};
    char *repeated[] = {"app", "--startup-extension=a.so",
        "--startup-extension", "b.so", "user", NULL};
    char *terminated[] = {"app", "--", "--startup-extension=a.so", NULL};
    char *user[] = {"app", "user", NULL};
    char *one[] = {"--startup-extension", NULL};
    char *none[] = {NULL};
    char *near_matches[] = {"app", "", "-", "--startup-extensio",
        "--startup-extension-extra", "--startup-extensionx=value", "--=", NULL};
    char *empty_joined[] = {"app", "--startup-extension=", "user", NULL};
    char *missing_split[] = {"app", "--startup-extension", NULL};
    char *app_only[] = {"app", NULL};
    char *tail[] = {"app", "--startup-extension=a.so", "--", "--startup-extension",
        "a", "b", "c", "d", "e", "f", "g", NULL};
    char *tail_expected[] = {"app", "--", "--startup-extension",
        "a", "b", "c", "d", "e", "f", "g", NULL};
    if (!check(1, app_only, 1, app_only) || allocations || comparisons) return 12;
    /* A wide-argv adapter can supply a count without a vector. An empty
     * published view still has its own accessible NULL terminator. */
    if (!check(3, NULL, 0, none) || !check(-1, none, 0, none) ||
        allocations || comparisons) return 13;
    char *partial[] = {"app", NULL, "last", NULL};
    char **owned = NULL;
    char **visible = NULL;
    if (simple_runtime_filter_startup_args(3, partial, &owned, &visible) != 3 ||
        visible[1] != NULL || visible[2] != partial[2] || visible[3] != NULL)
        return 14;
    unsigned before_equals = comparisons;
    if (!check(3, equals, 2, user) || comparisons == before_equals) return 1;
    if (!check(4, split, 2, user)) return 2;
    if (!check(5, repeated, 2, user)) return 3;
    if (!check(3, terminated, 3, terminated)) return 4;
    if (!check(1, one, 1, one)) return 5;
    if (!check(0, none, 0, none)) return 6;
    if (!check(7, near_matches, 7, near_matches)) return 7;
    if (!check(3, empty_joined, 2, user)) return 8;
    if (!check(2, missing_split, 1, app_only)) return 9;
    unsigned before_large = allocations;
    if (!check(11, tail, 10, tail_expected) || allocations == before_large) return 10;
    if (simple_runtime_filter_startup_args(11, tail, &owned, &visible) != 10 ||
        !owned || simple_runtime_filter_startup_args(1, visible, &owned, &visible) != 1 ||
        owned || visible[0] != tail[0] || visible[1] != NULL)
        return 15;
    /* Filtered views leave the original vector for pre-main loading. */
    if (strcmp(tail[1], "--startup-extension=a.so") != 0 ||
        strcmp(tail[2], "--") != 0 || strcmp(tail[3], "--startup-extension") != 0)
        return 11;
    puts("PASS startup extension argv filtering: empty and app-only views bypass options; token and ownership controls passed");
    return 0;
}
