#ifndef SIMPLE_RUNTIME_STARTUP_ARGS_H
#define SIMPLE_RUNTIME_STARTUP_ARGS_H

#include <stdlib.h>
#include <string.h>

#define SIMPLE_STARTUP_EXTENSION_OPTION "--startup-extension"

enum simple_startup_arg_kind {
    SIMPLE_STARTUP_ARG_OTHER,
    SIMPLE_STARTUP_ARG_DELIMITER,
    SIMPLE_STARTUP_ARG_SPLIT,
    SIMPLE_STARTUP_ARG_JOINED
};

/* Both startup views recognize the same exact token grammar. Ordinary
 * arguments do not need to enter the runtime-extension comparison at all. */
static inline enum simple_startup_arg_kind simple_startup_arg_kind(const char *arg) {
    if (arg[0] != '-' || arg[1] != '-') return SIMPLE_STARTUP_ARG_OTHER;
    if (arg[2] == '\0') return SIMPLE_STARTUP_ARG_DELIMITER;
    const size_t option_len = sizeof(SIMPLE_STARTUP_EXTENSION_OPTION) - 1;
    if (strncmp(arg, SIMPLE_STARTUP_EXTENSION_OPTION, option_len) != 0)
        return SIMPLE_STARTUP_ARG_OTHER;
    if (arg[option_len] == '\0') return SIMPLE_STARTUP_ARG_SPLIT;
    if (arg[option_len] == '=') return SIMPLE_STARTUP_ARG_JOINED;
    return SIMPLE_STARTUP_ARG_OTHER;
}

/* Remove runtime-owned extension options from the argv view published to
 * Simple code. The original argv remains untouched for the pre-main loader. */
static int simple_runtime_filter_startup_args(int argc, char **argv,
        char ***owned_argv, char ***visible_argv) {
    int source;
    int target = 0;
    enum { inline_capacity = 8 };
    static char *inline_argv[inline_capacity + 1];
    if (argc <= 1 || argv == NULL) {
        /* No option tokens exist. Snapshot argv[0] before releasing a
         * previously published heap view, which may also be the input. */
        int count = argc == 1 && argv != NULL;
        if (count) inline_argv[0] = argv[0];
        inline_argv[count] = NULL;
        if (*owned_argv) {
            free(*owned_argv);
            *owned_argv = NULL;
        }
        *visible_argv = inline_argv;
        return count;
    }
    int use_inline = argc <= inline_capacity;
    char **filtered = use_inline ? inline_argv :
        (char**)malloc(((size_t)argc + 1) * sizeof(char*));
    if (!filtered) {
        *visible_argv = argv;
        return argc;
    }
    if (argc > 0) filtered[target++] = argv[0];
    for (source = 1; source < argc; source++) {
        char *arg = argv[source];
        enum simple_startup_arg_kind kind = arg ? simple_startup_arg_kind(arg) : SIMPLE_STARTUP_ARG_OTHER;
        if (kind == SIMPLE_STARTUP_ARG_DELIMITER) {
            /* The delimiter and every following token are application-owned.
             * memmove also permits reinitializing from the previous inline
             * argv view, where the input and output arrays can overlap. */
            int remaining = argc - source;
            memmove(filtered + target, argv + source,
                (size_t)remaining * sizeof(char*));
            target += remaining;
            break;
        } else if (kind == SIMPLE_STARTUP_ARG_SPLIT) {
            if (source + 1 < argc) source++;
            continue;
        } else if (kind == SIMPLE_STARTUP_ARG_JOINED) {
            continue;
        }
        filtered[target++] = arg;
    }
    filtered[target] = NULL;
    free(*owned_argv);
    *owned_argv = use_inline ? NULL : filtered;
    *visible_argv = filtered;
    return target;
}

#endif
