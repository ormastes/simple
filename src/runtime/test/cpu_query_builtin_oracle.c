/* Separate executable: its constructor must never enter the no-demand ELF. */
#include <stdio.h>
#if defined(__x86_64__) || defined(__i386__)
int main(void) {
    __builtin_cpu_init();
    unsigned features = !!__builtin_cpu_supports("sse") |
        (!!__builtin_cpu_supports("avx") << 1) |
        (!!__builtin_cpu_supports("avx2") << 2);
    printf("features=%u\n", features);
    return 0;
}
#else
int main(void) {
    puts("SKIP: cpu_query_builtin_oracle queries x86 sse/avx/avx2 features");
    return 77;
}
#endif
