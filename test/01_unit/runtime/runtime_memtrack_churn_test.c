/* Manual tracker churn (runtime_memtrack.c): record/unrecord of many distinct
 * addresses with a tiny live set must not grow the table; tombstones are purged
 * at the current capacity. A genuinely live set still grows it.
 *
 * Build: clang -fsanitize=address,undefined -g -I src/runtime \
 *   test/01_unit/runtime/runtime_memtrack_churn_test.c -o memtrack_churn
 */
#include "../../../src/runtime/runtime_memtrack.c"
#include <assert.h>

int main(void) {
    static char pool[1000000];
    spl_memtrack_enable();
    for (int i = 0; i < 1000000; i++) {
        spl_memtrack_record(&pool[i], 1, "churn");
        spl_memtrack_unrecord(&pool[i]);
    }
    assert(spl_memtrack_live_bytes() == 0);
    assert(g_cap <= MEMTRACK_INIT_CAP * 2);
    for (int i = 0; i < 100000; i++) spl_memtrack_record(&pool[i], 1, "live");
    assert(spl_memtrack_live_count() == 100000);
    assert(g_cap * MEMTRACK_LOAD_PCT >= 100000 * 100);
    for (int i = 0; i < 100000; i++) spl_memtrack_unrecord(&pool[i]);
    assert(spl_memtrack_live_bytes() == 0);
    printf("PASS runtime_memtrack_churn_test cap=%lld\n", (long long)g_cap);
    return 0;
}
