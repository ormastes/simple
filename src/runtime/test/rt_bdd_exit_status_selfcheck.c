/* Exit status of a program whose examples failed; one mode per process.
 * Run by test/01_unit/runtime/runtime_bdd_exit_status_spec.spl. */
#include <stdint.h>
#include <string.h>

void rt_bdd_record_result(int64_t passed);
void rt_bdd_clear_state(void);
int64_t rt_bdd_format_results(void);
void __simple_runtime_shutdown(void);

int main(int argc, char** argv) {
    const char* mode = argc > 1 ? argv[1] : "";
    if (strcmp(mode, "pass") == 0) rt_bdd_record_result(1);
    if (strcmp(mode, "clear") == 0) rt_bdd_clear_state();
    if (strcmp(mode, "pass") != 0) rt_bdd_record_result(0);
    if (strcmp(mode, "format") == 0) rt_bdd_format_results();
    __simple_runtime_shutdown();
    return 0;
}
