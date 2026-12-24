/* A C runtime owns the arrays, the Rust runtime reads them (a hosted mixed
 * link). The C owner's rt_array_get returns a packed byte raw, not as a tagged
 * int, so a Rust reader that decodes rt_array_get rejects every [u8]: HTTP,
 * TCP and TLS writes were refused. Run by
 * test/01_unit/runtime/mixed_link_packed_bytes_test.shs. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef struct { int64_t len; uint8_t* data; } COwnedBytes;

int64_t rt_array_len(int64_t a) { return ((COwnedBytes*)(uintptr_t)a)->len; }
int64_t rt_array_get(int64_t a, int64_t i) { return ((COwnedBytes*)(uintptr_t)a)->data[i]; }
int rt_array_is_byte_packed(int64_t a) { (void)a; return 1; }
int64_t rt_array_data_ptr(int64_t a) { return (int64_t)(uintptr_t)((COwnedBytes*)(uintptr_t)a)->data; }

extern int64_t rt_string_new(const uint8_t* bytes, uint64_t len);
extern int64_t rt_browser_http_job_start(int64_t scheme, int64_t host, int64_t port, int64_t request, int64_t timeout_ms);

static int64_t text(const char* s) { return rt_string_new((const uint8_t*)s, strlen(s)); }

int main(void) {
    static uint8_t bytes[] = "GET / HTTP/1.0\r\n\r\n";
    COwnedBytes request = { (int64_t)sizeof(bytes) - 1, bytes };
    /* Port 9 need not answer: the request bytes are read before connecting. */
    int64_t job = rt_browser_http_job_start(text("http"), text("127.0.0.1"), 9, (int64_t)(uintptr_t)&request, 200);
    printf("job=%lld\n", (long long)job);
    return job > 0 ? 0 : 1;
}
