#ifndef SIMPLE_HTTP_WIN_STREAM_PRIVATE_V1_H
#define SIMPLE_HTTP_WIN_STREAM_PRIVATE_V1_H
#if defined(_WIN32)
/* Slots retain caller ownership through final HANDLE_CLOSING, including failed
 * opens. Generation tokens never wrap. Busy operations refuse instead of racing
 * WinHTTP initiation or close; no global lock spans network I/O. */
typedef struct {
    SRWLOCK operation;
    uint32_t generation;
    int state; /* 0 free, 1 active, 2 retiring, 3 exhausted */
    int failed;
    SimpleHttpWinRetainedStreamV1 stream;
} SimpleHttpWinStreamSlotV1;
static SimpleHttpWinStreamSlotV1 simple_http_win_stream_slots_v1[32];

static void simple_http_win_stream_reap_v1(SimpleHttpWinStreamSlotV1* slot) {
    if (slot->state == 2 && (!slot->stream.owner ||
            InterlockedCompareExchange(&slot->stream.owner->references, 0, 0) == 1)) {
        simple_http_win_async_release_v1(slot->stream.owner);
        memset(&slot->stream, 0, sizeof(slot->stream));
        slot->state = slot->generation == UINT32_MAX ? 3 : 0;
    }
}
static int simple_http_win_stream_retire_v1(SimpleHttpWinStreamSlotV1* slot) {
    int ok = !slot->stream.request || WinHttpCloseHandle(slot->stream.request);
    slot->stream.request = NULL;
    slot->state = 2;
    simple_http_win_stream_reap_v1(slot);
    return ok;
}
static SimpleHttpWinStreamSlotV1* simple_http_win_stream_acquire_v1(int64_t token) {
    uint64_t value = (uint64_t)token;
    unsigned index = (unsigned)(value & 63u);
    if (token <= 0 || index < 1 || index > 32 || (value >> 6) > UINT32_MAX) return NULL;
    SimpleHttpWinStreamSlotV1* slot = &simple_http_win_stream_slots_v1[index - 1];
    if (!TryAcquireSRWLockExclusive(&slot->operation)) return NULL;
    if (slot->state != 1 || slot->generation != (uint32_t)(value >> 6)) {
        ReleaseSRWLockExclusive(&slot->operation); return NULL;
    }
    return slot;
}

int64_t rt_win_https_stream_open_v1(int64_t url_value, int64_t address_value,
        int64_t headers_value, int64_t timeout_ms) {
    RtCoreString* url = rt_core_as_string_or_data(url_value);
    RtCoreString* address = rt_core_as_string_or_data(address_value);
    RtCoreArray* headers = rt_core_as_array(headers_value);
    struct in_addr ipv4;
    if (!url || url->len < 9 || memchr(url->data, 0, url->len) || strncmp(url->data, "https://", 8) ||
            !address || address->len < 7 || address->len > 15 || memchr(address->data, 0, address->len) ||
            InetPtonA(AF_INET, address->data, &ipv4) != 1 || !rt_http_headers_valid(headers) ||
            timeout_ms < 1 || timeout_ms > INT_MAX) {
        return rt_win_stream_result_v1(1, -1, NULL, 0, "invalid Windows HTTPS stream request");
    }
    for (unsigned index = 0; index < 32; index++) {
        SimpleHttpWinStreamSlotV1* slot = &simple_http_win_stream_slots_v1[index];
        if (!TryAcquireSRWLockExclusive(&slot->operation)) continue;
        simple_http_win_stream_reap_v1(slot);
        if (slot->state != 0) { ReleaseSRWLockExclusive(&slot->operation); continue; }
        slot->generation++;
        slot->state = 1; slot->failed = 0;
        int64_t status = -1;
        uint8_t *body = NULL, *response_headers = NULL;
        size_t body_length = 0, header_length = 0;
        char error[192] = {0};
        int ok = rt_http_win_perform_internal_v1("GET", url->data, headers, NULL, 0, timeout_ms,
            0, 32770, address->data, &status, &body, &body_length, NULL, NULL,
            &response_headers, &header_length, error, sizeof(error), &slot->stream);
        free(body);
        if (!ok) {
            slot->state = 2; simple_http_win_stream_reap_v1(slot);
            ReleaseSRWLockExclusive(&slot->operation);
            free(response_headers);
            return rt_win_stream_result_v1(1, -1, NULL, 0, error[0] ? error : "Windows HTTPS stream open failed");
        }
        int64_t token = ((int64_t)slot->generation << 6) | (index + 1);
        int64_t result = rt_win_stream_result_v1(1, token, response_headers, header_length, "");
        free(response_headers);
        if (result == rt_core_nil()) simple_http_win_stream_retire_v1(slot);
        ReleaseSRWLockExclusive(&slot->operation);
        return result;
    }
    return rt_win_stream_result_v1(1, -1, NULL, 0, "Windows HTTPS stream lease capacity");
}
int64_t rt_win_https_stream_read_v1(int64_t token, int64_t maximum, int64_t remaining_ms) {
    if (maximum < 1 || maximum > 8192 || remaining_ms < 1 || remaining_ms > INT_MAX)
        return rt_win_stream_result_v1(0, -1, NULL, 0, "invalid Windows HTTPS stream read bounds");
    SimpleHttpWinStreamSlotV1* slot = simple_http_win_stream_acquire_v1(token);
    if (!slot) return rt_win_stream_result_v1(0, -1, NULL, 0, "Windows HTTPS stream stale or busy handle");
    char error[192] = {0};
    DWORD count = 0;
    int64_t now = rt_time_now_monotonic_ms();
    int64_t deadline = now < 0 || remaining_ms > INT64_MAX - now ? INT64_MAX : now + remaining_ms;
    if (deadline > slot->stream.deadline_ms) deadline = slot->stream.deadline_ms;
    int ok = !slot->failed && now >= 0 && now < deadline &&
        simple_http_win_async_read_v1(slot->stream.owner, slot->stream.request,
            (DWORD)maximum, deadline, &count, error, sizeof(error));
    if (ok && rt_time_now_monotonic_ms() >= deadline) ok = 0;
    if (!ok) slot->failed = 1;
    int64_t result = rt_win_stream_result_v1(0, -1,
        ok ? slot->stream.owner->read_buffer : NULL, ok ? count : 0,
        ok ? "" : (error[0] ? error : "Windows HTTPS stream deadline or prior failure"));
    ReleaseSRWLockExclusive(&slot->operation);
    return result;
}
bool rt_win_https_stream_close_v1(int64_t token) {
    SimpleHttpWinStreamSlotV1* slot = simple_http_win_stream_acquire_v1(token);
    if (!slot) return false;
    int ok = simple_http_win_stream_retire_v1(slot);
    ReleaseSRWLockExclusive(&slot->operation);
    return ok != 0;
}
#else
int64_t rt_win_https_stream_open_v1(int64_t url, int64_t address, int64_t headers, int64_t timeout) {
    (void)url; (void)address; (void)headers; (void)timeout;
    return rt_win_stream_result_v1(1, -1, NULL, 0, "Windows HTTPS streams unavailable");
}
int64_t rt_win_https_stream_read_v1(int64_t token, int64_t maximum, int64_t timeout) {
    (void)token; (void)maximum; (void)timeout;
    return rt_win_stream_result_v1(0, -1, NULL, 0, "Windows HTTPS streams unavailable");
}
bool rt_win_https_stream_close_v1(int64_t token) { (void)token; return false; }
#endif
#endif
