#ifndef SIMPLE_HTTP_WIN_ASYNC_PRIVATE_V1_H
#define SIMPLE_HTTP_WIN_ASYNC_PRIVATE_V1_H

/* WinHTTP lifetime owner, Windows only. Network operations are asynchronous;
 * the initiating thread waits only after the initiating API has returned.
 * It is also the only thread that closes the request. The OS reference keeps
 * all buffers and parent handles alive through HANDLE_CLOSING, including
 * callbacks delivered after WinHttpCloseHandle returns.
 * Normative: learn.microsoft.com/windows/win32/winhttp/concurrency-in-winhttp
 * and /windows/win32/api/winhttp/nf-winhttp-winhttpclosehandle. */
typedef struct {
    volatile LONG references;
    CRITICAL_SECTION lock;
    HANDLE changed;
    HINTERNET session;
    HINTERNET connection;
    DWORD expected;
    DWORD completion;
    DWORD operation_error;
    DWORD read_length;
    DWORD read_requested;
    int handle_closing;
    wchar_t* send_headers;
    uint8_t* send_body;
    uint8_t read_buffer[8192];
} SimpleHttpWinAsyncV1;

static void simple_http_win_async_release_v1(SimpleHttpWinAsyncV1* owner) {
    if (!owner || InterlockedDecrement(&owner->references) != 0) return;
    /* No request API can remain active: the OS drops its reference only in
     * its final callback and the caller retains one until its API returns. */
    if (owner->connection) WinHttpCloseHandle(owner->connection);
    if (owner->session) WinHttpCloseHandle(owner->session);
    CloseHandle(owner->changed);
    DeleteCriticalSection(&owner->lock);
    free(owner->send_headers);
    free(owner->send_body);
    free(owner);
}

static void CALLBACK simple_http_win_async_callback_v1(HINTERNET handle,
        DWORD_PTR context, DWORD status, LPVOID information, DWORD length) {
    (void)handle;
    SimpleHttpWinAsyncV1* owner = (SimpleHttpWinAsyncV1*)context;
    if (!owner) return;
    EnterCriticalSection(&owner->lock);
    if (status == WINHTTP_CALLBACK_STATUS_HANDLE_CLOSING) {
        owner->handle_closing = 1;
    } else if (status == WINHTTP_CALLBACK_STATUS_REQUEST_ERROR) {
        owner->operation_error = information && length >= sizeof(WINHTTP_ASYNC_RESULT)
            ? ((WINHTTP_ASYNC_RESULT*)information)->dwError : ERROR_INVALID_DATA;
        if (!owner->operation_error) owner->operation_error = ERROR_INVALID_DATA;
    } else if (status == owner->expected) {
        if (status == WINHTTP_CALLBACK_STATUS_READ_COMPLETE) {
            if (length > owner->read_requested || length > sizeof(owner->read_buffer))
                owner->operation_error = ERROR_INVALID_DATA;
            else owner->read_length = length;
        }
        owner->completion = status;
    }
    SetEvent(owner->changed);
    LeaveCriticalSection(&owner->lock);
    if (status == WINHTTP_CALLBACK_STATUS_HANDLE_CLOSING)
        simple_http_win_async_release_v1(owner); /* last OS callback/reference */
}

static SimpleHttpWinAsyncV1* simple_http_win_async_new_v1(const uint8_t* body, size_t length,
        const wchar_t* headers) {
    if (length && !body) return NULL;
    SimpleHttpWinAsyncV1* owner = (SimpleHttpWinAsyncV1*)calloc(1, sizeof(*owner));
    if (!owner) return NULL;
    owner->references = 1;
    InitializeCriticalSection(&owner->lock);
    owner->changed = CreateEventW(NULL, TRUE, FALSE, NULL);
    if (!owner->changed) {
        DeleteCriticalSection(&owner->lock);
        free(owner);
        return NULL;
    }
    if (length) {
        /* This storage can outlive the caller's compiler/transient scope. */
        owner->send_body = (uint8_t*)malloc(length);
        if (!owner->send_body) {
            simple_http_win_async_release_v1(owner);
            return NULL;
        }
        memcpy(owner->send_body, body, length);
    }
    if (headers) {
        size_t units = wcslen(headers) + 1;
        if (units > SIZE_MAX / sizeof(wchar_t)) {
            simple_http_win_async_release_v1(owner); return NULL;
        }
        owner->send_headers = (wchar_t*)malloc(units * sizeof(wchar_t));
        if (!owner->send_headers) {
            simple_http_win_async_release_v1(owner); return NULL;
        }
        memcpy(owner->send_headers, headers, units * sizeof(wchar_t));
    }
    return owner;
}

static int simple_http_win_async_bind_v1(HINTERNET request, SimpleHttpWinAsyncV1* owner) {
    DWORD_PTR context = (DWORD_PTR)owner;
    /* No asynchronous operation has started and no callback is installed.
     * Context installation failure therefore cannot leave a callback owner. */
    if (!WinHttpSetOption(request, WINHTTP_OPTION_CONTEXT_VALUE, &context, sizeof(context))) return 0;
    InterlockedIncrement(&owner->references);
    DWORD flags = WINHTTP_CALLBACK_FLAG_HANDLES | WINHTTP_CALLBACK_FLAG_SENDREQUEST_COMPLETE |
        WINHTTP_CALLBACK_FLAG_HEADERS_AVAILABLE | WINHTTP_CALLBACK_FLAG_READ_COMPLETE |
        WINHTTP_CALLBACK_FLAG_REQUEST_ERROR;
    if (WinHttpSetStatusCallback(request, simple_http_win_async_callback_v1, flags, 0)
            == WINHTTP_INVALID_STATUS_CALLBACK) {
        simple_http_win_async_release_v1(owner); /* callback was not installed */
        return 0;
    }
    return 1;
}

static void simple_http_win_async_begin_v1(SimpleHttpWinAsyncV1* owner, DWORD expected, DWORD requested) {
    EnterCriticalSection(&owner->lock);
    owner->expected = expected;
    owner->completion = 0;
    owner->operation_error = 0;
    owner->read_length = 0;
    owner->read_requested = requested;
    ResetEvent(owner->changed);
    LeaveCriticalSection(&owner->lock);
}

/* A TRUE initiation return still requires its completion callback. That
 * callback can have run reentrantly before the initiating API returned. */
static int simple_http_win_async_wait_v1(SimpleHttpWinAsyncV1* owner, int64_t deadline_ms,
        char* error, size_t error_cap) {
    for (;;) {
        EnterCriticalSection(&owner->lock);
        DWORD failed = owner->operation_error;
        int completed = owner->completion == owner->expected;
        int closed = owner->handle_closing;
        ResetEvent(owner->changed);
        LeaveCriticalSection(&owner->lock);
        if (deadline_ms && rt_http_win_timeout(deadline_ms) < 0) {
            snprintf(error, error_cap, "HTTP request timed out"); return 0;
        }
        if (failed) {
            rt_http_win_error(failed, error, error_cap, "HTTP asynchronous request failed"); return 0;
        }
        if (closed) { snprintf(error, error_cap, "HTTP request closed before completion"); return 0; }
        if (completed) return 1;
        int timeout = rt_http_win_timeout(deadline_ms);
        if (timeout < 0) { snprintf(error, error_cap, "HTTP request timed out"); return 0; }
        DWORD wait = WaitForSingleObject(owner->changed, timeout == 0 ? INFINITE : (DWORD)timeout);
        if (wait != WAIT_OBJECT_0) {
            snprintf(error, error_cap, wait == WAIT_TIMEOUT ? "HTTP request timed out" : "HTTP completion wait failed");
            return 0;
        }
    }
}

static int simple_http_win_async_read_v1(SimpleHttpWinAsyncV1* owner, HINTERNET request,
        DWORD count, int64_t deadline_ms, DWORD* received, char* error, size_t error_cap) {
    if (count == 0 || count > sizeof(owner->read_buffer)) {
        snprintf(error, error_cap, "invalid bounded HTTP read"); return 0;
    }
    if (deadline_ms && rt_http_win_timeout(deadline_ms) < 0) {
        snprintf(error, error_cap, "HTTP request timed out"); return 0;
    }
    simple_http_win_async_begin_v1(owner, WINHTTP_CALLBACK_STATUS_READ_COMPLETE, count);
    if (!WinHttpReadData(request, owner->read_buffer, count, NULL)) {
        rt_http_win_error(GetLastError(), error, error_cap, "HTTP response read failed"); return 0;
    }
    if (!simple_http_win_async_wait_v1(owner, deadline_ms, error, error_cap)) return 0;
    EnterCriticalSection(&owner->lock);
    *received = owner->read_length;
    LeaveCriticalSection(&owner->lock);
    return 1;
}

#endif
