/* Real WinHTTP callback/lifetime probe for the production private owner.
 * No custom roots, disabled certificate checks, or external network. HTTP
 * loopback isolates completion/cancellation; this is not TLS qualification.
 * Owner: scripts/check/check-runtime-link-completeness.shs --windows-http-fixture. */
#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <winsock2.h>
#include <windows.h>
#include <winhttp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <wchar.h>
#include <limits.h>

static int64_t rt_time_now_monotonic_ms(void) { return (int64_t)GetTickCount64(); }
static int rt_http_win_timeout(int64_t deadline) {
    if (!deadline) return 0;
    int64_t left = deadline - rt_time_now_monotonic_ms();
    return left <= 0 ? -1 : left > INT_MAX ? INT_MAX : (int)left;
}
static void rt_http_win_error(DWORD code, char* error, size_t capacity, const char* message) {
    snprintf(error, capacity, "%s (%lu)", message, (unsigned long)code);
}
#include "../platform/runtime_http_win_async_private.h"

typedef struct {
    SOCKET listener;
    HANDLE finish;
    HANDLE worker;
    unsigned short port;
    int stall;
} ProbeServer;

static DWORD WINAPI probe_server_thread(LPVOID data) {
    ProbeServer* server = (ProbeServer*)data;
    SOCKET client = INVALID_SOCKET;
    uint64_t until = GetTickCount64() + 3000;
    while (GetTickCount64() < until && WaitForSingleObject(server->finish, 0) == WAIT_TIMEOUT) {
        client = accept(server->listener, NULL, NULL);
        if (client != INVALID_SOCKET) break;
        Sleep(1);
    }
    if (client == INVALID_SOCKET) return 1;
    u_long blocking = 0;
    ioctlsocket(client, FIONBIO, &blocking);
    DWORD timeout = 1000;
    setsockopt(client, SOL_SOCKET, SO_RCVTIMEO, (const char*)&timeout, sizeof(timeout));
    char request[4096];
    int count = recv(client, request, sizeof(request), 0);
    if (count > 0 && server->stall) {
        const char headers[] = "HTTP/1.1 200 OK\r\nContent-Length: 5\r\nConnection: close\r\n\r\n";
        send(client, headers, sizeof(headers) - 1, 0);
        WaitForSingleObject(server->finish, 3000);
    } else if (count > 0) {
        const char response[] = "HTTP/1.1 200 OK\r\nContent-Length: 5\r\nConnection: close\r\n\r\nhello";
        size_t sent = 0;
        while (sent < sizeof(response) - 1) {
            int written = send(client, response + sent, (int)(sizeof(response) - 1 - sent), 0);
            if (written <= 0) break;
            sent += (size_t)written;
        }
    }
    closesocket(client);
    return 0;
}

static int probe_server_start(ProbeServer* server, int stall) {
    memset(server, 0, sizeof(*server));
    server->listener = socket(AF_INET, SOCK_STREAM, IPPROTO_TCP);
    if (server->listener == INVALID_SOCKET) return 0;
    struct sockaddr_in address;
    memset(&address, 0, sizeof(address));
    address.sin_family = AF_INET;
    address.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    int size = sizeof(address);
    u_long nonblocking = 1;
    if (bind(server->listener, (const struct sockaddr*)&address, size) || listen(server->listener, 1) ||
            getsockname(server->listener, (struct sockaddr*)&address, &size) ||
            ioctlsocket(server->listener, FIONBIO, &nonblocking)) {
        closesocket(server->listener); return 0;
    }
    server->port = ntohs(address.sin_port);
    server->stall = stall;
    server->finish = CreateEventW(NULL, TRUE, FALSE, NULL);
    server->worker = server->finish ? CreateThread(NULL, 0, probe_server_thread, server, 0, NULL) : NULL;
    if (!server->worker) {
        if (server->finish) CloseHandle(server->finish);
        closesocket(server->listener); return 0;
    }
    return 1;
}

static void probe_server_stop(ProbeServer* server) {
    SetEvent(server->finish);
    if (WaitForSingleObject(server->worker, 5000) != WAIT_OBJECT_0) {
        puts("FAIL test server did not stop");
        ExitProcess(3); /* never return a stack-owned server to a live thread */
    }
    CloseHandle(server->worker);
    CloseHandle(server->finish);
    closesocket(server->listener);
}

static int probe_case(int stall) {
    ProbeServer server;
    if (!probe_server_start(&server, stall)) { puts("FAIL loopback server setup"); return 0; }
    int passed = 0;
    char error[160] = {0};
    HINTERNET session = WinHttpOpen(L"simple-async-lifetime-probe", WINHTTP_ACCESS_TYPE_NO_PROXY,
        NULL, NULL, WINHTTP_FLAG_ASYNC);
    HINTERNET connection = session ? WinHttpConnect(session, L"127.0.0.1", server.port, 0) : NULL;
    HINTERNET request = connection ? WinHttpOpenRequest(connection, L"GET", L"/", NULL, NULL, NULL, 0) : NULL;
    SimpleHttpWinAsyncV1* owner = NULL;
    if (!request) { puts("FAIL real WinHTTP request setup"); goto done; }
    owner = simple_http_win_async_new_v1(NULL, 0, NULL);
    if (!owner) { puts("FAIL callback owner allocation"); goto done; }
    owner->session = session; owner->connection = connection;
    session = NULL; connection = NULL;
    if (!simple_http_win_async_bind_v1(request, owner)) { puts("FAIL callback binding"); goto done; }
    int64_t started = rt_time_now_monotonic_ms();
    int64_t deadline = started + (stall ? 1000 : 2000);
    const char* pending_phase = "send";
    simple_http_win_async_begin_v1(owner, WINHTTP_CALLBACK_STATUS_SENDREQUEST_COMPLETE, 0);
    if (!WinHttpSendRequest(request, NULL, 0, NULL, 0, 0, (DWORD_PTR)owner)) {
        puts("FAIL send initiation"); goto done;
    }
    if (!simple_http_win_async_wait_v1(owner, deadline, error, sizeof(error))) {
        if (stall && !strcmp(error, "HTTP request timed out")) goto deadline_reached;
        printf("FAIL send completion: %s\n", error); goto done;
    }
    pending_phase = "headers";
    simple_http_win_async_begin_v1(owner, WINHTTP_CALLBACK_STATUS_HEADERS_AVAILABLE, 0);
    if (!WinHttpReceiveResponse(request, NULL)) { puts("FAIL receive initiation"); goto done; }
    int received = simple_http_win_async_wait_v1(owner, deadline, error, sizeof(error));
    if (stall) {
        if (!received) goto deadline_reached;
        pending_phase = "read";
        DWORD bytes = 0;
        if (simple_http_win_async_read_v1(owner, request, 8192, deadline, &bytes, error, sizeof(error))) {
            puts("FAIL silent response body completed before cancellation"); goto done;
        }
        goto deadline_reached;
    } else {
        DWORD bytes = 0;
        if (!received || !simple_http_win_async_read_v1(owner, request, 8192, deadline, &bytes, error, sizeof(error)) ||
                bytes != 5 || memcmp(owner->read_buffer, "hello", 5)) {
            printf("FAIL real response/read completion: %s\n", error); goto done;
        }
        puts("PASS asynchronous send/receive/read returned actual loopback bytes");
    }
    passed = 1;
    goto done;
deadline_reached:
    {
        int64_t elapsed = rt_time_now_monotonic_ms() - started;
        if (!stall || strcmp(error, "HTTP request timed out") || elapsed > 3000) {
            printf("FAIL pending timeout: phase=%s elapsed=%lld error=%s\n", pending_phase, (long long)elapsed, error);
            goto done;
        }
        printf("PASS asynchronous pending %s deadline: %lld ms\n", pending_phase, (long long)elapsed);
        passed = 1;
    }
done:
    if (request) {
        /* Every initiating API has returned; only this thread closes. */
        if (!WinHttpCloseHandle(request)) { puts("FAIL request close"); passed = 0; }
        if (owner) {
            uint64_t until = GetTickCount64() + 2000;
            int closed = 0;
            while (GetTickCount64() < until) {
                EnterCriticalSection(&owner->lock);
                closed = owner->handle_closing;
                LeaveCriticalSection(&owner->lock);
                if (closed && InterlockedCompareExchange(&owner->references, 1, 1) == 1) break;
                Sleep(1);
            }
            if (!closed || InterlockedCompareExchange(&owner->references, 1, 1) != 1) {
                puts("FAIL final HANDLE_CLOSING callback/reference retirement"); passed = 0;
            } else {
                puts("PASS context and parent handles retained until final HANDLE_CLOSING");
            }
        }
    }
    simple_http_win_async_release_v1(owner);
    if (connection) WinHttpCloseHandle(connection);
    if (session) WinHttpCloseHandle(session);
    probe_server_stop(&server);
    return passed;
}

int main(void) {
    WSADATA sockets;
    if (WSAStartup(MAKEWORD(2, 2), &sockets)) { puts("ERROR Winsock startup"); return 2; }
    int success = probe_case(0);
    int cancellation = probe_case(1);
    WSACleanup();
    printf("%s actual WinHTTP async lifetime: 2 cases\n", success && cancellation ? "PASS" : "FAIL");
    return success && cancellation ? 0 : 1;
}
#else
#include <stdio.h>
int main(void) {
    puts("SKIP: rt_win_http_async_lifetime_selfcheck requires actual Windows WinHTTP handles");
    return 77;
}
#endif
