/* Windows x64 PE loader control. Compile with clang-cl /O2 /MD /c and link
 * as a console executable with the CRT, kernel32 and the pure COFF writer. */
#include <stdint.h>
#include <windows.h>

__declspec(thread) static volatile unsigned cookie = 0x1946a33b;
__declspec(thread) static volatile unsigned attach_reason;
__declspec(thread) __declspec(align(16)) static volatile unsigned char tls_tail[65536];

static void NTAPI record_attach(PVOID module, DWORD reason, PVOID reserved) {
    (void)module;
    (void)reserved;
    if (reason == DLL_PROCESS_ATTACH || reason == DLL_THREAD_ATTACH) {
        attach_reason = reason;
    }
}

#pragma section(".CRT$XLB", long, read)
__declspec(allocate(".CRT$XLB")) PIMAGE_TLS_CALLBACK const callback_anchor = record_attach;
#pragma comment(linker, "/include:callback_anchor")
#pragma comment(linker, "/include:_tls_used")

static DWORD check_tls(unsigned reason, unsigned mark) {
    if (cookie != 0x1946a33b) return 11;
    if (attach_reason != reason) return 12;
    if ((uintptr_t)tls_tail % 16 != 0) return 13;
    for (size_t i = 0; i < sizeof(tls_tail); ++i) {
        if (tls_tail[i] != 0) return 14;
    }
    cookie = mark;
    tls_tail[sizeof(tls_tail) - 1] = (unsigned char)mark;
    return 0;
}

static DWORD WINAPI worker(LPVOID argument) {
    (void)argument;
    return check_tls(DLL_THREAD_ATTACH, 7);
}

int main(void) {
    DWORD result = check_tls(DLL_PROCESS_ATTACH, 9);
    if (result != 0) return (int)result;

    for (unsigned i = 0; i < 3; ++i) {
        HANDLE thread = CreateThread(NULL, 0, worker, NULL, 0, NULL);
        if (!thread) return 15;
        DWORD wait = WaitForSingleObject(thread, 5000);
        BOOL completed = wait == WAIT_OBJECT_0 && GetExitCodeThread(thread, &result);
        CloseHandle(thread);
        if (!completed) return 16;
        if (result != 0) return (int)result;
        if (cookie != 9 || tls_tail[sizeof(tls_tail) - 1] != 9 ||
            attach_reason != DLL_PROCESS_ATTACH) return 17;
    }
    return 0;
}
