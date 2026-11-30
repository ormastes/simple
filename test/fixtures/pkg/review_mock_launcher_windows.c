/* Test-only no-shell bridge: native GH-shaped argv -> fixed Python truth script.
 * Driver supplies absolute interpreter/script paths. No network or command shell.
 */
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <wchar.h>

static wchar_t command_line[32768];
static size_t used;

static int append(wchar_t value) {
    if (used >= 32767) return 0;
    command_line[used++] = value;
    command_line[used] = L'\0';
    return 1;
}

/* Windows CRT argv quoting, including quotes and runs of trailing backslashes. */
static int argument(const wchar_t *value) {
    size_t slashes;
    if (used && !append(L' ')) return 0;
    if (!append(L'"')) return 0;
    while (*value) {
        slashes = 0;
        while (*value == L'\\') { ++slashes; ++value; }
        if (*value == L'"' || !*value) slashes *= 2;
        while (slashes--) if (!append(L'\\')) return 0;
        if (*value == L'"' && !append(L'\\')) return 0;
        if (*value && !append(*value++)) return 0;
    }
    return append(L'"');
}

static int absolute_drive(const wchar_t *path) {
    return ((path[0] >= L'A' && path[0] <= L'Z') ||
            (path[0] >= L'a' && path[0] <= L'z')) &&
        path[1] == L':' && (path[2] == L'\\' || path[2] == L'/');
}

int wmain(int argc, wchar_t **argv) {
    wchar_t python[32768], script[32768];
    DWORD n_python, n_script, exit_code;
    STARTUPINFOW startup = {0};
    PROCESS_INFORMATION process = {0};
    int index;
    n_python = GetEnvironmentVariableW(L"REVIEW_MOCK_PYTHON", python, 32768);
    n_script = GetEnvironmentVariableW(L"REVIEW_MOCK_SCRIPT", script, 32768);
    if (n_python < 3 || n_python >= 32768 || n_script < 3 || n_script >= 32768 ||
            !absolute_drive(python) || !absolute_drive(script) || argc > 32) return 120;
    if (!argument(python) || !argument(script)) return 121;
    for (index = 1; index < argc; ++index) if (!argument(argv[index])) return 121;
    startup.cb = (DWORD)sizeof(startup);
    startup.dwFlags = STARTF_USESTDHANDLES;
    startup.hStdInput = GetStdHandle(STD_INPUT_HANDLE);
    startup.hStdOutput = GetStdHandle(STD_OUTPUT_HANDLE);
    startup.hStdError = GetStdHandle(STD_ERROR_HANDLE);
    if (!CreateProcessW(python, command_line, NULL, NULL, TRUE,
            CREATE_NO_WINDOW, NULL, NULL, &startup, &process)) return 122;
    CloseHandle(process.hThread);
    if (WaitForSingleObject(process.hProcess, 30000) != WAIT_OBJECT_0) {
        TerminateProcess(process.hProcess, 123);
        WaitForSingleObject(process.hProcess, 5000);
        CloseHandle(process.hProcess);
        return 123;
    }
    if (!GetExitCodeProcess(process.hProcess, &exit_code)) {
        CloseHandle(process.hProcess);
        return 124;
    }
    CloseHandle(process.hProcess);
    return (int)exit_code;
}
