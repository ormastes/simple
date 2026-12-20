/* POSIX stand-ins for the two Win32 calls used by the extracted path mapper.
 * TEST_WIDE_TEMP models a value not representable in the narrow CRT TEMP. */
#include <locale.h>
#include <wchar.h>
typedef unsigned long DWORD;
#define CP_UTF8 65001
#define WC_ERR_INVALID_CHARS 0x80
DWORD GetEnvironmentVariableW(const wchar_t *key, wchar_t *out, DWORD cap) {
    assert(wcscmp(key, L"TEMP") == 0);
    const char *value = getenv("TEST_WIDE_TEMP");
    if (!value) value = getenv("TEMP");
    if (!value) return 0;
    size_t n = mbstowcs(NULL, value, 0);
    assert(n != (size_t)-1);
    if (n >= cap) return (DWORD)n + 1;
    return (DWORD)mbstowcs(out, value, cap);
}
int WideCharToMultiByte(unsigned page, DWORD flags, const wchar_t *text,
                                      int len, char *out, int cap, void *fallback, void *used) {
    assert(page == CP_UTF8 && flags == WC_ERR_INVALID_CHARS && !fallback && !used);
    assert(len == -1);
    size_t n = wcstombs(NULL, text, 0);
    if (n == (size_t)-1) return 0;
    if (!out) return (int)n + 1;
    if (n >= (size_t)cap) return 0;
    return (int)wcstombs(out, text, cap) + 1;
}
