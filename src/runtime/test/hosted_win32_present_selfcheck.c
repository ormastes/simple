/* Live desktop probe and window/pixel selfcheck for hosted_win32.c.
 *
 *   present_selfcheck --probe <out.bmp>
 *       Raw Win32 only (no rt_win32_*): shows a two-colour window and reads it
 *       back from the SCREEN. Last line: "desktop_session_probe: PASS" (exit 0)
 *       or "BLOCKED: no interactive desktop" (exit 3: window station not
 *       visible, window not created, or screen not capturable) or "FAIL: ..."
 *       (exit 1: captured, but wrong pixels, e.g. an occluded window).
 *   present_selfcheck <frame1.bmp> <frame2.bmp>
 *       Presents a frame through rt_win32_dib_present and compares every client
 *       pixel captured from the screen; then posts a click and draws a marker
 *       at the DELIVERED coordinates, so frame 2 matches only if the input
 *       arrived. Last line: "hosted_win32_present_selfcheck: PASS" (exit 0).
 *
 * This is C runtime evidence: GDI only, no GPU, DirectX, swapchain or Simple
 * application. Off Windows nothing can be checked, so it fails (exit 2). */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#ifndef _WIN32
int main(void)
{
    puts("ERROR — nothing was checked (requires Windows)");
    return 2;
}
#else
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <dwmapi.h>

extern int64_t rt_win32_window_new(int64_t w, int64_t h, int64_t title);
extern bool rt_win32_window_close(int64_t hwnd_id);
extern int64_t rt_win32_window_raw_hwnd(int64_t hwnd_id);
extern int64_t rt_win32_dib_create(int64_t hwnd_id, int64_t w, int64_t h, int64_t fill_color);
extern bool rt_win32_dib_fill_rect(int64_t dib, int64_t x, int64_t y, int64_t w, int64_t h, int64_t color);
extern bool rt_win32_dib_present(int64_t hwnd_id, int64_t dib);
extern int64_t rt_win32_message_pump(int64_t hwnd_id);
extern int64_t rt_win32_event_poll(int64_t hwnd_id);
extern int64_t rt_win32_event_lparam(int64_t hwnd_id);

#define CHECK(c) do { if (!(c)) { printf("FAIL %s:%d: %s (GetLastError=%lu)\n", __FILE__, __LINE__, #c, GetLastError()); return 1; } } while (0)

enum { W = 320, H = 240, CLICK_X = 200, CLICK_Y = 150, MARK = 24, WAIT_MS = 10000 };

static uint32_t g_shot[W * H];
static bool g_captured;       /* last capture_client() succeeded */
static DWORD g_capture_error; /* GetLastError() where it failed */
static int g_marker_x = -1, g_marker_y = -1;

/* Expected 0xRRGGBB, computed independently of the runtime's DIB. */
static uint32_t frame_pixel(int x, int y)
{
    if (g_marker_x >= 0 && x >= g_marker_x && x < g_marker_x + MARK &&
        y >= g_marker_y && y < g_marker_y + MARK) return 0xF0F0F0;
    if (x >= 20 && x < 140 && y >= 20 && y < 100) return 0xD02040;
    if (x >= 180 && x < 300 && y >= 20 && y < 100) return 0x20B050;
    if (x >= 20 && x < 300 && y >= 140 && y < 220) return 0x3060E0;
    return 0x102030;
}

static uint32_t probe_pixel(int x, int y)
{
    (void)y;
    return x < W / 2 ? 0x2468AC : 0xE0A020;
}

static LRESULT CALLBACK probe_proc(HWND hwnd, UINT msg, WPARAM wp, LPARAM lp)
{
    if (msg == WM_PAINT) {
        PAINTSTRUCT ps;
        HDC dc = BeginPaint(hwnd, &ps);
        RECT left = { 0, 0, W / 2, H }, right = { W / 2, 0, W, H };
        HBRUSH a = CreateSolidBrush(RGB(0x24, 0x68, 0xAC)), b = CreateSolidBrush(RGB(0xE0, 0xA0, 0x20));
        FillRect(dc, &left, a);
        FillRect(dc, &right, b);
        DeleteObject(a);
        DeleteObject(b);
        EndPaint(hwnd, &ps);
        return 0;
    }
    return DefWindowProcW(hwnd, msg, wp, lp);
}

/* Copy the window's client area from the screen DC into g_shot. */
static bool capture_client(HWND hwnd)
{
    POINT origin = { 0, 0 };
    BITMAPINFO bmi;
    void *bits = NULL;

    g_captured = false;
    g_capture_error = 0;
    memset(g_shot, 0, sizeof(g_shot));
    if (!ClientToScreen(hwnd, &origin)) {
        g_capture_error = GetLastError();
        return false;
    }
    memset(&bmi, 0, sizeof(bmi));
    bmi.bmiHeader.biSize = sizeof(bmi.bmiHeader);
    bmi.bmiHeader.biWidth = W;
    bmi.bmiHeader.biHeight = -H; /* top-down */
    bmi.bmiHeader.biPlanes = 1;
    bmi.bmiHeader.biBitCount = 32;
    bmi.bmiHeader.biCompression = BI_RGB;

    HDC screen = GetDC(NULL);
    if (!screen) {
        g_capture_error = GetLastError();
        return false;
    }
    HDC mem = CreateCompatibleDC(screen);
    HBITMAP bmp = mem ? CreateDIBSection(mem, &bmi, DIB_RGB_COLORS, &bits, NULL, 0) : NULL;
    if (!bmp) {
        g_capture_error = GetLastError();
    } else {
        HGDIOBJ old = SelectObject(mem, bmp);
        g_captured = BitBlt(mem, 0, 0, W, H, screen, origin.x, origin.y, SRCCOPY | CAPTUREBLT) != 0;
        if (!g_captured) g_capture_error = GetLastError();
        GdiFlush();
        if (g_captured) memcpy(g_shot, bits, sizeof(g_shot));
        SelectObject(mem, old);
        DeleteObject(bmp);
    }
    if (mem) DeleteDC(mem);
    ReleaseDC(NULL, screen);
    return g_captured;
}

static int mismatches(uint32_t (*expected)(int, int))
{
    int bad = 0;
    for (int y = 0; y < H; y++)
        for (int x = 0; x < W; x++)
            if ((g_shot[y * W + x] & 0xFFFFFF) != expected(x, y)) bad++;
    return bad;
}

/* Recapture until every pixel matches; the window is never redrawn here. */
static bool wait_for_pixels(HWND hwnd, uint32_t (*expected)(int, int), const char *what)
{
    ULONGLONG end = GetTickCount64() + WAIT_MS;
    int bad;
    for (;;) {
        MSG msg;
        while (PeekMessageW(&msg, hwnd, 0, 0, PM_REMOVE)) DispatchMessageW(&msg);
        capture_client(hwnd);
        bad = mismatches(expected);
        if ((g_captured && bad == 0) || GetTickCount64() >= end) break;
        Sleep(100);
    }
    printf("%s: captured=%d error=%lu pixels=%d mismatched=%d sample=%06x expected=%06x\n", what,
           g_captured, g_capture_error, W * H, bad, (unsigned)(g_shot[60 * W + 60] & 0xFFFFFF), (unsigned)expected(60, 60));
    return g_captured && bad == 0;
}

static bool save_bmp(const char *path)
{
    BITMAPFILEHEADER fh;
    BITMAPINFOHEADER ih;
    FILE *f = fopen(path, "wb");
    if (!f) return false;
    memset(&fh, 0, sizeof(fh));
    memset(&ih, 0, sizeof(ih));
    fh.bfType = 0x4D42;
    fh.bfOffBits = sizeof(fh) + sizeof(ih);
    fh.bfSize = fh.bfOffBits + sizeof(g_shot);
    ih.biSize = sizeof(ih);
    ih.biWidth = W;
    ih.biHeight = -H;
    ih.biPlanes = 1;
    ih.biBitCount = 32;
    bool ok = fwrite(&fh, sizeof(fh), 1, f) == 1 && fwrite(&ih, sizeof(ih), 1, f) == 1 &&
              fwrite(g_shot, sizeof(g_shot), 1, f) == 1;
    return fclose(f) == 0 && ok;
}

static int blocked(const char *reason, DWORD error)
{
    printf("probe reason: %s (GetLastError=%lu)\n", reason, error);
    puts("BLOCKED: no interactive desktop");
    return 3;
}

static int probe(const char *bmp_path)
{
    char station[64] = "?";
    USEROBJECTFLAGS flags;
    DWORD session = 0;
    HWINSTA ws = GetProcessWindowStation();
    memset(&flags, 0, sizeof(flags));
    ProcessIdToSessionId(GetCurrentProcessId(), &session);
    GetUserObjectInformationA(ws, UOI_NAME, station, sizeof(station), NULL);
    GetUserObjectInformationA(ws, UOI_FLAGS, &flags, sizeof(flags), NULL);
    printf("session=%lu window_station=%s visible=%d screen=%dx%d\n", session, station,
           (flags.dwFlags & WSF_VISIBLE) != 0, GetSystemMetrics(SM_CXSCREEN), GetSystemMetrics(SM_CYSCREEN));
    if (!(flags.dwFlags & WSF_VISIBLE)) return blocked("window station is not visible", 0);

    WNDCLASSW wc;
    memset(&wc, 0, sizeof(wc));
    wc.lpfnWndProc = probe_proc;
    wc.hInstance = GetModuleHandleW(NULL);
    wc.lpszClassName = L"SimpleDesktopProbe";
    if (!RegisterClassW(&wc)) {
        printf("FAIL: RegisterClass (GetLastError=%lu)\n", GetLastError());
        return 1;
    }
    HWND hwnd = CreateWindowExW(WS_EX_TOPMOST | WS_EX_TOOLWINDOW, wc.lpszClassName, L"SimpleDesktopProbe",
                                WS_POPUP, 120, 120, W, H, NULL, NULL, wc.hInstance, NULL);
    if (!hwnd) return blocked("CreateWindowEx failed", GetLastError());
    /* Park the cursor so later checks get no stray WM_MOUSEMOVE. */
    SetCursorPos(GetSystemMetrics(SM_CXSCREEN) - 1, GetSystemMetrics(SM_CYSCREEN) / 2);
    ShowWindow(hwnd, SW_SHOWNOACTIVATE);
    UpdateWindow(hwnd);

    bool ok = wait_for_pixels(hwnd, probe_pixel, "probe window");
    if (!save_bmp(bmp_path)) {
        printf("FAIL: cannot write %s\n", bmp_path);
        return 1;
    }
    if (!g_captured) return blocked("screen capture failed", g_capture_error);
    if (!ok) {
        puts("FAIL: desktop probe captured the screen but not the window's pixels");
        return 1;
    }
    DestroyWindow(hwnd);
    puts("desktop_session_probe: PASS");
    return 0;
}

static int present(const char *frame1, const char *frame2)
{
    int64_t win = rt_win32_window_new(W, H, (int64_t)(uintptr_t)"SimpleOS hosted Win32 present check");
    CHECK(win > 0);
    HWND hwnd = (HWND)(uintptr_t)rt_win32_window_raw_hwnd(win);
    CHECK(IsWindow(hwnd));

    /* Square corners: DWM may otherwise clip the client area's bottom corners. */
    DWORD square = 1; /* DWMWCP_DONOTROUND */
    HRESULT hr = DwmSetWindowAttribute(hwnd, 33 /* DWMWA_WINDOW_CORNER_PREFERENCE */, &square, sizeof(square));
    CHECK(SetWindowPos(hwnd, HWND_TOPMOST, 120, 120, 0, 0, SWP_NOSIZE | SWP_NOACTIVATE));
    (void)rt_win32_message_pump(win);

    RECT client;
    CHECK(GetClientRect(hwnd, &client));
    printf("window: hwnd=0x%llx visible=%d client=%ldx%ld corner_hr=0x%lx\n",
           (unsigned long long)(uintptr_t)hwnd, IsWindowVisible(hwnd) != 0, client.right, client.bottom,
           (unsigned long)hr);
    CHECK(IsWindowVisible(hwnd));
    CHECK(client.right == W && client.bottom == H);

    int64_t dib = rt_win32_dib_create(win, W, H, 0xFF102030);
    CHECK(dib > 0);
    CHECK(rt_win32_dib_fill_rect(dib, 20, 20, 120, 80, 0xFFD02040));
    CHECK(rt_win32_dib_fill_rect(dib, 180, 20, 120, 80, 0xFF20B050));
    CHECK(rt_win32_dib_fill_rect(dib, 20, 140, 280, 80, 0xFF3060E0));

    /* Control: the frame must not already be on screen before present. */
    CHECK(capture_client(hwnd));
    CHECK(mismatches(frame_pixel) != 0);

    CHECK(rt_win32_dib_present(win, dib));
    bool ok = wait_for_pixels(hwnd, frame_pixel, "frame 1");
    CHECK(save_bmp(frame1));
    CHECK(ok);

    while (rt_win32_event_poll(win) != 0) {}
    CHECK(PostMessageW(hwnd, WM_LBUTTONDOWN, MK_LBUTTON, MAKELPARAM(CLICK_X, CLICK_Y)));
    (void)rt_win32_message_pump(win);
    int64_t ev;
    while ((ev = rt_win32_event_poll(win)) != 0 && ev != WM_LBUTTONDOWN) {}
    CHECK(ev == WM_LBUTTONDOWN);
    int64_t lp = rt_win32_event_lparam(win);
    printf("delivered: WM_LBUTTONDOWN x=%d y=%d\n", (int)LOWORD(lp), (int)HIWORD(lp));
    CHECK(rt_win32_dib_fill_rect(dib, LOWORD(lp), HIWORD(lp), MARK, MARK, 0xFFF0F0F0));
    CHECK(rt_win32_dib_present(win, dib));
    g_marker_x = CLICK_X;
    g_marker_y = CLICK_Y;
    ok = wait_for_pixels(hwnd, frame_pixel, "frame 2");
    CHECK(save_bmp(frame2));
    CHECK(ok);

    CHECK(rt_win32_window_close(win));
    puts("hosted_win32_present_selfcheck: PASS");
    return 0;
}

int main(int argc, char **argv)
{
    setvbuf(stdout, NULL, _IONBF, 0);
    SetProcessDPIAware(); /* client pixels == screen pixels */
    if (argc == 3 && strcmp(argv[1], "--probe") == 0) return probe(argv[2]);
    if (argc == 3) return present(argv[1], argv[2]);
    puts("ERROR: usage: --probe <out.bmp> | <frame1.bmp> <frame2.bmp>");
    return 2;
}
#endif
