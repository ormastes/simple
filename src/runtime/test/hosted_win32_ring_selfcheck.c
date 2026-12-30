/* Live selfcheck for hosted_win32 bounded 256-entry event ring + raw HWND getter.
 * Non-Windows hosts exit 77 (skip). */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

#define CHECK(c) do { if (!(c)) { fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #c); return 1; } } while (0)

#ifndef _WIN32
int main(void) { return 77; }
#else
#define WIN32_LEAN_AND_MEAN
#include <windows.h>

extern int64_t rt_win32_window_new(int64_t w, int64_t h, int64_t title);
extern bool rt_win32_window_close(int64_t hwnd_id);
extern int64_t rt_win32_message_pump(int64_t hwnd_id);
extern int64_t rt_win32_window_raw_hwnd(int64_t hwnd_id);
extern int64_t rt_win32_event_poll(int64_t hwnd_id);
extern int64_t rt_win32_event_wparam(int64_t hwnd_id);
extern int64_t rt_win32_event_lparam(int64_t hwnd_id);

/* Next ring event; focus changes come from the desktop, not from this test. */
static int64_t next_event(int64_t win_id) {
    int64_t ev;
    do { ev = rt_win32_event_poll(win_id); } while (ev == WM_SETFOCUS || ev == WM_KILLFOCUS);
    return ev;
}

int main(void) {
    CHECK(rt_win32_window_raw_hwnd(0) == 0);
    CHECK(rt_win32_event_poll(0) == 0);
    CHECK(rt_win32_event_wparam(0) == 0);
    CHECK(rt_win32_event_lparam(0) == 0);

    int64_t win_id = rt_win32_window_new(160, 120, (int64_t)(uintptr_t)"RingCheck");
    CHECK(win_id > 0);
    int64_t raw = rt_win32_window_raw_hwnd(win_id);
    CHECK(raw != 0);
    HWND hwnd = (HWND)(uintptr_t)raw;
    printf("window: hwnd=0x%llx\n", (unsigned long long)raw);

    /* Drain any initial window-creation messages first. */
    (void)rt_win32_message_pump(win_id);
    while (rt_win32_event_poll(win_id) != 0) {}

    /* Post 260 WM_CHAR messages (>256 cap) to verify drop-oldest bounded ring. */
    for (int i = 0; i < 260; i++) {
        CHECK(PostMessageW(hwnd, WM_CHAR, (WPARAM)(0x100 + i), (LPARAM)(0x2000 + i)) != 0);
    }
    int64_t last = rt_win32_message_pump(win_id);
    CHECK(last == WM_CHAR);

    /* Focus events share the ring, so each may displace one more oldest char. */
    int count = 0, focus = 0;
    int64_t first_wp = -1, last_wp = -1, last_lp = -1;
    int64_t ev;
    while ((ev = rt_win32_event_poll(win_id)) != 0) {
        if (ev == WM_SETFOCUS || ev == WM_KILLFOCUS) { focus++; continue; }
        CHECK(ev == WM_CHAR);
        int64_t wp = rt_win32_event_wparam(win_id);
        int64_t lp = rt_win32_event_lparam(win_id);
        if (count == 0) first_wp = wp;
        CHECK(wp == first_wp + count); /* contiguous, in order */
        last_wp = wp;
        last_lp = lp;
        count++;
    }
    CHECK(count + focus == 256);
    CHECK(focus <= 8);
    CHECK(first_wp == 0x104 + focus); /* oldest 4 dropped (0x100..0x103) */
    CHECK(last_wp == 0x100 + 259);
    CHECK(last_lp == 0x2000 + 259);
    printf("delivered: WM_CHAR x%d wparam=0x%llx..0x%llx\n", count,
           (unsigned long long)first_wp, (unsigned long long)last_wp);

    /* Empty drain resets last_popped wparam/lparam to 0. */
    CHECK(rt_win32_event_poll(win_id) == 0);
    CHECK(rt_win32_event_wparam(win_id) == 0);
    CHECK(rt_win32_event_lparam(win_id) == 0);

    /* Post WM_KEYDOWN and WM_MOUSEWHEEL and confirm delivery + payloads. */
    CHECK(PostMessageW(hwnd, WM_KEYDOWN, (WPARAM)0x41, (LPARAM)0x001E0001) != 0);
    CHECK(PostMessageW(hwnd, WM_MOUSEWHEEL, (WPARAM)MAKEWPARAM(0, 120), (LPARAM)MAKELPARAM(10, 20)) != 0);
    (void)rt_win32_message_pump(win_id);

    CHECK(next_event(win_id) == WM_KEYDOWN);
    CHECK(rt_win32_event_wparam(win_id) == 0x41);
    CHECK(rt_win32_event_lparam(win_id) == 0x001E0001);
    printf("delivered: WM_KEYDOWN wparam=0x41 lparam=0x1e0001\n");
    /* The wheel message and the WM_CHAR that TranslateMessage makes from the
     * key are both required, once each, in either order. */
    bool got_wheel = false, got_char = false;
    while ((ev = next_event(win_id)) != 0) {
        int64_t wp = rt_win32_event_wparam(win_id);
        int64_t lp = rt_win32_event_lparam(win_id);
        if (ev == WM_MOUSEWHEEL) {
            CHECK(!got_wheel);
            CHECK(wp == (int64_t)MAKEWPARAM(0, 120));
            CHECK(lp == (int64_t)MAKELPARAM(10, 20));
            got_wheel = true;
            printf("delivered: WM_MOUSEWHEEL delta=120 x=10 y=20\n");
        } else {
            CHECK(ev == WM_CHAR);
            CHECK(!got_char);
            CHECK(wp == 'a' || wp == 'A');
            got_char = true;
            printf("delivered: WM_CHAR wparam=0x%llx (translated)\n", (unsigned long long)wp);
        }
    }
    CHECK(got_wheel);
    CHECK(got_char);

    /* Non-queued sent WM_SIZE must be captured directly by wnd_proc. */
    SendMessageW(hwnd, WM_SIZE, (WPARAM)0, (LPARAM)MAKELPARAM(320, 240));
    CHECK(next_event(win_id) == WM_SIZE);
    CHECK(rt_win32_event_lparam(win_id) == (int64_t)MAKELPARAM(320, 240));
    CHECK(rt_win32_event_poll(win_id) == 0);

    CHECK(rt_win32_window_close(win_id) != 0);
    printf("hosted_win32_ring_selfcheck: PASS\n");
    return 0;
}
#endif
