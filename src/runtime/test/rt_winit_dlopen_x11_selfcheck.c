/* Selfcheck harness for `src/runtime/runtime_winit_dlopen.h` and X11 expose
 * (`WindowEvent::RedrawRequested`) committed-frame re-presentation.
 *
 * Modes:
 *   --fail-closed
 *       Verifies every disjoint failure sentinel when no `libspl_winit`
 *       provider can be loaded (`SIMPLE_SPL_WINIT_PATH` points to an absent path).
 *
 *   --x11-redraw-live <ready_file> <done_file>
 *       Opens a real 96x72 X11 window via `runtime_winit_dlopen.h` ->
 *       `libspl_winit.so` on `$DISPLAY` (private Xvfb), commits a 4-quadrant
 *       color frame once, overwrites staging with uncommitted black, forces
 *       the X server to wipe the window and emit a genuine `Expose` via
 *       `XClearArea(..., True)`, pumps `rt_winit_event_loop_poll_events` so
 *       `WindowEvent::RedrawRequested` re-presents the committed 4-color frame,
 *       writes the X11 window ID to `<ready_file>`, waits for `<done_file>`,
 *       and releases all handles cleanly.
 */
#define SIMPLE_RUNTIME_WINIT_STANDALONE_CSTR 1
#include "runtime_winit_dlopen.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static void sleep_ms(int ms) {
#if defined(_WIN32)
    Sleep((DWORD)ms);
#else
    struct timespec ts;
    ts.tv_sec = ms / 1000;
    ts.tv_nsec = (long)(ms % 1000) * 1000000L;
    nanosleep(&ts, NULL);
#endif
}

static void drain_events(int64_t el) {
    for (int i = 0; i < 64; i++) {
        int64_t ev = rt_winit_event_loop_poll_events(el, 1);
        if (ev <= 0) break;
        (void)rt_winit_event_free(ev);
    }
}

static int run_fail_closed(void) {
    if (rt_winit_event_loop_new() != 0) return 10;
    if (rt_winit_window_new(1, 64, 64, (int64_t)(uintptr_t)"test") != 0) return 11;
    if (rt_winit_window_staging_ptr(1, 64, 64) != 0) return 12;
    if (rt_winit_window_stage_clear(1, 64, 64, 0) != 0) return 13;
    if (rt_winit_window_stage_fill_rect(1, 0, 0, 8, 8, 0) != 0) return 14;
    if (rt_winit_window_stage_blit_rect(1, 0, 0, 0, 0, 0) != 0) return 15;
    if (rt_winit_window_present_staged(1, 64, 64) != 0) return 16;

    if (rt_winit_event_loop_poll_events(1, 1) != -1) return 20;
    if (rt_winit_window_poll_event(1, 1) != -1) return 21;
    if (rt_winit_event_loop_wait_events(1, 0) != -1) return 22;
    if (rt_winit_event_loop_window_count(1) != -1) return 23;

    if (rt_winit_window_inner_width(1) != -1) return 30;
    if (rt_winit_window_inner_height(1) != -1) return 31;
    if (rt_winit_window_scale_factor_milli(1) != -1) return 32;
    if (rt_winit_window_position_x(1) != INT64_MIN) return 33;
    if (rt_winit_window_position_y(1) != INT64_MIN) return 34;
    if (rt_winit_window_set_position(1, 0, 0) != 0) return 35;
    if (rt_winit_window_surface_kind(1) != 0) return 36;
    if (rt_winit_window_surface_display(1) != 0) return 37;
    if (rt_winit_window_surface_window(1) != 0) return 38;
    if (rt_winit_window_set_fullscreen(1, true)) return 39;
    if (rt_winit_window_is_fullscreen(1)) return 40;

    if (rt_winit_event_get_type(1) != -1) return 50;
    if (rt_winit_event_get_window_id(1) != 0) return 51;
    if (rt_winit_event_window_x(1) != INT64_MIN) return 52;
    if (rt_winit_event_window_y(1) != INT64_MIN) return 53;
    if (rt_winit_event_key_scancode(1) != -1) return 54;
    if (rt_winit_event_key_keycode(1) != -1) return 55;
    if (rt_winit_event_key_pressed(1) != -1) return 56;
    if (rt_winit_event_key_packed(1) != -1) return 57;
    if (rt_winit_event_key_shifted(1) != -1) return 58;
    if (rt_winit_event_text_len(1) != -1) return 59;
    if (rt_winit_event_text_byte(1, 0) != -1) return 60;
    if (rt_winit_event_mouse_button(1) != -1) return 61;
    if (rt_winit_event_mouse_pressed(1) != -1) return 62;
    if (rt_winit_event_mouse_x_milli(1) != INT64_MIN) return 63;
    if (rt_winit_event_mouse_y_milli(1) != INT64_MIN) return 64;
    if (rt_winit_event_wheel_x_milli(1) != INT64_MIN) return 65;
    if (rt_winit_event_wheel_y_milli(1) != INT64_MIN) return 66;

    if (rt_winit_event_free(1)) return 70;
    if (rt_winit_window_free(1)) return 71;
    if (rt_winit_event_loop_free(1)) return 72;

    printf("WINIT_DLOPEN_FAIL_CLOSED_PASS\n");
    return 0;
}

#if !defined(_WIN32)
typedef int (*xclear_area_fn)(void* dpy, unsigned long win, int x, int y,
                              unsigned int w, unsigned int h, int exposures);
typedef int (*xsync_fn)(void* dpy, int discard);

static int trigger_x11_expose(void* dpy, unsigned long xwin) {
    if (!dpy || xwin == 0) return 0;
    void* xlib = dlopen("libX11.so.6", RTLD_NOW | RTLD_LOCAL);
    if (!xlib) xlib = dlopen("libX11.so", RTLD_NOW | RTLD_LOCAL);
    if (!xlib) return 0;
    xclear_area_fn p_clear = (xclear_area_fn)dlsym(xlib, "XClearArea");
    xsync_fn p_sync = (xsync_fn)dlsym(xlib, "XSync");
    if (!p_clear || !p_sync) return 0;
    p_clear(dpy, xwin, 0, 0, 0, 0, 1 /* True: generate Expose */);
    p_sync(dpy, 0 /* False: do not discard queued Expose */);
    return 1;
}
#endif

static int run_x11_redraw_live(const char* ready_file, const char* done_file) {
#if defined(_WIN32)
    (void)ready_file;
    (void)done_file;
    return 2;
#else
    const int64_t w = 96;
    const int64_t h = 72;
    int64_t el = rt_winit_event_loop_new();
    if (el <= 0) {
        fprintf(stderr, "event_loop_new failed\n");
        return 20;
    }
    int64_t win = rt_winit_window_new(
        el, w, h, (int64_t)(uintptr_t)"SimpleX11RedrawRepro"
    );
    if (win <= 0) {
        fprintf(stderr, "window_new failed\n");
        (void)rt_winit_event_loop_free(el);
        return 21;
    }

    int64_t ptr = rt_winit_window_staging_ptr(win, w, h);
    if (ptr == 0) {
        fprintf(stderr, "staging_ptr failed\n");
        (void)rt_winit_window_free(win);
        (void)rt_winit_event_loop_free(el);
        return 22;
    }

    uint32_t* px = (uint32_t*)(uintptr_t)ptr;
    for (int64_t y = 0; y < h; y++) {
        for (int64_t x = 0; x < w; x++) {
            uint32_t c;
            if (y < h / 2) {
                c = (x < w / 2) ? 0xFFE63946u : 0xFF2A9D8Fu;
            } else {
                c = (x < w / 2) ? 0xFFE9C46Au : 0xFF264653u;
            }
            px[y * w + x] = c;
        }
    }

    if (rt_winit_window_present_staged(win, w, h) != 1) {
        fprintf(stderr, "present_staged failed\n");
        (void)rt_winit_window_free(win);
        (void)rt_winit_event_loop_free(el);
        return 23;
    }

    for (int i = 0; i < 15; i++) {
        drain_events(el);
        sleep_ms(20);
    }

    /* Poison staging WITHOUT presenting: RedrawRequested must replay the last
     * committed 4-color frame, never uncommitted staging scratch. */
    uint32_t* scratch = (uint32_t*)(uintptr_t)rt_winit_window_staging_ptr(win, w, h);
    if (scratch) {
        for (int64_t i = 0; i < w * h; i++) {
            scratch[i] = 0xFF000000u;
        }
    }

    int64_t kind = rt_winit_window_surface_kind(win);
    void* x11_dpy = (void*)(uintptr_t)rt_winit_window_surface_display(win);
    unsigned long x11_win = (unsigned long)rt_winit_window_surface_window(win);
    if (kind != 1 || !x11_dpy || x11_win == 0) {
        fprintf(stderr, "unexpected X11 surface handles: kind=%" PRId64 "\n", kind);
        (void)rt_winit_window_free(win);
        (void)rt_winit_event_loop_free(el);
        return 24;
    }

    /* Force Xvfb to wipe the window surface to blank and emit Expose. */
    if (!trigger_x11_expose(x11_dpy, x11_win)) {
        fprintf(stderr, "trigger_x11_expose failed\n");
        (void)rt_winit_window_free(win);
        (void)rt_winit_event_loop_free(el);
        return 25;
    }

    /* Pump winit events so WindowEvent::RedrawRequested re-presents committed pixels. */
    for (int i = 0; i < 20; i++) {
        drain_events(el);
        sleep_ms(20);
    }

    FILE* rf = fopen(ready_file, "w");
    if (!rf) {
        (void)rt_winit_window_free(win);
        (void)rt_winit_event_loop_free(el);
        return 26;
    }
    fprintf(rf, "0x%lx\n", x11_win);
    fclose(rf);

    for (int wait_i = 0; wait_i < 250; wait_i++) {
        if (access(done_file, F_OK) == 0) break;
        drain_events(el);
        sleep_ms(20);
    }

    if (!rt_winit_window_free(win)) return 27;
    if (!rt_winit_event_loop_free(el)) return 28;
    printf("WINIT_X11_REDRAW_LIVE_PASS win=0x%lx\n", x11_win);
    return 0;
#endif
}

int main(int argc, char** argv) {
    if (argc == 2 && strcmp(argv[1], "--fail-closed") == 0) {
        return run_fail_closed();
    }
    if (argc == 4 && strcmp(argv[1], "--x11-redraw-live") == 0) {
        return run_x11_redraw_live(argv[2], argv[3]);
    }
    fprintf(stderr, "usage: %s --fail-closed | --x11-redraw-live <ready> <done>\n", argv[0]);
    return 2;
}
