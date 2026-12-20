/* runtime_winit_dlopen.h -- lazy dlopen C bridge for the rt_winit_* window/event ABI.
 *
 * Resolves the sibling SFFI provider cdylib (`build/sffi/libspl_winit.{dylib,so,dll}`
 * or `$SIMPLE_SPL_WINIT_PATH`, built via `scripts/build/build_spl_winit.shs`)
 * on first call, caches all function pointers once per process, and adapts
 * Simple native text/bool ABI values to `spl_winit`'s C-ABI exports.
 *
 * Fail-closed contract: when the provider cdylib is absent, fails signature
 * policy (`SIMPLE_SPL_WINIT_REQUIRE_SIGNATURE=1`), or misses required exports,
 * every entry point returns its canonical disjoint failure sentinel (`0`, `-1`,
 * `INT64_MIN`, or `false`) without crashing or fabricating handles.
 *
 * Included once by `src/runtime/runtime_native.c` (after `rt_text_view_abi`).
 * Standalone selfcheck harnesses may define `SIMPLE_RUNTIME_WINIT_STANDALONE_CSTR=1`
 * to pass raw `const char*` pointers (cast to `int64_t`) for `title`.
 */
#ifndef SIMPLE_RUNTIME_WINIT_DLOPEN_H
#define SIMPLE_RUNTIME_WINIT_DLOPEN_H

#include <limits.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32)
#include <windows.h>
#else
#include <dlfcn.h>
#include <fcntl.h>
#include <pthread.h>
#include <sys/stat.h>
#include <unistd.h>
#endif

typedef int64_t (*spl_winit_fn_i64_0)(void);
typedef int64_t (*spl_winit_fn_i64_1)(int64_t);
typedef int64_t (*spl_winit_fn_i64_2)(int64_t, int64_t);
typedef int64_t (*spl_winit_fn_i64_3)(int64_t, int64_t, int64_t);
typedef int64_t (*spl_winit_fn_i64_4)(int64_t, int64_t, int64_t, int64_t);
typedef int64_t (*spl_winit_fn_i64_6)(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t);
typedef bool (*spl_winit_fn_bool_1)(int64_t);

typedef struct {
    int loaded;
    void* handle;
    spl_winit_fn_i64_0 event_loop_new;
    spl_winit_fn_i64_2 event_loop_poll_events;
    spl_winit_fn_i64_2 window_poll_event;
    spl_winit_fn_i64_2 event_loop_wait_events;
    spl_winit_fn_i64_1 event_loop_window_count;
    spl_winit_fn_bool_1 event_loop_free;
    spl_winit_fn_i64_4 window_new;
    spl_winit_fn_i64_3 window_staging_ptr;
    spl_winit_fn_i64_4 window_stage_clear;
    spl_winit_fn_i64_6 window_stage_blit_rect;
    spl_winit_fn_i64_6 window_stage_fill_rect;
    spl_winit_fn_i64_3 window_present_staged;
    spl_winit_fn_bool_1 window_free;
    spl_winit_fn_i64_1 window_position_x;
    spl_winit_fn_i64_1 window_position_y;
    spl_winit_fn_i64_3 window_set_position;
    spl_winit_fn_i64_2 window_set_fullscreen;
    spl_winit_fn_i64_1 window_is_fullscreen;
    spl_winit_fn_i64_2 window_set_decorations;
    spl_winit_fn_i64_1 window_drag;
    spl_winit_fn_i64_2 window_drag_resize;
    spl_winit_fn_i64_2 window_set_minimized;
    spl_winit_fn_i64_2 window_set_maximized;
    spl_winit_fn_i64_1 window_is_maximized;
    spl_winit_fn_i64_1 window_inner_width;
    spl_winit_fn_i64_1 window_inner_height;
    spl_winit_fn_i64_1 window_surface_kind;
    spl_winit_fn_i64_1 window_surface_display;
    spl_winit_fn_i64_1 window_surface_window;
    spl_winit_fn_i64_1 window_scale_factor_milli;
    spl_winit_fn_i64_1 event_get_type;
    spl_winit_fn_i64_1 event_get_window_id;
    spl_winit_fn_i64_1 event_window_x;
    spl_winit_fn_i64_1 event_window_y;
    spl_winit_fn_i64_1 event_key_scancode;
    spl_winit_fn_i64_1 event_key_keycode;
    spl_winit_fn_i64_1 event_key_pressed;
    spl_winit_fn_i64_1 event_key_packed;
    spl_winit_fn_i64_1 event_key_shifted;
    spl_winit_fn_i64_1 event_text_len;
    spl_winit_fn_i64_2 event_text_byte;
    spl_winit_fn_i64_1 event_mouse_button;
    spl_winit_fn_i64_1 event_mouse_pressed;
    spl_winit_fn_i64_1 event_mouse_x_milli;
    spl_winit_fn_i64_1 event_mouse_y_milli;
    spl_winit_fn_i64_1 event_wheel_x_milli;
    spl_winit_fn_i64_1 event_wheel_y_milli;
    spl_winit_fn_bool_1 event_free;
} spl_winit_dlopen_table;

static spl_winit_dlopen_table g_spl_winit_table;

#if defined(_WIN32)
static INIT_ONCE g_spl_winit_once = INIT_ONCE_STATIC_INIT;
#else
static pthread_once_t g_spl_winit_once = PTHREAD_ONCE_INIT;
#endif

static void* spl_winit_open_candidate_file(const char* path) {
    if (!path || path[0] == '\0') return NULL;
#if defined(_WIN32)
    DWORD attrs = GetFileAttributesA(path);
    if (attrs == INVALID_FILE_ATTRIBUTES ||
        (attrs & FILE_ATTRIBUTE_DIRECTORY) != 0 ||
        (attrs & FILE_ATTRIBUTE_REPARSE_POINT) != 0) {
        return NULL;
    }
    return (void*)LoadLibraryA(path);
#elif defined(__linux__)
    int fd = open(path, O_RDONLY | O_NOFOLLOW | O_CLOEXEC);
    if (fd < 0) return NULL;
    struct stat st;
    if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode)) {
        close(fd);
        return NULL;
    }
    char fd_path[64];
    int n = snprintf(fd_path, sizeof(fd_path), "/proc/self/fd/%d", fd);
    void* handle = NULL;
    if (n > 0 && (size_t)n < sizeof(fd_path)) {
        handle = dlopen(fd_path, RTLD_NOW | RTLD_LOCAL);
    }
    close(fd);
    return handle;
#else
    struct stat st;
    if (lstat(path, &st) != 0 || !S_ISREG(st.st_mode)) {
        return NULL;
    }
    if (strchr(path, '/') != NULL) {
        return dlopen(path, RTLD_NOW | RTLD_LOCAL);
    }
    size_t plen = strlen(path);
    char* rel = (char*)malloc(plen + 3);
    if (!rel) return NULL;
    rel[0] = '.';
    rel[1] = '/';
    memcpy(rel + 2, path, plen + 1);
    void* handle = dlopen(rel, RTLD_NOW | RTLD_LOCAL);
    free(rel);
    return handle;
#endif
}

static void* spl_winit_load_sym(void* handle, const char* name) {
    if (!handle || !name) return NULL;
#if defined(_WIN32)
    return (void*)GetProcAddress((HMODULE)handle, name);
#else
    return dlsym(handle, name);
#endif
}

static void spl_winit_close_lib(void* handle) {
    if (!handle) return;
#if defined(_WIN32)
    FreeLibrary((HMODULE)handle);
#else
    dlclose(handle);
#endif
}

static int spl_winit_populate_table(void* handle, spl_winit_dlopen_table* out) {
    memset(out, 0, sizeof(*out));
    out->handle = handle;

    /* Required core symbols (must match window_winit.spl canonical contract). */
    out->event_loop_new = (spl_winit_fn_i64_0)spl_winit_load_sym(handle, "rt_winit_event_loop_new");
    out->event_loop_poll_events = (spl_winit_fn_i64_2)spl_winit_load_sym(handle, "rt_winit_event_loop_poll_events");
    out->event_loop_wait_events = (spl_winit_fn_i64_2)spl_winit_load_sym(handle, "rt_winit_event_loop_wait_events");
    out->event_loop_free = (spl_winit_fn_bool_1)spl_winit_load_sym(handle, "rt_winit_event_loop_free");
    out->window_new = (spl_winit_fn_i64_4)spl_winit_load_sym(handle, "rt_winit_window_new");
    out->window_staging_ptr = (spl_winit_fn_i64_3)spl_winit_load_sym(handle, "rt_winit_window_staging_ptr");
    out->window_present_staged = (spl_winit_fn_i64_3)spl_winit_load_sym(handle, "rt_winit_window_present_staged");
    out->window_free = (spl_winit_fn_bool_1)spl_winit_load_sym(handle, "rt_winit_window_free");
    out->window_position_x = (spl_winit_fn_i64_1)spl_winit_load_sym(handle, "rt_winit_window_position_x");
    out->window_position_y = (spl_winit_fn_i64_1)spl_winit_load_sym(handle, "rt_winit_window_position_y");
    out->window_set_position = (spl_winit_fn_i64_3)spl_winit_load_sym(handle, "rt_winit_window_set_position");
    out->window_set_fullscreen = (spl_winit_fn_i64_2)spl_winit_load_sym(handle, "rt_winit_window_set_fullscreen");
    out->window_is_fullscreen = (spl_winit_fn_i64_1)spl_winit_load_sym(handle, "rt_winit_window_is_fullscreen");
    out->window_inner_width = (spl_winit_fn_i64_1)spl_winit_load_sym(handle, "rt_winit_window_inner_width");
    out->window_inner_height = (spl_winit_fn_i64_1)spl_winit_load_sym(handle, "rt_winit_window_inner_height");
    out->window_surface_kind = (spl_winit_fn_i64_1)spl_winit_load_sym(handle, "rt_winit_window_surface_kind");
    out->window_surface_display = (spl_winit_fn_i64_1)spl_winit_load_sym(handle, "rt_winit_window_surface_display");
    out->window_surface_window = (spl_winit_fn_i64_1)spl_winit_load_sym(handle, "rt_winit_window_surface_window");
    out->window_scale_factor_milli = (spl_winit_fn_i64_1)spl_winit_load_sym(handle, "rt_winit_window_scale_factor_milli");
    out->event_get_type = (spl_winit_fn_i64_1)spl_winit_load_sym(handle, "rt_winit_event_get_type");
    out->event_window_x = (spl_winit_fn_i64_1)spl_winit_load_sym(handle, "rt_winit_event_window_x");
    out->event_window_y = (spl_winit_fn_i64_1)spl_winit_load_sym(handle, "rt_winit_event_window_y");
    out->event_key_scancode = (spl_winit_fn_i64_1)spl_winit_load_sym(handle, "rt_winit_event_key_scancode");
    out->event_key_keycode = (spl_winit_fn_i64_1)spl_winit_load_sym(handle, "rt_winit_event_key_keycode");
    out->event_key_pressed = (spl_winit_fn_i64_1)spl_winit_load_sym(handle, "rt_winit_event_key_pressed");
    out->event_key_shifted = (spl_winit_fn_i64_1)spl_winit_load_sym(handle, "rt_winit_event_key_shifted");
    out->event_text_len = (spl_winit_fn_i64_1)spl_winit_load_sym(handle, "rt_winit_event_text_len");
    out->event_text_byte = (spl_winit_fn_i64_2)spl_winit_load_sym(handle, "rt_winit_event_text_byte");
    out->event_mouse_button = (spl_winit_fn_i64_1)spl_winit_load_sym(handle, "rt_winit_event_mouse_button");
    out->event_mouse_pressed = (spl_winit_fn_i64_1)spl_winit_load_sym(handle, "rt_winit_event_mouse_pressed");
    out->event_mouse_x_milli = (spl_winit_fn_i64_1)spl_winit_load_sym(handle, "rt_winit_event_mouse_x_milli");
    out->event_mouse_y_milli = (spl_winit_fn_i64_1)spl_winit_load_sym(handle, "rt_winit_event_mouse_y_milli");
    out->event_wheel_x_milli = (spl_winit_fn_i64_1)spl_winit_load_sym(handle, "rt_winit_event_wheel_x_milli");
    out->event_wheel_y_milli = (spl_winit_fn_i64_1)spl_winit_load_sym(handle, "rt_winit_event_wheel_y_milli");
    out->event_free = (spl_winit_fn_bool_1)spl_winit_load_sym(handle, "rt_winit_event_free");

    /* Extended exports (resolved when present in spl_winit). */
    out->window_poll_event = (spl_winit_fn_i64_2)spl_winit_load_sym(handle, "rt_winit_window_poll_event");
    out->event_loop_window_count = (spl_winit_fn_i64_1)spl_winit_load_sym(handle, "rt_winit_event_loop_window_count");
    out->window_stage_clear = (spl_winit_fn_i64_4)spl_winit_load_sym(handle, "rt_winit_window_stage_clear");
    out->window_stage_blit_rect = (spl_winit_fn_i64_6)spl_winit_load_sym(handle, "rt_winit_window_stage_blit_rect");
    out->window_stage_fill_rect = (spl_winit_fn_i64_6)spl_winit_load_sym(handle, "rt_winit_window_stage_fill_rect");
    out->window_set_decorations = (spl_winit_fn_i64_2)spl_winit_load_sym(handle, "rt_winit_window_set_decorations");
    out->window_drag = (spl_winit_fn_i64_1)spl_winit_load_sym(handle, "rt_winit_window_drag");
    out->window_drag_resize = (spl_winit_fn_i64_2)spl_winit_load_sym(handle, "rt_winit_window_drag_resize");
    out->window_set_minimized = (spl_winit_fn_i64_2)spl_winit_load_sym(handle, "rt_winit_window_set_minimized");
    out->window_set_maximized = (spl_winit_fn_i64_2)spl_winit_load_sym(handle, "rt_winit_window_set_maximized");
    out->window_is_maximized = (spl_winit_fn_i64_1)spl_winit_load_sym(handle, "rt_winit_window_is_maximized");
    out->event_get_window_id = (spl_winit_fn_i64_1)spl_winit_load_sym(handle, "rt_winit_event_get_window_id");
    out->event_key_packed = (spl_winit_fn_i64_1)spl_winit_load_sym(handle, "rt_winit_event_key_packed");

    if (!out->event_loop_new || !out->event_loop_poll_events || !out->event_loop_wait_events ||
        !out->event_loop_free || !out->window_new || !out->window_staging_ptr ||
        !out->window_present_staged || !out->window_free || !out->window_position_x ||
        !out->window_position_y || !out->window_set_position || !out->window_set_fullscreen ||
        !out->window_is_fullscreen || !out->window_inner_width || !out->window_inner_height ||
        !out->window_surface_kind || !out->window_surface_display || !out->window_surface_window ||
        !out->window_scale_factor_milli || !out->event_get_type || !out->event_window_x ||
        !out->event_window_y || !out->event_key_scancode || !out->event_key_keycode ||
        !out->event_key_pressed || !out->event_key_shifted || !out->event_text_len ||
        !out->event_text_byte || !out->event_mouse_button || !out->event_mouse_pressed ||
        !out->event_mouse_x_milli || !out->event_mouse_y_milli || !out->event_wheel_x_milli ||
        !out->event_wheel_y_milli || !out->event_free) {
        memset(out, 0, sizeof(*out));
        return 0;
    }

    out->loaded = 1;
    return 1;
}

static int spl_winit_try_candidate(const char* path) {
    void* handle = spl_winit_open_candidate_file(path);
    if (!handle) return 0;
    if (spl_winit_populate_table(handle, &g_spl_winit_table)) {
        return 1;
    }
    spl_winit_close_lib(handle);
    return 0;
}

static void spl_winit_resolve_once(void) {
    /* Fail closed if Ed25519 signature admission is mandated in standalone C mode. */
    const char* req_sig = getenv("SIMPLE_SPL_WINIT_REQUIRE_SIGNATURE");
    const char* pubkey = getenv("SIMPLE_SPL_WINIT_ED25519_PUBKEY");
    if ((req_sig && strcmp(req_sig, "1") == 0) || (pubkey && pubkey[0] != '\0')) {
        return;
    }

    const char* override_path = getenv("SIMPLE_SPL_WINIT_PATH");
    if (override_path && override_path[0] != '\0') {
        /* Explicit override is authoritative: never silently fall back if it fails. */
        (void)spl_winit_try_candidate(override_path);
        return;
    }

    const char* project_root = getenv("SIMPLE_PROJECT_ROOT");
    if (project_root && project_root[0] != '\0') {
        static const char* const rel_exts[] = {
            "build/sffi/libspl_winit.dylib",
            "build/sffi/libspl_winit.so",
            "build/sffi/libspl_winit.dll",
            "build/sffi/spl_winit.dll",
            NULL
        };
        size_t root_len = strlen(project_root);
        if (root_len < 3900) {
            char buf[4096];
            for (size_t i = 0; rel_exts[i]; i++) {
                int n = snprintf(buf, sizeof(buf), "%s/%s", project_root, rel_exts[i]);
                if (n > 0 && (size_t)n < sizeof(buf) && spl_winit_try_candidate(buf)) {
                    return;
                }
            }
        }
    }

    static const char* const candidates[] = {
        "build/sffi/libspl_winit.dylib",
        "build/sffi/libspl_winit.so",
        "build/sffi/libspl_winit.dll",
        "build/sffi/spl_winit.dll",
        NULL
    };
    for (size_t i = 0; candidates[i]; i++) {
        if (spl_winit_try_candidate(candidates[i])) {
            return;
        }
    }
}

#if defined(_WIN32)
static BOOL CALLBACK spl_winit_init_once_win32(PINIT_ONCE once, PVOID param, PVOID* ctx) {
    (void)once;
    (void)param;
    (void)ctx;
    spl_winit_resolve_once();
    return TRUE;
}
#endif

static const spl_winit_dlopen_table* spl_winit_api(void) {
#if defined(_WIN32)
    InitOnceExecuteOnce(&g_spl_winit_once, spl_winit_init_once_win32, NULL, NULL);
#else
    pthread_once(&g_spl_winit_once, spl_winit_resolve_once);
#endif
    return g_spl_winit_table.loaded ? &g_spl_winit_table : NULL;
}

static char* spl_winit_dup_title_cstr(int64_t title_value) {
    if (title_value == 0) return NULL;
#if defined(SIMPLE_RUNTIME_WINIT_STANDALONE_CSTR)
    const char* raw = (const char*)(uintptr_t)title_value;
    size_t len = strlen(raw);
    char* copy = (char*)malloc(len + 1);
    if (!copy) return NULL;
    memcpy(copy, raw, len + 1);
    return copy;
#else
    const char* data = NULL;
    size_t len = 0;
    if (!rt_text_view_abi(title_value, &data, &len) || len == SIZE_MAX) {
        return NULL;
    }
    if (len > 0 && memchr(data, '\0', len) != NULL) {
        return NULL;
    }
    char* copy = (char*)malloc(len + 1);
    if (!copy) return NULL;
    if (len > 0) memcpy(copy, data, len);
    copy[len] = '\0';
    return copy;
#endif
}

int64_t rt_winit_event_loop_new(void) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->event_loop_new) ? api->event_loop_new() : 0;
}

int64_t rt_winit_event_loop_poll_events(int64_t el, int64_t max) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->event_loop_poll_events) ? api->event_loop_poll_events(el, max) : -1;
}

int64_t rt_winit_window_poll_event(int64_t win, int64_t max) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->window_poll_event) ? api->window_poll_event(win, max) : -1;
}

int64_t rt_winit_event_loop_wait_events(int64_t el, int64_t timeout_ms) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->event_loop_wait_events) ? api->event_loop_wait_events(el, timeout_ms) : -1;
}

int64_t rt_winit_event_loop_window_count(int64_t el) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->event_loop_window_count) ? api->event_loop_window_count(el) : -1;
}

bool rt_winit_event_loop_free(int64_t el) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->event_loop_free) ? api->event_loop_free(el) : false;
}

int64_t rt_winit_window_new(int64_t el, int64_t w, int64_t h, int64_t title) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    if (!api || !api->window_new) return 0;
    if (title == 0) {
        return api->window_new(el, w, h, 0);
    }
    char* title_cstr = spl_winit_dup_title_cstr(title);
    if (!title_cstr) return 0;
    int64_t wid = api->window_new(el, w, h, (int64_t)(uintptr_t)title_cstr);
    free(title_cstr);
    return wid;
}

int64_t rt_winit_window_staging_ptr(int64_t win, int64_t w, int64_t h) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->window_staging_ptr) ? api->window_staging_ptr(win, w, h) : 0;
}

int64_t rt_winit_window_stage_clear(int64_t win, int64_t w, int64_t h, int64_t color) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->window_stage_clear) ? api->window_stage_clear(win, w, h, color) : 0;
}

int64_t rt_winit_window_stage_blit_rect(int64_t window_id, int64_t dst_xy_packed,
                                        int64_t src_wh_packed, int64_t rect_xy_packed,
                                        int64_t rect_wh_packed, int64_t pixels_ptr) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->window_stage_blit_rect)
        ? api->window_stage_blit_rect(window_id, dst_xy_packed, src_wh_packed,
                                      rect_xy_packed, rect_wh_packed, pixels_ptr)
        : 0;
}

int64_t rt_winit_window_stage_fill_rect(int64_t win, int64_t x, int64_t y,
                                        int64_t w, int64_t h, int64_t color) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->window_stage_fill_rect)
        ? api->window_stage_fill_rect(win, x, y, w, h, color)
        : 0;
}

int64_t rt_winit_window_present_staged(int64_t win, int64_t w, int64_t h) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->window_present_staged) ? api->window_present_staged(win, w, h) : 0;
}

bool rt_winit_window_free(int64_t win) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->window_free) ? api->window_free(win) : false;
}

int64_t rt_winit_window_position_x(int64_t win) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->window_position_x) ? api->window_position_x(win) : INT64_MIN;
}

int64_t rt_winit_window_position_y(int64_t win) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->window_position_y) ? api->window_position_y(win) : INT64_MIN;
}

int64_t rt_winit_window_set_position(int64_t win, int64_t x, int64_t y) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->window_set_position) ? api->window_set_position(win, x, y) : 0;
}

bool rt_winit_window_set_fullscreen(int64_t win, bool on) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->window_set_fullscreen)
        ? (api->window_set_fullscreen(win, on ? 1 : 0) != 0)
        : false;
}

bool rt_winit_window_is_fullscreen(int64_t win) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->window_is_fullscreen) ? (api->window_is_fullscreen(win) != 0) : false;
}

int64_t rt_winit_window_set_decorations(int64_t window_id, int64_t decorated) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->window_set_decorations) ? api->window_set_decorations(window_id, decorated) : 0;
}

int64_t rt_winit_window_drag(int64_t window_id) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->window_drag) ? api->window_drag(window_id) : 0;
}

int64_t rt_winit_window_drag_resize(int64_t window_id, int64_t dir_code) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->window_drag_resize) ? api->window_drag_resize(window_id, dir_code) : 0;
}

int64_t rt_winit_window_set_minimized(int64_t window_id, int64_t minimized) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->window_set_minimized) ? api->window_set_minimized(window_id, minimized) : 0;
}

int64_t rt_winit_window_set_maximized(int64_t window_id, int64_t maximized) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->window_set_maximized) ? api->window_set_maximized(window_id, maximized) : 0;
}

int64_t rt_winit_window_is_maximized(int64_t window_id) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->window_is_maximized) ? api->window_is_maximized(window_id) : 0;
}

int64_t rt_winit_window_inner_width(int64_t win) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->window_inner_width) ? api->window_inner_width(win) : -1;
}

int64_t rt_winit_window_inner_height(int64_t win) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->window_inner_height) ? api->window_inner_height(win) : -1;
}

int64_t rt_winit_window_surface_kind(int64_t win) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->window_surface_kind) ? api->window_surface_kind(win) : 0;
}

int64_t rt_winit_window_surface_display(int64_t win) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->window_surface_display) ? api->window_surface_display(win) : 0;
}

int64_t rt_winit_window_surface_window(int64_t win) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->window_surface_window) ? api->window_surface_window(win) : 0;
}

int64_t rt_winit_window_scale_factor_milli(int64_t win) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->window_scale_factor_milli) ? api->window_scale_factor_milli(win) : -1;
}

int64_t rt_winit_event_get_type(int64_t ev) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->event_get_type) ? api->event_get_type(ev) : -1;
}

int64_t rt_winit_event_get_window_id(int64_t ev) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->event_get_window_id) ? api->event_get_window_id(ev) : 0;
}

int64_t rt_winit_event_window_x(int64_t ev) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->event_window_x) ? api->event_window_x(ev) : INT64_MIN;
}

int64_t rt_winit_event_window_y(int64_t ev) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->event_window_y) ? api->event_window_y(ev) : INT64_MIN;
}

int64_t rt_winit_event_key_scancode(int64_t ev) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->event_key_scancode) ? api->event_key_scancode(ev) : -1;
}

int64_t rt_winit_event_key_keycode(int64_t ev) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->event_key_keycode) ? api->event_key_keycode(ev) : -1;
}

int64_t rt_winit_event_key_pressed(int64_t ev) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->event_key_pressed) ? api->event_key_pressed(ev) : -1;
}

int64_t rt_winit_event_key_packed(int64_t ev) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->event_key_packed) ? api->event_key_packed(ev) : -1;
}

int64_t rt_winit_event_key_shifted(int64_t ev) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->event_key_shifted) ? api->event_key_shifted(ev) : -1;
}

int64_t rt_winit_event_text_len(int64_t ev) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->event_text_len) ? api->event_text_len(ev) : -1;
}

int64_t rt_winit_event_text_byte(int64_t ev, int64_t index) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->event_text_byte) ? api->event_text_byte(ev, index) : -1;
}

int64_t rt_winit_event_mouse_button(int64_t ev) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->event_mouse_button) ? api->event_mouse_button(ev) : -1;
}

int64_t rt_winit_event_mouse_pressed(int64_t ev) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->event_mouse_pressed) ? api->event_mouse_pressed(ev) : -1;
}

int64_t rt_winit_event_mouse_x_milli(int64_t ev) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->event_mouse_x_milli) ? api->event_mouse_x_milli(ev) : INT64_MIN;
}

int64_t rt_winit_event_mouse_y_milli(int64_t ev) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->event_mouse_y_milli) ? api->event_mouse_y_milli(ev) : INT64_MIN;
}

int64_t rt_winit_event_wheel_x_milli(int64_t ev) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->event_wheel_x_milli) ? api->event_wheel_x_milli(ev) : INT64_MIN;
}

int64_t rt_winit_event_wheel_y_milli(int64_t ev) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->event_wheel_y_milli) ? api->event_wheel_y_milli(ev) : INT64_MIN;
}

bool rt_winit_event_free(int64_t ev) {
    const spl_winit_dlopen_table* api = spl_winit_api();
    return (api && api->event_free) ? api->event_free(ev) : false;
}

#endif /* SIMPLE_RUNTIME_WINIT_DLOPEN_H */
