/* Out of memory must stop the process with one message, never return.
 *
 * This file includes the real runtime_native.c, so every function under test is
 * the shipped one. malloc/calloc/realloc are interposed process-wide: from the
 * n-th call after arming EVERY allocation fails. For each case n runs 1, 2, 3...
 * in a forked child until the operation completes without reaching the n-th
 * call. A child whose allocation failed must exit 1 with a
 * `panic: out of memory: <what>: <n> bytes` line and must not have called the
 * allocator again on the way out.
 *
 * usage: runtime_oom_stop_test            run all cases
 *        runtime_oom_stop_test bench      push / array-creation timing
 */
#include "../../../src/runtime/runtime_native.c"
#include <sys/wait.h>

extern void* __libc_malloc(size_t);
extern void* __libc_calloc(size_t, size_t);
extern void* __libc_realloc(void*, size_t);

static volatile int64_t oom_countdown = -1; /* < 0: not armed */
static volatile int oom_tripped;
/* File reads may lose an allocation and still be right: stdio reads unbuffered
 * when its own buffer fails, read-to-end retries with a smaller block. They
 * must stop or return the whole content. Set too where several threads run out. */
static volatile int may_recover;

/* Only the n-th call fails: a large block does not fit, small ones still do. */
static volatile int fail_once;

static int oom_should_fail(void) {
    if (oom_tripped && fail_once) return 0;
    if (oom_tripped) { if (!may_recover) _exit(66); errno = ENOMEM; return 1; }
    if (oom_countdown < 0) return 0;
    if (--oom_countdown > 0) return 0;
    oom_tripped = 1;
    errno = ENOMEM;
    return 1;
}
void* malloc(size_t n) { return oom_should_fail() ? NULL : __libc_malloc(n); }
void* calloc(size_t n, size_t s) { return oom_should_fail() ? NULL : __libc_calloc(n, s); }
void* realloc(void* p, size_t n) { return oom_should_fail() ? NULL : __libc_realloc(p, n); }

static void oom_arm(int64_t nth) { oom_countdown = nth; }

/* ---- shared inputs, built before arming ---- */
static int64_t t_long, t_abc, t_comma, t_csv, t_words, d_full, fn_id, fn_true;
static SplArray *a_tagged, *a_bytes, *a_f64, *a_u64;
static int64_t builder, channel_full, file_fd;
static char file_path[64];

static int64_t text_of(const char* s) { return rt_string_new((const uint8_t*)s, strlen(s)); }
static int64_t heap(SplArray* a) { return (int64_t)(uintptr_t)a; }
static int64_t cb_identity(int64_t self, int64_t x) { (void)self; return x; }
static int64_t cb_true(int64_t self, int64_t x) { (void)self; (void)x; return rt_value_bool(1); }

static void fill_to_capacity(SplArray* a, int64_t v) {
    RtCoreArray* c = rt_core_array_ptr(a);
    while (c->len < c->cap) rt_array_push(a, v);
}

static void setup(void) {
    char big[5001];
    memset(big, 'a', 5000);
    big[5000] = 0;
    t_long = text_of(big);
    t_abc = text_of("abc");
    t_comma = text_of(",");
    t_csv = text_of("a,b,c,d,e,f,g,h,i,j");
    a_tagged = rt_array_new(8); fill_to_capacity(a_tagged, rt_value_int(7));
    a_bytes = rt_byte_array_new(8); fill_to_capacity(a_bytes, rt_value_int(7));
    a_f64 = rt_array_new_with_cap_f64(8);
    while (rt_core_array_ptr(a_f64)->len < 8) rt_typed_f64_push(a_f64, 1.5);
    a_u64 = rt_array_new_with_cap_u64(8);
    while (rt_core_array_ptr(a_u64)->len < 8) rt_typed_words_u64_push(a_u64, 9);
    t_words = rt_string_split(t_csv, t_comma);
    d_full = rt_dict_new(0);
    for (int i = 0; i < 5; i++) rt_dict_set(d_full, rt_value_int(i), rt_value_int(i));
    fn_id = rt_closure_new((int64_t)(intptr_t)cb_identity, 0);
    fn_true = rt_closure_new((int64_t)(intptr_t)cb_true, 0);
    builder = rt_string_builder_new();
    channel_full = rt_channel_new();
    for (int i = 0; i < RT_CHAN_QSIZE; i++) rt_channel_send(channel_full, i);
    snprintf(file_path, sizeof(file_path), "/tmp/rt_oom_stop_%d", (int)getpid());
    FILE* f = fopen(file_path, "wb");
    for (int i = 0; i < 300; i++) fprintf(f, "%049d\n", i);
    fclose(f);
    file_fd = open(file_path, O_RDONLY);
}

/* ---- cases: return 1 when the full, correct result came back ---- */
#define CASE(name, expr) static int case_##name(void) { return (expr); }
#define LEN(a) rt_array_len((SplArray*)(uintptr_t)(a))
#define TLEN(t) rt_string_len(t)

CASE(array_new, rt_core_array_ptr(rt_array_new(100)) != NULL)
CASE(array_with_cap_u64, rt_core_array_ptr(rt_array_new_with_cap_u64(100)) != NULL)
CASE(array_with_cap_f64, rt_core_array_ptr(rt_array_new_with_cap_f64(100)) != NULL)
CASE(array_uninit, LEN(rt_array_new_uninit(100)) == 100)
CASE(array_repeat, LEN(rt_array_repeat(rt_value_int(0), 100)) == 100)
CASE(array_i64_alloc, LEN(rt_i64_array_alloc(100)) == 100)
CASE(array_f64_alloc, LEN(rt_f64_array_alloc(100)) == 100)
CASE(byte_array_len, LEN(rt_byte_array_new_len(100)) == 100)
CASE(bytes_alloc, LEN(rt_bytes_alloc(100)) == 100)
CASE(tuple_new, rt_tuple_len(rt_tuple_new(3)) == 3)
static int case_push(void) { rt_array_push(a_tagged, rt_value_int(1)); return LEN(a_tagged) == 9; }
static int case_push_bytes(void) { rt_array_push(a_bytes, rt_value_int(1)); return LEN(a_bytes) == 9; }
static int case_push_u8(void) { rt_typed_bytes_u8_push(a_bytes, 1); return LEN(a_bytes) == 9; }
static int case_push_u32(void) { rt_typed_words_u32_push(a_tagged, 1); return LEN(a_tagged) == 9; }
static int case_push_i64(void) { rt_typed_words_i64_push(a_tagged, 1); return LEN(a_tagged) == 9; }
static int case_push_u64(void) { rt_typed_words_u64_push(a_u64, 1); return LEN(a_u64) == 9; }
static int case_push_f64(void) { rt_typed_f64_push(a_f64, 1.0); return LEN(a_f64) == 9; }
static int case_insert(void) { rt_array_insert(heap(a_tagged), 0, rt_value_int(1)); return LEN(a_tagged) == 9; }
static int case_extend(void) { rt_array_extend_i64(heap(a_tagged), heap(a_tagged), 8); return LEN(a_tagged) == 16; }
static int case_reserve(void) { return rt_array_reserve(a_tagged, 100) == 1; }
CASE(concat, LEN(rt_array_concat(a_tagged, a_tagged)) == 16)
CASE(concat_bytes, LEN(rt_array_concat(a_bytes, a_bytes)) == 16)
CASE(copy, LEN(rt_array_copy(a_tagged)) == 8)
CASE(copy_f64, LEN(rt_array_copy(a_f64)) == 8)
CASE(slice, LEN(rt_slice(heap(a_tagged), 1, 6, 1)) == 5)
CASE(slice_bytes, LEN(rt_slice(heap(a_bytes), 1, 6, 1)) == 5)
CASE(take, LEN(rt_array_take(heap(a_tagged), 5)) == 5)
CASE(map, LEN(rt_array_map(a_tagged, fn_id)) == 8)
CASE(filter, LEN(rt_array_filter(a_tagged, fn_true)) == 8)
CASE(enumerate, LEN(rt_array_enumerate(heap(a_tagged))) == 8)
CASE(sorted, LEN(rt_array_sorted(heap(a_tagged))) == 8)
CASE(range, LEN(rt_range(0, 50)) == 50)
CASE(text_new, TLEN(rt_string_new((const uint8_t*)"abcdef", 6)) == 6)
CASE(text_concat, TLEN(rt_string_concat(t_long, t_abc)) == 5003)
CASE(text_slice, TLEN(rt_slice(t_long, 10, 4000, 1)) == 3990)
CASE(text_split, LEN(rt_string_split(t_csv, t_comma)) == 10)
CASE(text_join, TLEN(rt_string_join(t_words, t_comma)) == 19)
CASE(text_repeat, TLEN(rt_string_repeat(t_abc, 100)) == 300)
CASE(text_replace, TLEN(rt_string_replace(t_csv, t_comma, t_abc)) == 37)
CASE(text_replace_first, TLEN(rt_string_replace_first(t_csv, t_comma, t_abc)) == 21)
CASE(text_upper, TLEN(rt_string_to_upper(t_long)) == 5000)
CASE(text_capitalize, rt_string_byte_at(rt_string_capitalize(t_long), 0) == 'A')
CASE(text_swapcase, rt_string_byte_at(rt_string_swapcase(t_long), 0) == 'A')
CASE(text_title, rt_string_byte_at(rt_string_title(t_long), 0) == 'A')
CASE(text_pad_left, TLEN(rt_string_pad_left(t_abc, 100, rt_core_nil())) == 100)
CASE(text_pad_right, TLEN(rt_string_pad_right(t_abc, 100, rt_core_nil())) == 100)
CASE(text_center, TLEN(rt_string_center(t_abc, 100, rt_core_nil())) == 100)
CASE(text_zfill, TLEN(rt_string_zfill(t_abc, 100)) == 100)
CASE(text_reverse, rt_string_byte_at(rt_reverse(t_abc), 0) == 'c')
CASE(text_sorted, TLEN(rt_string_sorted(t_csv)) == 19)
CASE(text_chars, LEN(rt_string_chars(t_abc)) == 3)
CASE(text_bytes, LEN(rt_string_bytes(t_abc)) == 3)
CASE(text_to_bytes, LEN(rt_text_to_bytes(t_long)) == 5000)
CASE(bytes_to_text, TLEN(rt_bytes_to_text(heap(a_tagged))) == 8)
CASE(array_to_text, TLEN(rt_array_join_any(heap(a_bytes), t_comma)) == 15)
static int case_builder_new(void) { return rt_string_builder_new() != 0; }
static int case_builder_push(void) { rt_string_builder_push(builder, t_long); return rt_string_builder_len(builder) == 5000; }
CASE(dict_new, rt_dict_len(rt_dict_new(0)) == 0 && rt_core_as_dict(rt_dict_new(100)) != NULL)
static int case_dict_grow(void) {
    for (int i = 5; i < 100; i++) rt_dict_set(d_full, rt_value_int(i), rt_value_int(i));
    return rt_dict_len(d_full) == 100;
}
CASE(dict_keys, LEN(rt_dict_keys(d_full)) == 5)
CASE(dict_entries, LEN(rt_dict_entries(d_full)) == 5 && rt_tuple_len(rt_array_get((SplArray*)(uintptr_t)rt_dict_entries(d_full), 0)) == 2)
CASE(dict_copy, rt_dict_len(rt_dict_copy(d_full)) == 5)
CASE(closure, rt_closure_func_ptr(rt_closure_new((int64_t)(intptr_t)cb_true, 3)) != 0)
CASE(enum_payload, rt_enum_new(77, 1, t_abc) != rt_core_nil())
CASE(enum_unit, rt_enum_new(77, 2, rt_core_nil()) != rt_core_nil())
CASE(box_int, rt_value_as_int(rt_value_int(INT64_MAX)) == INT64_MAX)
CASE(box_u64, (uint64_t)rt_value_as_u64(rt_value_u64(-1)) == UINT64_MAX)
static int case_box_float(void) { /* enough to leave the slab the setup touched */
    for (int i = 0; i < 5000; i++) {
        double v = i + 0.1;
        if (rt_core_as_float(rt_value_float(v)) != v) return 0;
    }
    return 1;
}
CASE(mutex, rt_mutex_new(0) != rt_core_nil())
CASE(rwlock, rt_rwlock_new(0) != rt_core_nil())
CASE(atomic_int, rt_atomic_int_new(0) != 0)
CASE(atomic_bool, rt_atomic_bool_new(false) != 0)
CASE(channel_new, rt_channel_new() >= 0)
CASE(channel_grow, rt_channel_send(channel_full, 1) == 1)
CASE(raw_alloc, rt_alloc(24) != NULL)
CASE(raw_alloc_ptrmap, rt_alloc_ptrmap(24, 1) != NULL)
CASE(struct_alloc, rt_struct_alloc(24) != NULL)
CASE(struct_alloc_typed, rt_struct_alloc_typed(24, 5) != NULL)
CASE(raw_realloc, rt_realloc(NULL, 24) != NULL)
static void* realloc_input;
CASE(raw_realloc_grow, rt_realloc(realloc_input, 4000) != NULL)
CASE(file_text, TLEN(rt_file_read_text((const uint8_t*)file_path, strlen(file_path))) == 15000)
CASE(file_bytes, LEN(rt_file_read_bytes((const uint8_t*)file_path, strlen(file_path))) == 15000)
CASE(file_lines, LEN(rt_file_read_lines((const uint8_t*)file_path, strlen(file_path))) >= 300)
CASE(fd_all, LEN(rt_io_file_read_all(file_fd)) == 15000)
CASE(fd_read, LEN(rt_io_file_read(file_fd, 9000)) == 9000)
CASE(fd_line, TLEN(rt_io_file_read_line(file_fd)) >= 4)
static int case_recv_buffer(void) { RtCoreArray* c = NULL; return rt_io_recv_buffer_new(8192, &c) != NULL && c; }
static int case_scoped_objects(void) {
    if (!rt_transient_array_scope_begin()) return 0;
    for (int i = 0; i < 600; i++) if (!rt_core_array_ptr(rt_array_new(4))) return 0;
    return 1;
}

/* runtime_db.c, linked from its own object */
int64_t rt_db_table_create(const uint8_t* name, int64_t len, int64_t cols, int64_t pk);
int64_t rt_db_put(int64_t table, const uint8_t* pk, int64_t len, int64_t cols);
void rt_db_put_value_text(int64_t table, int64_t row, int64_t col, const uint8_t* text, int64_t len);
static int case_db_table(void) {
    int64_t table = rt_db_table_create((const uint8_t*)"t", 1, 3, 0);
    if (table < 0) return 0;
    for (int64_t i = 0; i < 200; i++) { /* rows and key index grow */
        char pk[8]; int len = snprintf(pk, sizeof pk, "k%d", (int)i);
        if (rt_db_put(table, (const uint8_t*)pk, len, 3) != i) return 0;
        rt_db_put_value_text(table, i, 1, (const uint8_t*)"value", 5);
    }
    return 1;
}

typedef struct { const char* name; int (*run)(void); } OomCase;
/* 20000 bytes come back whole, or the run is reported as failed. */
static int case_run_output(void) {
    SplArray* args = rt_array_new(2);
    rt_array_push(args, text_of("-c"));
    rt_array_push(args, text_of("yes aaaaaaaaa | head -c 20000"));
    SplArray* r = rt_process_run_array("sh", 2, args);
    return rt_value_as_int(rt_array_get(r, 2)) != 0 || rt_string_len(rt_array_get(r, 0)) == 20000;
}
#define C(n) { #n, case_##n }
static const OomCase cases[] = {
    C(array_new), C(array_with_cap_u64), C(array_with_cap_f64), C(array_uninit), C(array_repeat),
    C(array_i64_alloc), C(array_f64_alloc), C(byte_array_len), C(bytes_alloc), C(tuple_new),
    C(push), C(push_bytes), C(push_u8), C(push_u32), C(push_i64), C(push_u64), C(push_f64),
    C(insert), C(extend), C(reserve), C(concat), C(concat_bytes), C(copy), C(copy_f64),
    C(slice), C(slice_bytes), C(take), C(map), C(filter), C(enumerate), C(sorted), C(range),
    C(text_new), C(text_concat), C(text_slice), C(text_split), C(text_join), C(text_repeat),
    C(text_replace), C(text_replace_first), C(text_upper), C(text_capitalize), C(text_swapcase),
    C(text_title), C(text_pad_left), C(text_pad_right), C(text_center), C(text_zfill),
    C(text_reverse), C(text_sorted), C(text_chars), C(text_bytes), C(text_to_bytes),
    C(bytes_to_text), C(array_to_text), C(builder_new), C(builder_push),
    C(run_output), C(dict_new), C(dict_grow), C(dict_keys), C(dict_entries), C(dict_copy),
    C(closure), C(enum_payload), C(enum_unit), C(box_int), C(box_u64), C(box_float),
    C(mutex), C(rwlock), C(atomic_int), C(atomic_bool), C(channel_new), C(channel_grow),
    C(raw_alloc), C(raw_alloc_ptrmap), C(struct_alloc), C(struct_alloc_typed),
    C(raw_realloc), C(raw_realloc_grow),
    C(file_text), C(file_bytes), C(file_lines), C(fd_all), C(fd_read), C(fd_line),
    C(recv_buffer), C(scoped_objects), C(db_table),
};

/* ---- sizes no allocator can serve: always the same stop, no failure injected ---- */
static int huge_array(void) { return rt_array_new(INT64_MAX / 2) == NULL; }
static int huge_array_max(void) { return rt_array_new(INT64_MAX) == NULL; }
static int huge_repeat(void) { return rt_array_repeat(0, INT64_MAX / 8 + 2) == NULL; }
static int huge_bytes(void) { return rt_byte_array_new(UINT64_MAX) == NULL; }
static int huge_reserve(void) { rt_array_reserve(a_tagged, INT64_MAX); return 1; }
static int huge_alloc(void) { return rt_alloc(INT64_MAX) == NULL; }
static int negative_alloc(void) { return rt_alloc(-8) == NULL; }
static int negative_struct(void) { return rt_struct_alloc(-8) == NULL; }
static int negative_realloc(void) { return rt_realloc(NULL, -8) == NULL; }
static int negative_bytes(void) { return rt_bytes_alloc(-1) == NULL; }
static int huge_text_repeat(void) { return rt_string_repeat(t_long, INT64_MAX / 2) == rt_core_nil(); }
static int huge_closure(void) { return rt_closure_new(1, INT64_MAX / 4) == rt_core_nil(); }
#define H(n) { #n, n }
static const OomCase huge_cases[] = {
    H(huge_array), H(huge_array_max), H(huge_repeat), H(huge_bytes), H(huge_reserve), H(huge_alloc),
    H(negative_alloc), H(negative_struct), H(negative_realloc), H(negative_bytes),
    H(huge_text_repeat), H(huge_closure),
};

/* ---- the stop itself: other threads, buffered output, a panic without memory ---- */
static pthread_barrier_t stop_gate;
static void* out_of_memory_thread(void* arg) {
    (void)arg;
    pthread_barrier_wait(&stop_gate);
    rt_alloc(100);
    return NULL;
}
static void* out_of_memory_later(void* arg) { usleep(200000); oom_arm(1); return rt_alloc((int64_t)(intptr_t)arg); }
static int start_threads(int n, void* (*run)(void*)) {
    pthread_t t[16];
    for (int i = 0; i < n; i++) if (pthread_create(&t[i], NULL, run, (void*)100)) return 0;
    return 1;
}
/* The main thread is blocked in a stdio read and holds the stdin lock. */
static int stop_main_reads_stdin(void) {
    int in[2];
    if (pipe(in) || dup2(in[0], 0) < 0 || !start_threads(1, out_of_memory_later)) return 0;
    rt_readline();
    return 0;
}
static int stop_16_threads(void) {
    pthread_barrier_init(&stop_gate, NULL, 17);
    if (!start_threads(16, out_of_memory_thread)) return 0;
    oom_arm(1);
    pthread_barrier_wait(&stop_gate);
    sleep(10);
    return 0;
}
/* Text already printed but still buffered (stdout is the captured pipe). */
static int stop_keeps_stdout(void) {
    dup2(2, 1);
    fputs("printed before\n", stdout);
    oom_arm(1);
    rt_alloc(100);
    return 0;
}
/* A panic whose own message is built while no memory is left. */
static int stop_inside_panic(void) { oom_arm(1); panic(t_abc); return 0; }
static int stop_inside_panic_text(void) { oom_arm(1); panic(rt_string_concat(t_abc, t_long)); return 0; }
static int stop_after_log(void) { oom_arm(1); rt_println("log"); rt_eprintln("log"); rt_alloc(100); return 0; }
static const OomCase stop_cases[] = {
    H(stop_main_reads_stdin), H(stop_16_threads), H(stop_keeps_stdout), H(stop_inside_panic),
    H(stop_inside_panic_text), H(stop_after_log),
};
static const char* expected_message = "panic: out of memory: ";

/* 0 = stopped with the message, 1 = completed untripped, 2 = wrong,
 * 3 = memory ran out and the result was still right (may_recover) */
static int run_child(const OomCase* c, int64_t nth, char* why, size_t why_cap) {
    int fds[2];
    if (pipe(fds) != 0) return 2;
    fflush(stdout); /* the child exits through exit(1) and would print it again */
    pid_t pid = fork();
    if (pid == 0) {
        dup2(fds[1], 2);
        close(fds[0]);
        close(fds[1]);
        alarm(20);
        may_recover = strncmp(c->name, "file_", 5) == 0 || strncmp(c->name, "stop_", 5) == 0 || strcmp(c->name, "fd_all") == 0 ||
                      strcmp(c->name, "run_output") == 0;
        fail_once = strcmp(c->name, "run_output") == 0;
        lseek((int)file_fd, 0, SEEK_SET);
        if (nth > 0) oom_arm(nth);
        int ok = c->run();
        if (oom_tripped && !(may_recover && ok)) _exit(65);      /* memory ran out and the call returned */
        _exit(!ok ? 67 : oom_tripped ? 68 : 64);
    }
    close(fds[1]);
    char out[4096];
    size_t n = 0;
    for (;;) {
        ssize_t r = read(fds[0], out + n, sizeof(out) - 1 - n);
        if (r <= 0 || n + (size_t)r >= sizeof(out) - 1) break;
        n += (size_t)r;
    }
    out[n] = 0;
    close(fds[0]);
    int st = 0;
    waitpid(pid, &st, 0);
    if (WIFSIGNALED(st)) { snprintf(why, why_cap, "killed by signal %d", WTERMSIG(st)); return 2; }
    int rc = WEXITSTATUS(st);
    if (rc == 64) return 1;
    if (rc == 68) return 3;
    if (rc == 65) { snprintf(why, why_cap, "memory ran out and the call returned"); return 2; }
    if (rc == 66) { snprintf(why, why_cap, "allocated again after the failure"); return 2; }
    if (rc == 67) { snprintf(why, why_cap, "wrong result without a failure"); return 2; }
    const char* at = strstr(out, expected_message);
    if (c->run == stop_keeps_stdout && !strstr(out, "printed before\n")) at = NULL;
    if (rc != 1 || !at || !strstr(at, "\n") || (strstr(at, "out of memory") && !strstr(at, " bytes\n"))) {
        snprintf(why, why_cap, "exit %d, stderr: %.120s", rc, out);
        return 2;
    }
    return 0;
}

static double now_s(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec + (double)t.tv_nsec / 1e9;
}

static int bench(void) {
    double t0 = now_s();
    for (int r = 0; r < 40; r++) {
        SplArray* a = rt_array_new(0);
        for (int64_t i = 0; i < 1000000; i++) rt_array_push(a, i << 3);
        rt_array_free(a);
    }
    double t1 = now_s();
    for (int r = 0; r < 40; r++) {
        SplArray* a = rt_byte_array_new(0);
        for (int64_t i = 0; i < 1000000; i++) rt_typed_bytes_u8_push(a, i);
        rt_array_free(a);
    }
    double t2 = now_s();
    for (int i = 0; i < 5000000; i++) rt_array_free(rt_array_new(8));
    double t3 = now_s();
    for (int i = 0; i < 5000000; i++) rt_free(rt_alloc(24));
    double t4 = now_s();
    printf("push=%.4f push_u8=%.4f new=%.4f alloc=%.4f\n", t1 - t0, t2 - t1, t3 - t2, t4 - t3);
    return 0;
}

int main(int argc, char** argv) {
    if (argc > 1 && strcmp(argv[1], "bench") == 0) return bench();
    setup();
    realloc_input = rt_alloc(16);
    int bad = 0, stops = 0;
    size_t count = sizeof(cases) / sizeof(cases[0]);
    for (size_t i = 0; i < count; i++) {
        char why[256];
        int stopped = 0;
        for (int64_t nth = 1;; nth++) {
            int r = run_child(&cases[i], nth, why, sizeof(why));
            if (r == 1) break;
            if (r == 2 || nth > 3000) {
                printf("FAIL %s, allocation %lld: %s\n", cases[i].name, (long long)nth, r == 2 ? why : "never completed");
                bad++;
                break;
            }
            if (r == 0) stopped++;
        }
        stops += stopped;
        if (stopped == 0 && bad == 0) printf("note %s made no allocation\n", cases[i].name);
    }
    size_t huge = sizeof(huge_cases) / sizeof(huge_cases[0]);
    for (size_t i = 0; i < huge; i++) {
        char why[256];
        int r = run_child(&huge_cases[i], 0, why, sizeof(why));
        if (r == 0) { stops++; continue; }
        printf("FAIL %s: %s\n", huge_cases[i].name, r == 1 ? "returned" : why);
        bad++;
    }
    size_t stop = sizeof(stop_cases) / sizeof(stop_cases[0]);
    for (size_t i = 0; i < stop; i++) {
        char why[256];
        expected_message = stop_cases[i].run == stop_inside_panic ? "panic: " : "panic: out of memory: ";
        int r = run_child(&stop_cases[i], 0, why, sizeof(why));
        if (r == 0) { stops++; continue; }
        printf("FAIL %s: %s\n", stop_cases[i].name, r == 1 ? "returned" : why);
        bad++;
    }
    unlink(file_path);
    printf("%s - %d of %zu cases failed, %d stops checked\n", bad ? "FAIL" : "PASS", bad, count + huge + stop, stops);
    return bad ? 1 : 0;
}
