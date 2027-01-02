/*
 * Simple Bootstrap Runtime Library
 *
 * Provides the core data types and operations needed by the bootstrap compiler:
 * - Tagged values (SplValue): nil, bool, i64, f64, text, array, dict
 * - String operations with interning-friendly hashing
 * - Dynamic arrays (heterogeneous via SplValue, or typed i64/text)
 * - Hash-table dictionaries (open addressing, text keys)
 * - File I/O and formatting
 *
 * Design: All functions use spl_ prefix. Values are passed by pointer
 * or as opaque i64 handles. The bootstrap compiler emits C code that
 * calls these functions directly.
 */

#ifndef SPL_RUNTIME_H
#define SPL_RUNTIME_H

#ifdef __cplusplus
extern "C" {
#endif

#include <stdint.h>
#ifndef SIMPLE_ABI_VERSION
#define SIMPLE_ABI_VERSION 0
#endif
#ifndef SIMPLE_ABI_VERSION_DEFERRED
#define SIMPLE_ABI_VERSION_DEFERRED (SIMPLE_ABI_VERSION == 0)
#endif
#if SIMPLE_ABI_VERSION_DEFERRED && SIMPLE_ABI_VERSION != 0
#error "deferred SIMPLE_ABI_VERSION must be zero"
#endif
#if !SIMPLE_ABI_VERSION_DEFERRED && SIMPLE_ABI_VERSION <= 0
#error "selected SIMPLE_ABI_VERSION must be positive"
#endif
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdbool.h>

/* Include threading library */
#include "runtime_thread.h"

/* Include memory tracking */
#include "runtime_memtrack.h"

/* Include fork-without-exec support */
#include "runtime_fork.h"

/* Session-owned process trees (spawn/kill_tree, pdeathsig, birth identity) */
#include "runtime_process_tree.h"

/* ===== Runtime Configuration ===== */

void rt_set_macro_trace(bool enabled);
bool rt_is_macro_trace_enabled(void);
void rt_set_debug_mode(bool enabled);

/* Fail-closed host capability probes used by compiler SIMD dispatch. */
int64_t rt_getauxval(int64_t key);
bool rt_is_darwin_arm64(void);
int32_t rt_sysctlbyname_i32(int64_t name);
int32_t rt_riscv_read_vlenb(void);
int32_t rt_sve_read_vl_bytes(void);
bool rt_riscv_has_v_ext(void);
int64_t rt_riscv_hwprobe(int64_t key);
int32_t rt_cuda_sm_version(int32_t device);

bool rt_is_debug_mode_enabled(void);
bool rt_is_interpreter_runtime(void);
bool rt_is_jit_runtime(void);

/* Optional selected physical device controls v1. Bit 0 is FP32 RTE.
 * Bit 1 is FP32 signed-zero, infinity and NaN preservation.
 * Zero denotes unavailable or no reported capability. */
int64_t rt_vulkan_selected_device_index(void);
int64_t rt_vulkan_selected_device_core_api_versions_v1(int64_t expected_token);
int64_t rt_vulkan_selected_device_compute_queue_v1(int64_t expected_token);
int64_t rt_vulkan_selected_device_compute_limits_v1(int64_t expected_token, int64_t selector);
int64_t rt_vulkan_selected_device_resource_bounds_v1(int64_t expected_token, int64_t selector);
int64_t rt_vulkan_async_session_static_origin_v1(int64_t session, int64_t expected_device_token);
int64_t rt_vulkan_selected_device_fp32_controls_v1(int64_t expected_token);

/* Runtime-owned gate for Simple's Vulkan dependency quarantine. */
int64_t rt_vulkan_dependency_quarantine_lock(void);
int64_t rt_vulkan_dependency_quarantine_unlock(void);

/* Optional Vulkan async-session extension revision 1; provider core ABI v1
 * does not require these symbols. Snapshot words are documented in
 * doc/07_guide/platform/ffi/vulkan_async_session.md. */
int64_t rt_vulkan_async_session_supported(void);
int64_t rt_vulkan_async_session_create(int64_t capacity);
int64_t rt_vulkan_async_session_create_with_wait(int64_t capacity, int64_t timeout_ns);
int64_t rt_vulkan_async_session_acquire(int64_t session);
int64_t rt_vulkan_async_session_command(int64_t session, int64_t token);
int64_t rt_vulkan_async_session_submit(int64_t session, int64_t token);
int64_t rt_vulkan_async_session_poll(int64_t session, int64_t token);
int64_t rt_vulkan_async_session_retire(int64_t session, int64_t token);
int64_t rt_vulkan_async_session_receipt(int64_t session, int64_t sequence);
int64_t rt_vulkan_async_session_cancel(int64_t session);
int64_t rt_vulkan_async_session_close(int64_t session);
int64_t rt_vulkan_async_session_capacity(int64_t session);
int64_t rt_vulkan_async_session_in_flight(int64_t session);
int64_t rt_vulkan_async_session_published_sequence(int64_t session);
int64_t rt_vulkan_async_session_recover(int64_t session);
int64_t rt_vulkan_async_session_abandon_device(int64_t session);
int64_t rt_vulkan_async_session_snapshot(int64_t session);
int64_t rt_vulkan_async_session_snapshot_word(int64_t session, int64_t snapshot, int64_t index);

/* ===== Tagged Value System ===== */

typedef enum {
    SPL_NIL = 0,
    SPL_BOOL,
    SPL_INT,
    SPL_FLOAT,
    SPL_STRING,
    SPL_ARRAY,
    SPL_DICT
} SplTag;

/* Forward declarations */
typedef struct SplArray SplArray;
typedef struct SplDict SplDict;

typedef struct SplValue {
    SplTag tag;
    union {
        int64_t as_bool;    /* 0 or 1 */
        int64_t as_int;
        double  as_float;
        char*   as_str;     /* owned, heap-allocated, null-terminated */
        SplArray* as_array;
        SplDict*  as_dict;
    };
} SplValue;

/* ===== Value Constructors ===== */

SplValue spl_nil(void);
SplValue spl_bool(int64_t b);
SplValue spl_int(int64_t n);
SplValue spl_float(double f);
SplValue spl_str(const char* s);       /* copies the string */
SplValue spl_str_own(char* s);         /* takes ownership (no copy) */
SplValue spl_array_val(SplArray* a);
SplValue spl_dict_val(SplDict* d);

/* ===== Value Accessors (unchecked — caller must verify tag) ===== */

int64_t  spl_as_bool(SplValue v);
int64_t  spl_as_int(SplValue v);
double   spl_as_float(SplValue v);
const char* spl_as_str(SplValue v);
SplArray*   spl_as_array(SplValue v);
SplDict*    spl_as_dict(SplValue v);

/* ===== Value Operations ===== */

int      spl_is_truthy(SplValue v);
int      spl_eq(SplValue a, SplValue b);
SplValue spl_to_string(SplValue v);     /* convert any value to text */
void     spl_free_value(SplValue v);    /* deep free */

/* ===== String Operations ===== */

char*    spl_str_new(const char* s);             /* strdup wrapper */
char*    spl_str_concat(const char* a, const char* b);
char*    spl_str_append(char* dest, const char* suffix); /* in-place realloc append */
int64_t  spl_str_len(const char* s);
int      spl_str_eq(const char* a, const char* b);
int      spl_str_cmp(const char* a, const char* b);  /* strcmp wrapper */
char*    spl_str_slice(const char* s, int64_t start, int64_t end);
char*    spl_str_index_char(const char* s, int64_t idx); /* single char as string */
uint64_t spl_str_hash(const char* s);            /* FNV-1a hash */
int      spl_str_contains(const char* s, const char* needle);
int      spl_str_starts_with(const char* s, const char* prefix);
int      spl_str_ends_with(const char* s, const char* suffix);
char*    spl_str_replace(const char* s, const char* old_s, const char* new_s);
char*    spl_str_trim(const char* s);
int64_t  spl_str_index_of(const char* s, const char* needle);
int64_t  spl_str_last_index_of(const char* s, const char* needle);
char*    spl_str_to_upper(const char* s);
char*    spl_str_to_lower(const char* s);

/* ===== Dynamic Array ===== */

struct SplArray {
    SplValue* items;
    int64_t   len;
    int64_t   cap;
};

SplArray* spl_array_new(void);
SplArray* spl_array_new_cap(int64_t cap);
SplArray* spl_array_push(SplArray* a, SplValue v);
SplValue  spl_array_get(SplArray* a, int64_t idx);
void      spl_array_set(SplArray* a, int64_t idx, SplValue v);
int64_t   spl_array_len(SplArray* a);
SplValue  spl_array_pop(SplArray* a);
SplArray* spl_array_slice(SplArray* a, int64_t start, int64_t end);
SplArray* spl_array_concat(SplArray* a, SplArray* b);
void      spl_array_free(SplArray* a);  /* deep free all elements */
int       spl_array_contains_str(SplArray* a, const char* needle);
SplArray* spl_str_split(const char* s, const char* delim);
char*     spl_str_join(SplArray* arr, const char* delim);

/* Typed convenience: i64 arrays */
SplArray* spl_array_new_i64(void);
void      spl_array_push_i64(SplArray* a, int64_t n);
int64_t   spl_array_get_i64(SplArray* a, int64_t idx);
void      spl_array_set_i64(SplArray* a, int64_t idx, int64_t n);

/* Typed convenience: text arrays */
SplArray* spl_array_new_text(void);
void      spl_array_push_text(SplArray* a, const char* s);
const char* spl_array_get_text(SplArray* a, int64_t idx);

/* ===== Hash-Table Dictionary (text keys -> SplValue) ===== */

typedef struct {
    char*    key;       /* owned string, NULL = empty slot */
    SplValue value;
    uint64_t hash;      /* cached hash */
    int      occupied;  /* 1 = occupied, 0 = empty, -1 = tombstone */
} SplDictEntry;

struct SplDict {
    SplDictEntry* entries;
    int64_t       cap;       /* always power of 2 */
    int64_t       len;       /* number of live entries */
    int64_t       tombstones;
};

SplDict*  spl_dict_new(void);
SplDict*  spl_dict_new_cap(int64_t cap);
void      spl_dict_set(SplDict* d, const char* key, SplValue value);
SplValue  spl_dict_get(SplDict* d, const char* key);  /* returns spl_nil() if missing */
int       spl_dict_contains(SplDict* d, const char* key);
SplArray* spl_dict_keys(SplDict* d);   /* returns text array */
SplArray* spl_dict_values(SplDict* d); /* returns value array */
int64_t   spl_dict_len(SplDict* d);
void      spl_dict_remove(SplDict* d, const char* key);
void      spl_dict_free(SplDict* d);   /* deep free all entries */

/* ===== File I/O ===== */

char*    spl_file_read(const char* path);
int      spl_file_write(const char* path, const char* content);
int      spl_file_append(const char* path, const char* content);
int      spl_file_exists(const char* path);
int      spl_file_delete(const char* path);
int64_t  spl_file_size(const char* path);

/* ===== Directory Operations ===== */

bool     rt_dir_create(const uint8_t* path_ptr, uint64_t path_len, bool recursive);
bool     rt_dir_create_cpath(const char* path, bool recursive);
bool     rt_dir_remove_all(const uint8_t* path_ptr, uint64_t path_len);
bool     rt_dir_remove_all_cpath(const char* path);
int64_t  rt_secure_temp_dir(const uint8_t* parent_ptr, uint64_t parent_len,
                            const uint8_t* prefix_ptr, uint64_t prefix_len);
/* Split ABI: each setter accepts ONE boxed text value; make consumes both
 * thread-local slots and returns boxed text (empty text on refusal). */
int64_t  rt_secure_temp_dir_set_parent(int64_t parent_value);
int64_t  rt_secure_temp_dir_set_prefix(int64_t prefix_value);
int64_t  rt_secure_temp_dir_make(void);
/* 1=published, 0=destination exists, -1=operational failure. */
int64_t  rt_file_publish_noreplace(const uint8_t* staged_ptr, uint64_t staged_len,
                                   const uint8_t* destination_ptr, uint64_t destination_len);
/* -> RuntimeValue (I64) array of text, per runtime_sffi.rs:1888. */
int64_t  rt_dir_list(const uint8_t* path_ptr, uint64_t path_len);
/* (path_ptr, path_len, recursive) -> bool; recursive=false is a plain rmdir. */
bool     rt_dir_remove(const uint8_t* path_ptr, uint64_t path_len, bool recursive);
/* C-string worker behind it; NOT the symbol the compiler calls. */
const char** rt_dir_list_cpath(const char* path, int64_t* out_count);
void     rt_dir_list_free(const char** entries, int64_t count);

/* ===== File Locking ===== */

/* ABI: rt_file_lock IS in text_arg_indices (calls.rs:2672 `Some(&[0])`), so
 * `text` splits into a raw (ptr, len) pair -- the OPPOSITE of rt_mmap above.
 * Confirmed by the codegen spec (runtime_sffi.rs:323 = [I64,I64,I64] -> [I64])
 * and the Rust runtime (file_ops.rs:679). platform_win.h:276 already had the
 * correct shape; this declaration was the stale one. */
int64_t  rt_file_lock(const uint8_t* path_ptr, uint64_t path_len, int64_t timeout_secs);
bool     rt_file_unlock(int64_t handle);
/* Opaque generation capability. All return/status words are signed i64. */
int64_t rt_file_lock_owned_acquire_v2(const uint8_t* path_ptr, uint64_t path_len, int64_t timeout_secs);
int64_t rt_file_lock_owned_state_v2(int64_t token);
int64_t rt_file_lock_owned_release_v2(int64_t token);

/* ===== Offset-based File I/O ===== */

/* SFFI_LEGACY_UNSAFE: mixed static/heap return ownership; safe callers must
 * use rt_file_read_text_at_checked instead. */
const char* rt_file_read_text_at(const char* path, int64_t offset, int64_t size);
int64_t  rt_file_read_text_at_checked(int64_t path_value, int64_t offset, int64_t size);
/* Tagged text handles and a raw byte offset. */
int64_t     rt_file_write_text_at(int64_t path_value, int64_t offset, int64_t data_value);
bool         rt_file_fsync(const uint8_t* path_ptr, uint64_t path_len);
int         rt_file_fsync_cached(const uint8_t* path_ptr, uint64_t path_len);
/* Nullable tagged RuntimeValue: nil on failure, owned byte array on success. */
int64_t     rt_file_mmap_read_bytes(const uint8_t* path_ptr, uint64_t path_len);

/* ===== Memory-Mapped File I/O ===== */

/* ABI: rt_mmap/rt_munmap/rt_madvise/rt_msync are ABSENT from text_arg_indices
 * (50.mir/text_extern_abi.spl + the Rust twin calls.rs), so generated code
 * passes `text` as ONE tagged value, not a (ptr, len) pair, and passes the
 * mapped address as a plain i64. Confirmed by the codegen specs
 * (runtime_sffi.rs:326 `rt_mmap` = [I64,I64,I64,I64] -> [I64]) and by the Rust
 * runtime (file_ops.rs:1018). The old `const char*`/`void*` shapes never
 * matched any generated caller -- same class as rt_readdir above. */
int64_t  rt_mmap(int64_t path_value, int64_t size, int64_t offset, int64_t readonly);
bool     rt_munmap(int64_t addr, int64_t size);
void     rt_invlpg(uint64_t addr);
uint64_t unsafe_addr_of(int64_t value);
uint64_t rt_read_cr3(void);
void     rt_write_cr3(uint64_t value);
uint64_t rt_read_cr3_raw(void);
void     rt_write_cr3_raw(uint64_t value);
uint8_t  rt_volatile_read_u8(int64_t addr);
int64_t  rt_ptr_read_u8(int64_t addr, int64_t offset);
void     rt_ptr_write_i16(int64_t addr, int64_t offset, int32_t value);
int64_t  rt_ptr_write_bytes_raw(int64_t addr, int64_t offset, const void* src, int64_t len);
int64_t  rt_call_ptr_0(int64_t addr);
int64_t  rt_call_ptr_1(int64_t addr, int64_t a1);
int64_t  rt_call_ptr_2(int64_t addr, int64_t a1, int64_t a2);
int64_t  rt_call_ptr_3(int64_t addr, int64_t a1, int64_t a2, int64_t a3);
int64_t  rt_dyncall_3(int64_t fn_ptr, int64_t arg0, int64_t arg1, int64_t arg2);
int64_t  rt_dyncall_4(int64_t fn_ptr, int64_t arg0, int64_t arg1, int64_t arg2, int64_t arg3);
int64_t  rt_dyncall_5(int64_t fn_ptr, int64_t arg0, int64_t arg1, int64_t arg2, int64_t arg3, int64_t arg4);
int64_t  rt_dyncall_6(int64_t fn_ptr, int64_t arg0, int64_t arg1, int64_t arg2, int64_t arg3, int64_t arg4, int64_t arg5);
uint16_t rt_volatile_read_u16(int64_t addr);
uint32_t rt_volatile_read_u32(int64_t addr);
uint64_t rt_volatile_read_u64(int64_t addr);
void     rt_volatile_write_u8(int64_t addr, int64_t value);
void     rt_volatile_write_u16(int64_t addr, int64_t value);
void     rt_volatile_write_u32(int64_t addr, int64_t value);
void     rt_volatile_write_u64(int64_t addr, int64_t value);
void     rt_memory_barrier(void);
void     rt_load_barrier(void);
void     rt_store_barrier(void);
bool     rt_madvise(int64_t addr, int64_t size, int64_t advice);
bool     rt_msync(int64_t addr, int64_t size);

/* ===== Raw mmap/mprotect Syscall Wrappers (address-based, for SMF loader) ===== */

int64_t  rt_mmap_raw(int64_t addr, int64_t length, int64_t prot, int64_t flags, int64_t fd, int64_t offset);
int64_t  rt_munmap_raw(int64_t addr, int64_t length);
int64_t  rt_mprotect(int64_t addr, int64_t length, int64_t prot);
int64_t  rt_madvise_raw(int64_t addr, int64_t length, int64_t advice);
int64_t  rt_msync_flags(int64_t addr, int64_t length, int64_t flags);
int64_t  rt_mlock(int64_t addr, int64_t length);
int64_t  rt_munlock(int64_t addr, int64_t length);
int64_t  rt_open_fd(const char* path, int64_t flags, int64_t mode);
int64_t  rt_close_fd(int64_t fd);
int64_t  rt_get_host_target_code(void);
int64_t  rt_current_task_id(void);
int64_t  rt_page_size(void);

/* ===== High-Resolution Time ===== */

int64_t  rt_time_now_nanos(void);   /* Nanosecond precision monotonic time */
int64_t  rt_time_now_micros(void);  /* Microsecond precision monotonic time */
int64_t  rt_time_now_monotonic_ms(void);
int64_t  rt_time_ms(void);          /* Unix epoch milliseconds */

/* ===== Stdin/Stdout I/O ===== */

char*    rt_stdin_read_line(void);         /* reads line from stdin, NULL on EOF */
int64_t  rt_read_stdin_line(void);         /* tagged UTF-8, strip LF/CRLF; empty EOF, NIL error */
int64_t  rt_stdin_read_line_text(void);    /* reads line from stdin as tagged text, empty on EOF */
int64_t  rt_stdin_read_chars_text(int64_t count); /* reads up to count bytes from stdin as tagged text */
int64_t  stdin_read_char(void);            /* reads one byte from stdin as tagged text */
int64_t  rt_stdout_write_text(const char* s); /* writes text without newline, returns len */
int64_t  print_raw(int64_t value);         /* writes tagged RuntimeValue to stdout */
int64_t  rt_stdout_write(int64_t value);   /* writes tagged RuntimeValue to stdout */
void     rt_stdout_flush(void);            /* flushes stdout */
int64_t  rt_stderr_write(int64_t value);   /* writes tagged RuntimeValue to stderr */
void     rt_stderr_flush(void);            /* flushes stderr */

/* ===== Minimal RuntimeValue ABI for core-c lane ===== */

void     __simple_runtime_init(void);
void     __simple_runtime_shutdown(void);
/* Pre-main startup hook: loads `SIMPLE_STARTUP_ASPECTS`, then repeatable
 * `--startup-extension[=]PATH` argv entries, and calls each pack's
 * `simple_aspect_pack_init`. Non-zero = fail closed (the generated entry
 * point exits 125). This is distinct from app-level dynSMF config. */
int      __simple_startup_before_main(int argc, char **argv);
int64_t  rt_value_int(int64_t value);
int64_t  rt_value_as_int(int64_t value);
/* Range-checked int box/unbox: in-range values keep the classic `v << 3`
 * immediate; values wider than the 61-bit payload are heap-boxed losslessly
 * instead of being silently truncated (ABI contract §1.1). */
int64_t  rt_value_int_wide(int64_t value);
int64_t  rt_value_as_int_wide(int64_t value);
/* Total tag-aware UnboxInt decode emitted by Cranelift codegen (wide box ->
 * value, TAG_INT -> >>3, tagged bool -> 1/0, anything else verbatim). */
int64_t  rt_value_unbox_int(int64_t value);
/* Unsigned wide box/unbox. `bits` is the raw u64 pattern in an int64_t carrier;
 * rt_value_u64 ALWAYS heap-boxes (the small-value fast path is the caller's).
 * Emitted by MIR lowering -- see box_u64_runtime_value in
 * src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl. The box
 * layout and its "UINT" magic are shared with the pure-Simple twin
 * src/runtime/simple_core/core_values.spl. */
int64_t  rt_value_u64(int64_t bits);
int64_t  rt_value_u64_compact(int64_t bits);
int64_t  rt_value_as_u64(int64_t value);
int8_t   rt_value_is_u64(int64_t value);
/* Boxed unit/newtype in dynamic Any ([S6] RT_VALUE_HEAP_UNIT = 0x554E5431U). */
int64_t  rt_value_unit(int64_t unit_type_id, int64_t inner_tagged_val);
int8_t   rt_value_is_unit(int64_t value);
int64_t  rt_unit_type_id(int64_t value);
int64_t  rt_unit_inner(int64_t value);
/* Takes a double, not the raw bit pattern -- every compiler backend passes an
 * f64 (xmm0 under SysV), matching the Rust runtime's extern "C" fn. */
int64_t  rt_value_float(double value_f64);
double   rt_value_as_float(int64_t value);
int8_t   rt_value_is_float(int64_t value);
int64_t  rt_value_bool(int64_t value);
int8_t   rt_value_as_bool(int64_t value);
int8_t   rt_value_truthy(int64_t value);
int64_t  rt_value_nil(void);
int8_t   rt_value_is_nil(int64_t value);
int8_t   rt_value_is_array(int64_t value);
int8_t   rt_value_is_bool(int64_t value);
int8_t   rt_value_is_int(int64_t value);
void     rt_alloc_probe_reset_v1(void);
int64_t  rt_alloc_probe_count_v1(void);
int64_t  rt_alloc_probe_coverage_v1(void);
void*    rt_alloc(int64_t size);
/* rt_alloc with a pointer map: bit i set = word i may hold a reference; clear =
 * declared scalar, never followed by the transient walk (rt_ptrmap.h). */
void*    rt_alloc_ptrmap(int64_t size, int64_t ptrmap);
void*    rt_struct_alloc(int64_t size);
void*    rt_struct_alloc_typed(int64_t size, int64_t type_id);
int8_t   rt_struct_check_type(int64_t value, int64_t expected_type_id);
int64_t  rt_struct_type_id(int64_t value);
int8_t   rt_struct_receiver_valid(int64_t receiver, int64_t byte_offset, int64_t access_width);
/* NULL for a size other than 0 means refused (cached or counted text, foreign
 * thread): the old block stays valid, so `p = rt_realloc(p, n)` loses it. */
void*    rt_realloc(void* ptr, int64_t size);
void     rt_free(void* ptr);
int32_t  rt_provider_query_v1_call(int64_t fn_ptr, int64_t request_ptr, int64_t result_ptr);
int32_t  rt_cli_command_v1_call(int64_t fn_ptr, int64_t interface_handle,
        int64_t provider_context, int64_t request_ptr, int64_t request_len,
        int64_t result_ptr, int64_t result_capacity);
int64_t  rt_host_dynlib_open(const uint8_t *path_ptr, int64_t path_len, int64_t mode);
int64_t  rt_host_dynlib_symbol(int64_t handle, const uint8_t *name_ptr, int64_t name_len);
int64_t  rt_host_dynlib_close(int64_t handle);
int64_t  rt_gpu_provider_loaded(int64_t backend_bit);
int64_t  rt_gpu_provider_abi_version(int64_t backend_bit);
int64_t  rt_gpu_provider_backend_bits(int64_t backend_bit);
int64_t  rt_gpu_provider_capability_bits(int64_t backend_bit);
int64_t  rt_gpu_provider_identity(int64_t backend_bit);
int64_t  rt_gpu_provider_generation(int64_t backend_bit);
/* Retain the exact active authenticated CUDA mapping. No CUDA context or
 * provider session is created. A positive token blocks mapping retirement.
 * Release exactly once after the caller proves all dependent CUDA objects
 * retired. These operations never load or select another provider. */
int64_t  rt_cuda_provider_mapping_retain_v1(int64_t identity, int64_t generation);
int64_t  rt_cuda_provider_mapping_release_v1(int64_t token, int64_t identity, int64_t generation);
/* Observe the physical identity of the existing raw CUDA context route
 * (ordinal and handle 0) through the exact retained authenticated mapping.
 * With an owned detached context, only its creating thread can observe
 * this witness while the context is outside a bracket. Returns 0 when
 * unavailable. No mapping or CUDA context is created. */
int64_t  rt_cuda_provider_mapping_selected_identity_v1(int64_t token, int64_t identity, int64_t generation);
/* Bracket use of an exclusively owned, detached context from this mapping
 * on the current thread. Enter returns a positive guard, 0 for unavailable,
 * or a negative SIMPLE_GPU_STATUS_* error. A live or uncertain guard
 * blocks mapping release and unload. Leave requires the same thread and
 * guard. Success verifies exact restoration of the previous context. */
int64_t  rt_cuda_provider_context_scope_enter_v1(int64_t mapping, int64_t identity,
        int64_t generation, int64_t context);
int64_t  rt_cuda_provider_context_scope_leave_v1(int64_t mapping, int64_t identity,
        int64_t generation, int64_t guard);
/* Create one owned, detached Processing context on CUDA device handle 0.
 * Its optional raw surface must be present before any context mutation.
 * Returns a positive handle only after restoring the previous context.
 * Destruction must use its exact mapping, context and creating thread with
 * no bracket active. Uncertain mutation keeps the mapping quarantined. */
int64_t  rt_cuda_provider_context_create_detached_v1(int64_t mapping, int64_t identity,
        int64_t generation);
int64_t  rt_cuda_provider_context_destroy_detached_v1(int64_t mapping, int64_t identity,
        int64_t generation, int64_t context);

int64_t  rt_gpu_provider_artifact_digest_word(int64_t backend_bit, int64_t word);
/* Bounded thread-local copy; valid until the next path query on this thread. */
const char* rt_gpu_provider_path(int64_t backend_bit);
/* Returns 0 while pinned calls are draining; retry to perform the close. */
int64_t  rt_gpu_provider_unload(int64_t backend_bit);
int64_t  rt_cuda_processing_buffer_probe_begin_v1(
    int64_t ordinal, int64_t bytes, int64_t packet, int64_t size);
int64_t  rt_cuda_processing_buffer_probe_drain_v1(int64_t packet, int64_t size);
int64_t  rt_gpu_provider_session_open(int64_t backend_bit, int64_t device);
int64_t  rt_gpu_provider_session_close(int64_t backend_bit, int64_t session);
int64_t  rt_gpu_provider_resource_alloc(int64_t backend_bit, int64_t session,
        int64_t size_bytes, int64_t flags, int64_t usage_bits);
int64_t  rt_gpu_provider_resource_release(int64_t backend_bit, int64_t session,
        int64_t resource);
int64_t  rt_gpu_provider_submit_raw(int64_t backend_bit, int64_t session,
        int64_t resource, int64_t format, int64_t data, int64_t length,
        int64_t correlation_id);
int64_t  rt_gpu_provider_wait_raw(int64_t backend_bit, int64_t session,
        int64_t completion, int64_t timeout_ns, int64_t receipt_ptr);
int64_t  rt_gpu_provider_readback_raw(int64_t backend_bit, int64_t session,
    int64_t resource, int64_t bytes_ptr);
int64_t  rt_gpu_provider_device_identity_raw(int64_t backend_bit,
    int64_t session, int64_t completion, int64_t identity_ptr);
int64_t  rt_gpu_provider_completion_release(int64_t backend_bit, int64_t session,
        int64_t completion);
int64_t  rt_gpu_provider_quarantine_drain(int64_t backend_bit);
int64_t  rt_gpu_provider_session_authority_word(int64_t backend_bit,
        int64_t session, int64_t word);
int64_t  rt_gpu_provider_resource_authority_word(int64_t backend_bit,
        int64_t session, int64_t resource, int64_t word);
int64_t  rt_gpu_provider_completion_authority_word(int64_t backend_bit,
        int64_t session, int64_t completion, int64_t word);
/* Reserved typed projection for a future runtime-owned, exact-byte device
 * image lease. Returns zero until an authenticated image owner is installed. */
int64_t  rt_gpu_provider_device_image_authority_word(int64_t backend_bit,
        int64_t session, int64_t image, int64_t word);
int rt_sha256_file_raw_v1(const char *path, uint8_t out[32]);
void*    rt_memcpy(void* dst, const void* src, int64_t n);
void*    copy_mem(void* dst, const void* src, int64_t n);
void*    rt_memset(void* dst, int8_t val, int64_t n);
void     rt_exit(int64_t code);
void     rt_cli_exit(int64_t code);
int64_t  rt_heap_alloc_count(void);       /* total successful heap registrations */
int64_t  rt_heap_registry_count(void);
int64_t  rt_heap_aux_live_bytes(void);      /* array+dict backing-buffer bytes */
int64_t  rt_heap_array_capacity_bytes(void); /* array element-buffer capacity bytes */
int8_t rt_transient_array_scope_begin(void);
/* Read current scope:0 inactive,1 active/unpaused,2 active/paused. No lease. */
int64_t rt_transient_array_scope_state_v1(void);
/* Current owner's non-reused positive scope identity, or 0 inactive/foreign. */
int64_t rt_transient_array_scope_identity_v1(void);
/* 0 process, +u32 transient scope, -u32 session; observes actual allocation. */
int64_t rt_allocation_owner_identity_v1(void);
int8_t rt_transient_array_scope_pause(void);
int8_t rt_transient_array_scope_end(void);
/* Graph-operation success for a supported root in an active paused scope,
 * never an ownership/membership query. Array roots support repeated promotion
 * and persistent/aliased text children. Persistent leaf-root acceptance is
 * provider-specific; callers retaining scalar texts use an explicit array. */
int8_t rt_transient_heap_promote(int64_t value);
/* Promotion share window over one paused scope: promote calls between begin
 * and end do not re-walk nodes an earlier call in the window committed. The
 * caller must not mutate the graph inside the window (no write barrier
 * exists); it may only promote and release temporary root carriers. begin
 * returns 0 (no window) without this thread's paused scope; end returns
 * whether a window was open. Promotion results are identical either way. */
int8_t rt_transient_heap_promote_share_begin(void);
int8_t rt_transient_heap_promote_share_end(void);
/* Object-graph refcount (Build Session Memory Model v1 section 4, P4). An
 * object is owned by exactly one of {transient scope, session, rc root,
 * process (tag 0, rc 0)}; a sub-object shared by two rc roots must itself be an
 * rc root retained by each parent. share: rc = 1 and the owned graph leaves
 * scopes (idempotent; 0 for non-heap or, with SIMPLE_RC_CYCLE_CHECK=1, a
 * cyclic graph). release at 0 frees the owned graph and releases rc-root
 * children. count: -1 when not an rc root. graph_bytes: owned-graph bytes,
 * rc-root children excluded; -1 on an invalid root. */
int8_t rt_rc_share(int64_t value);
int8_t rt_rc_retain(int64_t value);
int8_t rt_rc_release(int64_t value);
int64_t rt_rc_count(int64_t value);
int64_t rt_heap_graph_bytes(int64_t value);
/* Dedicated pointer-keyed side-table RC for boxed numeric leaves
 * (RtCoreFloat, RtCoreWideInt, RtCoreUInt). Isolated from rt_core_rc_table
 * and SIMPLE_NATIVE_TEXT_RC; immediate TAG_INT values return 0 lock-free. */
int64_t rt_num_box_rc_share_fresh(int64_t value);
int64_t rt_num_box_rc_retain(int64_t value);
int64_t rt_num_box_rc_release(int64_t value);
/* Build session heap (BSM T1, doc/05_design/compiler/memory/
 * build_session_memory_model_v1.md §4). One live session per thread; begin
 * returns its id (0 on failure / while a module scope is active), end frees
 * every object still tagged with it in one sweep (refused while a module scope
 * is active or for a non-live id). alloc_begin/end are depth-counted: inside,
 * new objects belong to the session even in a running module scope. adopt
 * retags the ACTIVE paused module scope's part of v's graph to the session,
 * pruning at any node with another tag. While a session is live, promote
 * retags module nodes to the session (full walk) instead of making them
 * permanent. */
uint32_t rt_session_heap_begin(void);
int8_t   rt_session_heap_end(uint32_t session);
int8_t   rt_session_alloc_begin(void);
int8_t   rt_session_alloc_end(void);
int8_t   rt_transient_heap_adopt(int64_t value);
uint32_t rt_session_heap_id(void);
/* Raw-allocation owner bridge. runtime_native.c owns the one transient graph
 * registry; an alternate rt_alloc provider must register through this API. */
int8_t rt_transient_raw_owner_register(void* ptr, uint64_t bytes);
int8_t rt_transient_raw_owner_register_state(void* ptr, uint64_t bytes, int8_t owned);
/* `bytes` is the registry size word: the byte size, or rt_ptrmap_pack(size, map)
 * for a block allocated by rt_alloc_ptrmap.  Decode with rt_ptrmap_size(). */
int8_t rt_transient_raw_owner_query(void* ptr, uint64_t* bytes, int8_t* owned);
void rt_transient_raw_owner_unregister(void* ptr);
int8_t rt_transient_raw_owner_thread_allows(void);
int64_t  rt_time_now_unix(void);
int64_t  rt_entropy_hardware_ready(void);
void     rt_sleep_nanos(int64_t ns);
void     rt_sleep_ms(int64_t ms);
void     rt_sleep_secs(int64_t seconds);
/* (ptr, len): the compiler's `text` extern ABI. See runtime_native.c. */
void     rt_panic(const uint8_t* msg_ptr, uint64_t msg_len);
void     simple_contract_check(
    int64_t condition,
    int64_t kind,
    const uint8_t* func_name_ptr,
    int64_t func_name_len
);
void     simple_contract_check_msg(
    int64_t condition,
    int64_t kind,
    const uint8_t* func_name_ptr,
    int64_t func_name_len,
    const uint8_t* message_ptr,
    int64_t message_len
);
int64_t  rt_string_new(const uint8_t* bytes, uint64_t len);
int64_t  rt_cstring_to_text(const char* cstr);
int64_t  rt_string_free(int64_t value);
int64_t  rt_string_unscoped(int64_t value);
int64_t  rt_object_unscoped(int64_t value);   /* Todo 1149: release token (1 unowned, -scope id, 0 never) */
int64_t  rt_object_release_ok(int64_t token);
int64_t  rt_string_release_fresh(int64_t value, int64_t unscoped);
/* Interned literal boxing: same ABI as rt_string_new but caches by the
 * literal's stable rodata (ptr, len). Static literal data ONLY. */
int64_t  rt_string_new_literal(const uint8_t* bytes, uint64_t len);
int64_t  rt_string_len(int64_t string);
const uint8_t* rt_string_data(int64_t string);
/* min(available physical, pagefile) bytes for admission; 0 if unavailable. */
int64_t rt_host_memory_headroom_bytes_v1(void);
/* Commit headroom (CommitLimit - CommitTotal) * PageSize bytes; 0 if unavailable. */
int64_t rt_host_commit_headroom_bytes_v1(void);
/* Caller-available disk bytes for a boxed UTF-8 path; 0 if unavailable. */
int64_t rt_host_disk_headroom_bytes_v1(int64_t path);
const char* rt_interp_cstr(int64_t value);
int64_t  rt_string_bytes(int64_t string);
/* Tagged text -> canonical byte-array handle; length preserves embedded NUL. */
int64_t  rt_text_to_bytes(int64_t text_value);
int64_t  rt_string_chars(int64_t string);
int64_t  rt_string_builder_new(void);
int64_t  rt_string_builder_push(int64_t handle, int64_t string);
int64_t  rt_string_builder_finish(int64_t handle);
int64_t  rt_string_builder_len(int64_t handle);
void     rt_string_builder_free(int64_t handle);
int64_t  rt_string_char_code_at(int64_t string, int64_t index);

/* Descriptor-pinned, beneath-root read-only file views. Text arguments use
 * tagged runtime strings; optional byte arrays return NULL on failure. */
int64_t  rt_file_view_open_beneath_no_follow_v1(int64_t root, int64_t path);
int8_t   rt_file_view_mapping_supported_v1(int64_t handle);
int64_t  rt_file_view_map_copy_v1(int64_t handle, uint64_t offset, uint64_t length);
int64_t  rt_file_view_pread_exact_v1(int64_t handle, uint64_t offset, uint64_t length);
int8_t   rt_file_view_prefetch_v1(int64_t handle, uint64_t offset, uint64_t length);
int64_t  rt_file_view_device_v1(int64_t handle);
int64_t  rt_file_view_inode_v1(int64_t handle);
int64_t  rt_file_view_size_v1(int64_t handle);
int8_t   rt_file_view_close_v1(int64_t handle);
int64_t  rt_file_view_map_ro_open_v1(int64_t handle);
int64_t  rt_file_view_map_ro_size_v1(int64_t map_handle);
int64_t  rt_file_view_map_ro_read_slice_v1(int64_t map_handle, uint64_t offset, uint64_t length);
int64_t  rt_file_view_map_ro_read_u32_le_v1(int64_t map_handle, uint64_t offset);
int64_t  rt_file_view_map_ro_read_u64_le_v1(int64_t map_handle, uint64_t offset);
int64_t  rt_file_view_map_ro_read_utf8_v1(int64_t map_handle, uint64_t offset, uint64_t byte_len);
int8_t   rt_file_view_map_ro_close_v1(int64_t map_handle);
int64_t  rt_pinned_archive_open_beneath_v1(int64_t root, int64_t path);
int64_t  rt_pinned_archive_device_v1(int64_t handle);
int64_t  rt_pinned_archive_inode_v1(int64_t handle);
int64_t  rt_pinned_archive_size_v1(int64_t handle);
int8_t   rt_pinned_archive_close_v1(int64_t handle);
int64_t  __simple_rt_string_char_code_at(int64_t string, int64_t index);
int64_t  rt_string_byte_at(int64_t string, int64_t index);
int64_t  __simple_rt_string_byte_at(int64_t string, int64_t index);
int64_t  rt_string_char_at(int64_t string, int64_t index);
int64_t  rt_string_index_char(int64_t string, int64_t index);
int64_t  rt_string_concat(int64_t left, int64_t right);

/* Optional hosted OpenSSL provider; absent from the core runtime link set. */
int64_t  rt_tls_client_connect(int64_t host, int64_t port);
int64_t  rt_tls_client_connect_with_sni(int64_t host, int64_t port, int64_t server_name);
int64_t  rt_tls_client_connect_address_with_sni_timeout(int64_t address, int64_t port, int64_t server_name, int64_t timeout_ms);
/* STARTTLS: wrap an already-connected rt_io_tcp fd; owns it only on success. */
int64_t  rt_tls_client_upgrade_tcp(int64_t tcp_fd, int64_t server_name);
int64_t  rt_tls_client_write(int64_t handle, int64_t data);
int64_t  rt_tls_client_write_timeout(int64_t handle, int64_t data, int64_t timeout_ms);
int64_t  rt_tls_client_read(int64_t handle, int64_t max_bytes);
int64_t  rt_tls_client_read_timeout(int64_t handle, int64_t max_bytes, int64_t timeout_ms);
int64_t  rt_tls_client_read_checked(int64_t handle, int64_t max_bytes);
int64_t  rt_tls_client_read_timeout_checked(int64_t handle, int64_t max_bytes, int64_t timeout_ms);
int64_t  rt_tls_client_read_bytes_timeout_checked(int64_t handle, int64_t max_bytes, int64_t timeout_ms);
int64_t  rt_tls_get_protocol_version(int64_t handle);
int64_t  rt_tls_get_cipher_suite(int64_t handle);
int64_t  rt_tls_get_negotiated_alpn(int64_t handle);
int64_t  rt_tls_is_handshake_complete(int64_t handle);
int8_t   rt_tls_client_close(int64_t handle);
int64_t  rt_net_https_openssl_local_probe(void);
int64_t  rt_tls_server_create(int64_t port, int64_t cert_path, int64_t key_path);
int64_t  rt_tls_server_create_on(int64_t bind_host, int64_t port, int64_t cert_path, int64_t key_path);
int64_t  rt_tls_server_create_from_der(int64_t port, int64_t cert_der, int64_t key_der);
int64_t  rt_tls_server_accept(int64_t server);
int64_t  rt_tls_server_upgrade_tcp(int64_t server, int64_t tcp_fd);
int64_t  rt_tls_server_write(int64_t conn, int64_t data);
int64_t  rt_tls_server_write_bytes(int64_t conn, int64_t data);
int64_t  rt_tls_server_read_checked(int64_t conn, int64_t max_bytes);
int8_t   rt_tls_server_close_connection(int64_t conn);
int8_t   rt_tls_server_shutdown(int64_t server);
/* TLS engine without a socket; contract: src/lib/nogc_sync_mut/tls_engine/engine.spl */
int64_t  rt_tls_engine_config_server(int64_t cert_path, int64_t key_path, int64_t alpn);
int64_t  rt_tls_engine_config_client(int64_t trust_path, int64_t server_name, int64_t alpn);
int8_t   rt_tls_engine_config_free(int64_t handle);
int64_t  rt_tls_engine_new(int64_t config_handle);
int8_t   rt_tls_engine_free(int64_t handle);
int64_t  rt_tls_engine_feed(int64_t handle, int64_t cipher);
int64_t  rt_tls_engine_take(int64_t handle);
int64_t  rt_tls_engine_read(int64_t handle, int64_t max_bytes);
int64_t  rt_tls_engine_write(int64_t handle, int64_t plain);
int8_t   rt_tls_engine_finish(int64_t handle, int64_t what);
int64_t  rt_tls_engine_number(int64_t handle, int64_t what);
int64_t  rt_tls_engine_name(int64_t handle, int64_t what);
int64_t  rt_strcat_tagged(int64_t left, int64_t right);
int64_t  rt_any_add(int64_t left, int64_t right);
int64_t  rt_tagged_add(int64_t left, int64_t right);
int64_t  rt_len(int64_t value);
int64_t  rt_to_string(int64_t value);
int64_t  rt_raw_u64_to_string(int64_t raw);
int64_t  rt_i64_to_hex(int64_t raw);
int64_t  rt_raw_i64_to_string(int64_t raw);
/* P1 fix (2026-07-22): flat-optional print helpers, parity mirrors of the
 * Cranelift-path (compiler_rust) helpers of the same name. See
 * runtime_native.c for the definitions and rationale. */
int64_t  rt_opt_i64_to_string(int64_t raw);
int64_t  rt_opt_value_to_string(int64_t v);
int64_t  rt_opt_bool_to_string(int64_t raw);
int64_t  rt_opt_f64_to_string(int64_t raw);
int64_t  rt_opt_f64_value_to_string(int64_t v);
int64_t  rt_value_to_string(int64_t value);
int64_t  rt_function_not_found(const uint8_t* name, uint64_t len);
int64_t  rt_method_not_found(const uint8_t* type_name, uint64_t type_len,
                             const uint8_t* method_name, uint64_t method_len);
int64_t  rt_value_not_callable(int64_t callee);
int64_t  rt_interp_call(const uint8_t* name, uint64_t len, int64_t argc, const uint64_t* argv);
SplArray* rt_array_new(int64_t cap);
SplArray* rt_f64_array_alloc(int64_t len);
SplArray* rt_f32_array_alloc(int64_t len);
SplArray* rt_i64_array_alloc(int64_t len);
SplArray* rt_array_new_uninit(int64_t cap);
/* 1 when the array is packed bytes ([u8]), 0 when tagged int64 slots. */
int rt_array_is_byte_packed(SplArray* value);
SplArray* rt_array_new_with_cap_u64(int64_t cap);
SplArray* rt_array_new_with_cap_f64(int64_t cap);
/* Capacity-reserving constructors (len 0), C twins of the Rust runtime family. */
SplArray* rt_array_new_with_cap(int64_t cap);
SplArray* rt_array_new_with_cap_text(int64_t cap);
SplArray* rt_array_new_with_cap_bool(int64_t cap);
SplArray* rt_array_new_with_cap_i64(int64_t cap);
SplArray* rt_array_new_with_cap_js_value(int64_t cap);
void      rt_array_free(SplArray* array);  /* shallow: preserves element handles */
/* Deep array free. Returns 1 only if the ENTIRE structure was reclaimed, 0 if
 * refused -- and a refusal frees nothing at all (all-or-nothing, so the result
 * can never describe a half-freed object). Refuses unregistered/already-freed
 * arrays, shared or interned string elements, any heap element that is not a
 * registered string or array, and any internal alias or cycle. See the contract
 * comment in runtime_native.c. */
int64_t   rt_array_free_deep(int64_t value);
/* Opt-in deep array free for sole-owner lists of immediates and non-scoped,
 * non-rc-rooted boxed numeric leaves (RT_VALUE_HEAP_FLOAT, RT_VALUE_HEAP_INT,
 * RT_VALUE_HEAP_UINT). Refuses (0, freeing nothing) on strings, nested arrays,
 * dicts, duplicates, rc-rooted boxes, or transient-scoped boxes. */
int64_t   rt_array_free_deep_numbers(int64_t value);
/* Deep dict free. Same all-or-nothing, refuse-biased contract as
 * rt_array_free_deep and the same shared planner: keys are classified exactly
 * like values (so an interned/short-cache string key refuses the whole call),
 * only occupied slots are followed, and any internal alias or cycle refuses.
 * Returns 1 only if the ENTIRE structure was reclaimed, 0 if nothing was. */
int64_t   rt_dict_free_deep(int64_t value);
/* Type-dispatching deep free: array, dict, or non-shared registered string
 * root. Refuses everything else -- including class/struct instances, which are
 * untagged, unregistered, header-less rt_alloc blocks on this lane and are
 * therefore not identifiable at runtime at all. */
int64_t   rt_free_deep(int64_t value);
SplArray* rt_byte_array_new(uint64_t cap);
SplArray* rt_byte_array_new_len(uint64_t len);
SplArray* rt_byte_array_from_hex(int64_t hex_text);
SplArray* rt_array_from_hex_bytes(int64_t hex_text);
int64_t   rt_random_bytes_c(uint64_t count);
int64_t   rt_entropy_fill(uint64_t count);
double    rt_random_random(void);
SplArray* rt_bytes_alloc(int64_t len);
int64_t  rt_sha256(int64_t data);
int64_t  rt_tls13_sha256(int64_t data);
int64_t  rt_tls13_hkdf_extract(int64_t salt, int64_t ikm);
int64_t  rt_tls13_hkdf_extract_into(int64_t salt, int64_t ikm, int64_t out);
int64_t  rt_tls13_hkdf_expand_into(int64_t prk, int64_t info, int64_t out, int64_t length);
int64_t  rt_tls13_hkdf_expand_label(int64_t secret, int64_t label, int64_t context, int64_t length);
int64_t  rt_tls13_hkdf_expand_label_into(int64_t secret, int64_t label, int64_t context, int64_t out, int64_t length);
int64_t  rt_tls13_hkdf_expand_label_derived(int64_t secret, int64_t context);
int64_t  rt_tls13_hkdf_expand_label_key(int64_t secret);
int64_t  rt_tls13_hkdf_expand_label_iv(int64_t secret);
int64_t  rt_tls13_hkdf_expand_label_finished(int64_t secret);
int64_t  rt_tls13_hkdf_expand_label_client_hs(int64_t secret, int64_t context);
int64_t  rt_tls13_hkdf_expand_label_server_hs(int64_t secret, int64_t context);
int64_t  rt_tls13_hkdf_expand_label_client_app(int64_t secret, int64_t context);
int64_t  rt_tls13_hkdf_expand_label_server_app(int64_t secret, int64_t context);
int64_t  rt_tls13_x25519_public_key(int64_t scalar);
int64_t  rt_tls13_x25519_shared_secret(int64_t scalar, int64_t point);
int64_t  rt_sha512_digest(int64_t data);
int64_t  rt_pbkdf2_hmac_sha1(int64_t password, int64_t salt, int64_t iterations, int64_t dk_len);
int64_t  rt_pbkdf2_hmac_sha256(int64_t password, int64_t salt, int64_t iterations, int64_t dk_len);
int64_t  rt_pbkdf2_hmac_sha384(int64_t password, int64_t salt, int64_t iterations, int64_t dk_len);
int64_t  rt_pbkdf2_hmac_sha512(int64_t password, int64_t salt, int64_t iterations, int64_t dk_len);
int64_t  rt_sha384_digest(int64_t data);
int64_t  rt_tls13_aes256_gcm_encrypt(int64_t key, int64_t nonce, int64_t plaintext, int64_t aad);
int64_t  rt_tls13_aes256_gcm_decrypt(int64_t key, int64_t nonce, int64_t ciphertext, int64_t aad, int64_t tag);
int64_t  rt_ssh_aes256_gcm_decrypt_packet_v2(int64_t key, int64_t iv, int64_t seq, int64_t packet);
int64_t  rt_ed25519_verify(int64_t message, int64_t pubkey, int64_t signature);
int64_t  rt_ed25519_verify_checked(int64_t message, int64_t pubkey, int64_t signature);
int64_t  rt_ed25519_sign(int64_t pkcs8, int64_t message);
int64_t  rt_ed25519_sign_checked(int64_t pkcs8, int64_t message);
int64_t  rt_ed25519_sign_seed(int64_t seed, int64_t pubkey, int64_t message);
int64_t  rt_tls13_ed25519_sign(int64_t seed, int64_t pubkey, int64_t message);
int64_t  rt_ecdsa_p256_verify(int64_t pubkey, int64_t message, int64_t signature);
int64_t  rt_ecdsa_p256_verify_checked(int64_t pubkey, int64_t message, int64_t signature);
int64_t  rt_ecdsa_p256_sign(int64_t pkcs8, int64_t message);
int64_t  rt_ecdsa_p256_sign_checked(int64_t pkcs8, int64_t message);
int64_t  rt_rsa_pss_sha256_verify(int64_t pubkey, int64_t message, int64_t signature);
int64_t  rt_rsa_pss_sha256_verify_checked(int64_t pubkey, int64_t message, int64_t signature);
int64_t  rt_rsa_pss_sha384_verify(int64_t pubkey, int64_t message, int64_t signature);
int64_t  rt_rsa_pss_sha384_verify_checked(int64_t pubkey, int64_t message, int64_t signature);
int64_t  rt_rsa_pss_sha512_verify(int64_t pubkey, int64_t message, int64_t signature);
int64_t  rt_rsa_pss_sha512_verify_checked(int64_t pubkey, int64_t message, int64_t signature);
int64_t  rt_rsa_sha256_verify(int64_t pubkey, int64_t message, int64_t signature);
int64_t  rt_rsa_sha256_verify_checked(int64_t pubkey, int64_t message, int64_t signature);
int64_t  rt_rsa_sha256_sign_checked(int64_t pkcs8, int64_t message);
int64_t  rt_rsa_sha512_verify(int64_t pubkey, int64_t message, int64_t signature);
int64_t  rt_rsa_sha512_verify_checked(int64_t pubkey, int64_t message, int64_t signature);
int64_t  rt_rsa_sha512_sign_checked(int64_t pkcs8, int64_t message);
int64_t  rt_array_len(SplArray* array);
int64_t  rt_array_len_safe(int64_t value);
int64_t  rt_array_get(SplArray* array, int64_t idx);
/* Native-owner synchronous checked i64 array borrow. The context/read pair
 * belongs to the owner; callers must keep the array live and unmodified for
 * the entire call, never retain the context, and honor read failure. */
typedef struct SplI64ArrayView {
    const void* context;
    int64_t count;
    bool (*read)(const void* context, int64_t index, int64_t* out);
} SplI64ArrayView;
bool spl_array_i64_view_checked(int64_t value, SplI64ArrayView* out);
/* Hosted twins of the arm64 freestanding byte helpers (byte_utils.spl):
 * unsigned index, out-of-bounds answers 0. Both return i64 per codegen's
 * RuntimeFuncSpec, never a bare u32 (upper x0 bits would be unspecified). */
int64_t  rt_arm_array_len_u32(SplArray* array);
int64_t  rt_arm_array_get_byte_u32(SplArray* array, int64_t idx);
int64_t  rt_array_get_text(SplArray* array, int64_t idx);
int64_t  rt_array_last(SplArray* array);
int8_t   rt_array_set(SplArray* array, int64_t idx, int64_t value);
int8_t   rt_array_set_text(SplArray* array, int64_t idx, int64_t value);
int8_t   rt_array_push(SplArray* array, int64_t value);
int8_t   rt_array_clear(SplArray* array);
/* Bulk element copy: dst[dst_off..dst_off+count] = src[src_off..src_off+count].
 * Returns count copied, -1 on out-of-bounds/invalid handle, 0 for count<=0. */
int64_t  rt_array_write_span(SplArray* dst, SplArray* src, int64_t dst_off,
                             int64_t src_off, int64_t count);
/* Bulk in-place VOLATILE fill: dst[dst_off..dst_off+count] = value, then a
 * full fence. Twin of Array.fill_span; same contract shape as write_span. */
int64_t  rt_array_fill_span(SplArray* dst, int64_t dst_off, int64_t count,
                            int64_t value);
int8_t   rt_array_push_i64_raw(SplArray* array, int64_t value);
int64_t  spl_wffi_call_i64_checked(int64_t fptr, int64_t args_value,
                                    int64_t nargs);
int64_t  spl_wffi_try_call_i64_out(int64_t fptr, int64_t args_value,
                                    int64_t nargs, int64_t* out_value);
int64_t  spl_wffi_call_i64_with_bytes_checked(int64_t fptr, int64_t prefix_args,
                                              int64_t bytes, int64_t offset,
                                              int64_t length, int64_t suffix_args);
int64_t  spl_wffi_call_i64_with_bytes(int64_t fptr, int64_t prefix_args,
                                      int64_t bytes, int64_t offset,
                                      int64_t length, int64_t suffix_args);
int64_t  spl_wffi_call_bool0_checked(int64_t fptr, int8_t* out_value);
int64_t  spl_wffi_call_bool1_checked(int64_t fptr, int64_t arg0,
                                     int8_t* out_value);
/* Negative count sentinel for rt_array_extend_i64: like any count < 0 it appends
 * all elements of src, and when dst is empty, layouts match, neither is a tuple,
 * and src is not RC-rooted, moves src's backing buffer into dst in O(1) by
 * swapping (data, cap, len) so dst assumes ownership without O(N) copying. */
#define RT_ARRAY_EXTEND_STEAL_EMPTY_DST (-2147483647LL)
int8_t   rt_array_extend_i64(int64_t dst, int64_t src, int64_t count); /* append count (<0 = all) elems of src onto dst */
int64_t  rt_array_get_i64_raw(SplArray* array, int64_t index);
/* Closure-invoking collection ops. rt_array_reduce takes `init` BEFORE the
 * closure, matching the interpreter's `reduce(init, func)`. */
int64_t  rt_array_map(SplArray* array, int64_t closure);
int64_t  rt_array_each(SplArray* array, int64_t closure);
int8_t   rt_seed_can_wrap_float_fold_v1(SplArray* array, int64_t init);
int64_t  rt_array_reduce(SplArray* array, int64_t init, int64_t closure);
/* Predicate-driven collection ops. `any`/`all` take the predicate as a REAL
 * operand -- the Rust runtime once declared them (array)-only and discarded it
 * silently (f835ee71522). The predicate-less spellings are separate symbols,
 * NOT defaulted arguments. */
int64_t  rt_array_filter(SplArray* array, int64_t closure);
int64_t  rt_array_find(SplArray* array, int64_t closure);
int64_t  rt_array_any(SplArray* array, int64_t closure);
int64_t  rt_array_all(SplArray* array, int64_t closure);
int64_t  rt_array_any_truthy(SplArray* array);
int64_t  rt_array_all_truthy(SplArray* array);
SplArray* rt_array_concat(SplArray* a, SplArray* b);
SplArray* rt_array_copy(SplArray* a);
SplArray* rt_array_repeat(int64_t value, int64_t count);
int64_t  rt_array_data_ptr(SplArray* array);
int64_t  rt_array_data_ptr_text(SplArray* array);
/* Strict bytes-basis accessors for the SimplePackedSpanV1 resolve (F2).
 * These never fall back to a scratch copy: len is -1 and ptr is 0 unless the
 * array is genuinely BYTES-backed. */
int64_t  rt_array_bytes_basis_len(SplArray* array);
int64_t  rt_array_bytes_basis_ptr(SplArray* array);
/* Checked transfer of inline signed integers from a registered boxed array.
 * Packed storage, noninteger elements and insufficient capacity return -22.
 * The caller keeps the source live and excludes concurrent mutation. */
int64_t  rt_array_i64_validate(int64_t value);
int64_t  rt_array_i64_copy_checked(int64_t value, int64_t* out, int64_t capacity);
/* Checked call-scoped byte transfer for owner-preserving foreign adapters.
 * Generic arrays must contain tagged integers in 0..255; packed byte arrays
 * are copied directly. Invalid owners and values return -22. */
int64_t  rt_array_bytes_validate(int64_t value);
int64_t  rt_array_bytes_copy_checked(int64_t value, uint8_t* out, int64_t capacity);
int64_t  rt_array_bytes_store_checked(int64_t value, const uint8_t* bytes, int64_t length);
int64_t  rt_array_header_ptr(SplArray* array);
int8_t   rt_array_set_len_known(int64_t header_ptr, int64_t len);
int8_t   rt_array_set_len_known_text(int64_t header_ptr, int64_t len);

/* ===== Hosted ROCm/HIP runtime ===== */

bool     rt_rocm_init(void);
bool     rt_rocm_shutdown(void);
bool     rt_rocm_is_available(void);
int64_t  rt_rocm_device_count(void);
int64_t  rt_rocm_device_get(int64_t id);
int64_t  rt_rocm_device_name(int64_t device);
int64_t  rt_rocm_device_memory(int64_t device);
int64_t  rt_rocm_device_identity(int64_t device);
bool     rt_rocm_set_device(int64_t device);
int64_t  rt_rocm_get_device(void);
int64_t  rt_rocm_malloc(int64_t size);
int64_t  rt_rocm_mem_alloc(int64_t size);
bool     rt_rocm_free(int64_t ptr);
bool     rt_rocm_mem_free(int64_t ptr);
bool     rt_rocm_memcpy_h2d(int64_t dst, int64_t src, int64_t size);
bool     rt_rocm_memcpy_htod(int64_t dst, int64_t src, int64_t size);
bool     rt_rocm_memcpy_d2h(int64_t dst, int64_t src, int64_t size);
bool     rt_rocm_memcpy_dtoh(int64_t dst, int64_t src, int64_t size);
bool     rt_rocm_memcpy_d2d(int64_t dst, int64_t src, int64_t size);
bool     rt_rocm_memset(int64_t ptr, int64_t value, int64_t size);
int64_t  rt_rocm_compile_hsaco(int64_t source);
int64_t  rt_rocm_module_load(int64_t source);
int64_t  rt_rocm_get_function(int64_t module, int64_t name);
int64_t  rt_rocm_kernel_get(int64_t module, int64_t name);
bool     rt_rocm_launch_kernel(int64_t function, int64_t grid_x, int64_t grid_y,
                              int64_t grid_z, int64_t block_x, int64_t block_y,
                              int64_t block_z, int64_t shared_mem, int64_t args);
bool     rt_rocm_unload_module(int64_t module);
bool     rt_rocm_synchronize(void);
int64_t  rt_rocm_create_stream(void);
bool     rt_rocm_destroy_stream(int64_t stream);
bool     rt_rocm_stream_synchronize(int64_t stream);
int64_t  rt_rocm_get_last_error(void);
int64_t  rt_engine2d_rocm_upload_pixels(int64_t dst, int64_t pixels, int64_t count);
int64_t  rt_engine2d_rocm_download_pixels(int64_t src, int64_t pixels, int64_t byte_size);
int64_t  rt_engine2d_rocm_upload_host_buf(int64_t dst, int64_t host_buf, int64_t byte_size);

int64_t  rt_bytes_u8_at(SplArray* array, int64_t idx);
int64_t  rt_array_u8_index_checked(SplArray* array, int64_t idx);
int64_t  rt_bytes_u32_le_at(SplArray* array, int64_t idx);
int64_t  rt_bytes_u64_le_at(SplArray* array, int64_t idx);
int8_t   rt_bytes_u8_set(SplArray* array, int64_t idx, int64_t value);

/* SimpleOS user-runtime syscall adapters. Byte-array owners stay live while
 * bounded temporary storage crosses the raw kernel syscall ABI. */
int64_t rt_simpleos_file_open_bytes(int64_t path, uint64_t flags);
int64_t rt_simpleos_file_read_bytes(uint64_t fd, int64_t out, uint64_t max_len);
int64_t rt_simpleos_file_write_bytes(uint64_t fd, int64_t data);
int64_t rt_simpleos_file_rename_bytes(int64_t old_path, int64_t new_path);
int64_t rt_simpleos_socket_bind_bytes(uint64_t fd, int64_t sockaddr);
int64_t rt_simpleos_socket_connect_bytes(uint64_t fd, int64_t sockaddr);
int64_t rt_simpleos_socket_send_bytes(uint64_t fd, int64_t data);
int64_t rt_simpleos_socket_recv_bytes(uint64_t fd, int64_t out, uint64_t max_len);
int8_t   rt_typed_bytes_u8_push(SplArray* array, int64_t value);
int64_t  rt_typed_bytes_u8_unchecked(SplArray* array, int64_t idx);
int64_t  rt_typed_bytes_u32_le_at(SplArray* array, int64_t idx);
int64_t  rt_typed_bytes_u64_le_at(SplArray* array, int64_t idx);
int64_t  rt_typed_bytes_u64_le_unchecked(SplArray* array, int64_t idx);
int8_t   rt_typed_bytes_u32_le_set(SplArray* array, int64_t idx, int64_t value);
int8_t   rt_typed_bytes_u64_le_set(SplArray* array, int64_t idx, int64_t value);
/* Hosted C provider's internal strict word index leaves; not in the common
 * compiler SFFI ABI until provider identity, panic and pure/seed parity are
 * admitted.  Existing permissive *_at contracts remain unchanged. */
int64_t  rt_typed_words_u32_checked_at(SplArray* array, int64_t idx);
int64_t  rt_typed_words_u64_checked_at(SplArray* array, int64_t idx);
int64_t  rt_typed_words_u32_at(SplArray* array, int64_t idx);
int8_t   rt_typed_words_u32_push(SplArray* array, int64_t value);
int8_t   rt_typed_words_u32_set(SplArray* array, int64_t idx, int64_t value);
int64_t  rt_typed_words_u64_at(SplArray* array, int64_t idx);
int8_t   rt_typed_words_u64_push(SplArray* array, int64_t value);
int8_t   rt_typed_words_u64_set(SplArray* array, int64_t idx, int64_t value);
int64_t  rt_typed_words_i64_at(SplArray* array, int64_t idx);
int8_t   rt_typed_words_i64_push(SplArray* array, int64_t value);
int8_t   rt_typed_words_i64_set(SplArray* array, int64_t idx, int64_t value);
void     rt_typed_words_byte_write_trap(void);
void     rt_trap_index_oob(int64_t array, int64_t index);
void     rt_trap_div_zero(int64_t is_modulo);
void     rt_trap_negative_exponent(void);
/* Packed [f64] lane (raw doubles in `data`); see runtime_native.c. */
double   rt_typed_f64_at(SplArray* array, int64_t idx);
int8_t   rt_typed_f64_set(SplArray* array, int64_t idx, double value);
int8_t   rt_typed_f64_push(SplArray* array, double value);
SplArray* rt_array_concat_checked(SplArray* a, SplArray* b, int64_t floats);
int8_t   rt_float_array_extend(SplArray* dst, SplArray* src, int64_t bits, int64_t word_hint);
double   rt_float_array_numeric_input(int64_t value, int64_t bits);
void     rt_typed_f64_store_type_trap(void);
int64_t  rt_typed_words_u64_raw_data_at(int64_t data_ptr, int64_t idx);
int8_t   rt_typed_words_u64_store_known_data_at(
    int64_t header_ptr,
    int64_t data_ptr,
    int64_t idx,
    int64_t value);
int64_t  rt_tuple_new(int64_t len);
int8_t   rt_tuple_set(int64_t tuple, int64_t idx, int64_t value);
int64_t  rt_tuple_get(int64_t tuple, int64_t idx);
int64_t  rt_tuple_len(int64_t tuple);
int64_t rt_path_parent(const uint8_t* path_ptr, int64_t path_len);
int64_t rt_path_absolute(const uint8_t* path_ptr, uint64_t path_len);
int64_t rt_path_filename(int64_t path_value);
int64_t  rt_path_extension(int64_t path_value);
int64_t  rt_http_get(int64_t url);
int64_t  rt_http_request(int64_t method, int64_t url, int64_t headers, int64_t body);
int64_t  rt_http_request_v2(int64_t method, int64_t url, int64_t headers,
                            int64_t body, int64_t timeout_ms);
int64_t  rt_win_https_get_bounded_v1(int64_t url, int64_t address, int64_t headers,
                                    int64_t timeout_ms, int64_t max_body);
int64_t  rt_http_download(int64_t url, int64_t output_path);
int64_t  rt_io_tcp_socket_create(int64_t family);
int64_t  rt_io_tcp_bind(int64_t addr);
bool     rt_io_tcp_bind_fd(int64_t fd, int64_t addr);
bool     rt_io_tcp_listen(int64_t fd, int64_t backlog);
int64_t  rt_io_tcp_accept(int64_t fd);
int64_t  rt_io_tcp_accept_timeout(int64_t fd, int64_t timeout_ms);
int64_t  rt_io_tcp_connect(int64_t addr);
int64_t  rt_io_tcp_connect_timeout(int64_t addr, int64_t timeout_ms);
int64_t  rt_io_tcp_connect_start(int64_t addr);
int64_t  rt_io_tcp_connect_poll(int64_t fd);
int64_t  rt_io_tcp_read(int64_t fd, int64_t size);
int64_t  rt_io_tcp_read_line(int64_t fd);
int64_t  rt_io_tcp_drain_line(int64_t fd);
int64_t  rt_io_tcp_write(int64_t fd, int64_t data);
int64_t  rt_io_socket_send_nosigpipe(int64_t fd, int64_t data);
int64_t  rt_io_tcp_write_text(int64_t fd, int64_t text);
int64_t  rt_io_tcp_write_bytes(int64_t fd, int64_t data);
bool     rt_io_tcp_flush(int64_t fd);
int64_t  rt_io_tcp_probe_peer(int64_t fd);  /* 0=Alive 1=Closed 2=DataPending 3=Unsupported */
bool     rt_io_tcp_close(int64_t fd);
int64_t  rt_io_tcp_local_addr(int64_t fd);
int64_t  rt_io_tcp_peer_addr(int64_t fd);
bool     rt_io_tcp_set_nonblocking(int64_t fd, bool enabled);
bool     rt_io_tcp_set_nodelay(int64_t fd, bool enabled);
bool     rt_io_tcp_set_reuseport(int64_t fd, bool enabled);
bool     rt_io_tcp_set_reuseaddr(int64_t fd, bool enabled);
bool     rt_io_tcp_set_read_timeout(int64_t fd, int64_t timeout_ms);
bool     rt_io_tcp_set_write_timeout(int64_t fd, int64_t timeout_ms);
bool     rt_io_tcp_shutdown(int64_t fd, int64_t how);
int64_t  rt_io_udp_bind(int64_t addr);
int64_t  rt_io_udp_recv_from(int64_t fd, int64_t size);
int64_t  rt_io_udp_send_to(int64_t fd, int64_t data, int64_t addr);
bool     rt_io_udp_connect(int64_t fd, int64_t addr);
int64_t  rt_io_udp_send(int64_t fd, int64_t data);
int64_t  rt_io_udp_recv(int64_t fd, int64_t size);
int64_t  rt_io_udp_local_addr(int64_t fd);
bool     rt_io_udp_set_broadcast(int64_t fd, bool enabled);
bool     rt_io_udp_set_read_timeout(int64_t fd, int64_t timeout_ms);
bool     rt_io_udp_set_nonblocking(int64_t fd, bool enabled);
bool     rt_io_udp_set_multicast_loop(int64_t fd, bool enabled);
bool     rt_io_udp_join_multicast(int64_t fd, int64_t multicast_addr);
bool     rt_io_udp_leave_multicast(int64_t fd, int64_t multicast_addr);
bool     rt_io_udp_close(int64_t fd);
int64_t  rt_http_client_create(void);
bool     rt_http_client_set_timeout(int64_t client, int64_t timeout_ms);
int64_t  rt_http_client_request(int64_t client, int64_t method, int64_t url,
                                int64_t headers, int64_t body);
void     rt_http_client_destroy(int64_t client);
int64_t  rt_gui_get_glyph_8x16(int32_t codepoint);
int64_t  rt_jit_cleanup(int64_t handle);
int64_t  rt_enum_new(int32_t enum_id, int32_t discriminant, int64_t payload);
int64_t  rt_enum_new_none(int32_t enum_id, int32_t discriminant, int64_t payload);
int64_t  rt_enum_new_raw_f64(int32_t enum_id, int32_t discriminant, int64_t payload);
int64_t  rt_enum_id(int64_t value);
int64_t  rt_enum_discriminant(int64_t value);
int64_t  rt_enum_payload(int64_t value);
int64_t  rt_enum_payload_tagged(int64_t value);
/* Register enum `enum_id`'s compiler-generated render function
 * (`__enum_to_text_*`: enum handle -> text); first registration wins. */
void     rt_enum_register_renderer(int32_t enum_id, int64_t (*render)(int64_t));
/* Register a record/struct/class pointer and its compiler-generated render
 * function (`__record_to_text_*`: (word, depth) -> text) when crossing into
 * dynamic `any`; first registration for a nominal type id wins. */
void     rt_struct_register_any_renderer(int64_t value, int64_t type_id, int64_t (*render)(int64_t, int64_t));
/* Free a compiler-proven dropped enum box; refuses (0) shared/scoped boxes. */
int64_t  rt_enum_release_fresh(int64_t value);
/* Free a caller-owned enum box (never its payload), session/scope-owned too;
 * refuses (0) unit singletons, interned boxes and non-enums. */
int64_t  rt_enum_box_free(int64_t value);
int64_t  rt_option_release_local(int64_t value);
/* Free a compiler-proven dropped HeapFloat box; refuses (0) non-float/scoped/rc-rooted boxes. */
int64_t  rt_float_release_fresh(int64_t value);
/* Free a compiler-proven dropped boxed numeric leaf (RtCoreFloat, RtCoreWideInt,
 * or RtCoreUInt); refuses (0) non-numeric, unregistered, scoped, or rc-rooted boxes. */
int64_t  rt_boxed_number_release_fresh(int64_t value);
int64_t  rt_float_release_fresh_unless_returned(int64_t token, int64_t result);
int64_t  rt_float_unscoped_token(int64_t value);
/* Formation probe for heap-typed enum/Option payloads at fail-closed
 * handoffs: 1 for a tagged or raw/untagged class reference outside the zero
 * page. This is a FORMATION check, not liveness -- see runtime_native.c. */
int8_t   rt_heap_ref_wellformed(int64_t value);
int8_t   rt_heap_ref_registered_c(int64_t value);
#if defined(SIMPLE_CORE_C_STANDALONE) && SIMPLE_CORE_C_STANDALONE
/* Standalone Core-C has no Rust union owner for this public ABI. */
int8_t   rt_heap_ref_registered(int64_t value);
#endif
int64_t  rt_closure_new(int64_t func_ptr, int64_t capture_count);
int64_t  rt_core_closure_new_native_i64_0_v1(int64_t func_ptr, int64_t capture_count, int64_t pool_abi);
int64_t  rt_pool_native_i64_0_abi_v1(void);
int64_t  rt_closure_returns_native_i64_0_v1(int64_t closure);
int64_t  rt_closure_set_capture(int64_t closure, int64_t index, int64_t value);
int64_t  rt_closure_get_capture(int64_t closure, int64_t index);
int64_t  rt_closure_func_ptr(int64_t closure);
int64_t  rt_closure_set_boundary_facts(int64_t closure, int64_t facts);
int64_t  rt_closure_release_fresh(int64_t closure);
int64_t  rt_closure_unscoped(int64_t closure);
int64_t  rt_closure_boundary_facts(int64_t closure);
int64_t  rt_closure_new_text_borrow(int64_t func_ptr, int64_t capture_count, int64_t word);
/* Seed Cranelift width adapters for the four legacy closure calls whose public
 * C signatures differ. V1 is immutable. This table describes closure calls
 * only; it does not admit a runtime provider or establish ownership of text. */
typedef struct {
    int64_t (*create)(int64_t func_ptr, uint32_t capture_count);
    int64_t (*create_text_borrow)(int64_t func_ptr, uint32_t capture_count, int64_t word);
    uint8_t (*set_capture)(int64_t closure, uint32_t index, int64_t value);
    int64_t (*get_capture)(int64_t closure, uint32_t index);
} RtSeedClosureAbiV1;
const RtSeedClosureAbiV1* rt_seed_closure_abi_v1(void);

/* C-owned layout constants (reloc-free .rodata) for pinned closure capture
 * reads. Keeps RtCoreClosure field offsets independent of Rust codegen while
 * preserving C registry membership (rt_seed_closure_st_recent_v1) and bounds. */
typedef struct {
    uint32_t abi_version;
    uint32_t struct_size;
    uint64_t heap_tag_mask;
    uint64_t heap_tag_value;
    uint32_t kind_offset;
    uint32_t count_offset;
    uint32_t captures_offset;
    uint8_t closure_kind;
    uint8_t count_is_64bit;
    uint8_t st_recent_len;
    uint8_t has_single_threaded;
} RtSeedClosureLayoutV1;
extern const RtSeedClosureLayoutV1 rt_seed_closure_layout_v1;

int64_t  rt_closure_borrows_text(int64_t closure, int64_t requested);
int64_t  rt_closure_retain(int64_t closure);
int64_t  rt_closure_release(int64_t closure);
int8_t   rt_enum_check_discriminant(int64_t value, int64_t expected);
int8_t   rt_enum_check_variant(int64_t value, int64_t expected_enum_id, int64_t expected_discriminant);
int8_t   rt_try_is_absent(int64_t value, int64_t expected_enum_id, int64_t err_discriminant);
int64_t  rt_hash_text(int64_t value);
int64_t  rt_index_get(int64_t collection, int64_t idx);
int64_t  rt_get(int64_t collection, int64_t idx);
int8_t   rt_index_set(int64_t collection, int64_t idx, int64_t value);
int64_t  rt_string_eq(int64_t left, int64_t right);
int64_t  rt_native_eq(int64_t left, int64_t right);
int64_t  rt_value_eq(int64_t left, int64_t right);
int64_t  rt_native_neq(int64_t left, int64_t right);
/* Ordering counterpart of rt_native_eq (strcmp-style signed result). Backs the
 * codegen `<`/`<=`/`>`/`>=` arm when neither operand is statically typed. */
int64_t  rt_native_cmp(int64_t left, int64_t right);
/* OrderedMap key comparison: 2 means unsupported erased key representation. */
int64_t  spl_ordered_key_cmp(int64_t left, int64_t right);
int64_t  spl_erased_key_hash(int64_t value);
int64_t  spl_collection_capture_begin(int64_t target);
int64_t  spl_collection_capture_note_size(int64_t site, int64_t target, int64_t size);
int64_t  spl_collection_capture_note_lookup(int64_t site, int64_t target, int64_t found);
int64_t  spl_collection_capture_note_materialization(int64_t site, int64_t target);
int64_t  spl_collection_capture_note_hash_probe(int64_t site, int64_t target, int64_t probes, int64_t collisions);
int64_t  spl_collection_capture_note_filter(int64_t site, int64_t target, int64_t evaluated, int64_t accepted);
int64_t  spl_collection_capture_note_loop(int64_t site, int64_t target, int64_t trips);
int64_t  spl_collection_capture_finish(void);
int64_t  spl_collection_capture_abort(void);
int64_t  rt_text_eq_any(int64_t left, int64_t right);
int64_t  rt_slice(int64_t value, int64_t start, int64_t end, int64_t step);
int64_t  rt_slice_text_bytes(int64_t value, int64_t start, int64_t end, int64_t step);
int64_t  rt_string_slice_fresh(int64_t value, int64_t start, int64_t end, int64_t step);
int64_t  rt_string_count(int64_t value, int64_t delimiter);
int64_t  rt_string_starts_with(int64_t value, int64_t prefix);
int64_t  rt_string_ends_with(int64_t value, int64_t suffix);
int64_t  rt_string_find(int64_t value, int64_t needle);
int64_t  rt_text_find(int64_t value, int64_t needle, int64_t start);
int64_t  rt_string_rfind(int64_t value, int64_t needle);
int64_t  rt_string_to_lower(int64_t value);
int64_t  rt_string_to_upper(int64_t value);
int64_t  rt_string_to_float(int64_t value);
int64_t  rt_char_from_code(int64_t code);
int64_t  rt_char_to_string(int64_t value);
int64_t  rt_any_cast_float_checked(int64_t value, int64_t bits);
int64_t  text_dot_from_char_code(int64_t code);
int64_t  rt_string_split(int64_t value, int64_t delimiter);
int64_t  rt_string_split_limit(int64_t value, int64_t delimiter, int64_t limit);
int64_t  rt_string_join(int64_t array, int64_t separator);
int8_t   rt_contains(int64_t collection, int64_t value);
int64_t  rt_unwrap_or_self(int64_t value);
int64_t  rt_option_float_bits(int64_t value);
int64_t  rt_option_float_tagged(int64_t value);
int64_t  rt_option_float_tag(int64_t value);
int64_t  rt_option_float_pack(int64_t cached, int64_t tag, double value);
int64_t  rt_float_option_release_word(int64_t value);
int64_t  rt_box_flat_i64_option_for_any(int64_t raw);
int64_t  rt_box_flat_bool_option_for_any(int64_t raw);
int64_t  rt_box_flat_f64_option_for_any(int64_t raw);
int64_t  rt_box_tagged_option_for_any(int64_t v);
int64_t  rt_unwrap_or_value(int64_t value, int64_t default_val);
int64_t  rt_unwrap_or_else(int64_t value, int64_t closure_value);
int64_t  rt_unwrap_or_trap(int64_t value);
int64_t  rt_unwrap_or_trap_tagged(int64_t value);

/* Codegen-emitted entry points recovered 2026-08-21 -- see
 * doc/08_tracking/bug/c_runtime_missing_83_codegen_runtime_symbols_2026-08-21.md
 * Names marked NAMED TRAP abort with their own name instead of being an
 * undefined symbol whose GOT slot stays zero. */
void     rt_trap_unimplemented(const char *symbol);
int64_t  rt_option_some(int64_t payload);
int64_t  rt_option_none(void);
int64_t  rt_result_ok(int64_t payload);
int64_t  rt_result_err(int64_t payload);
int64_t  rt_try_unwrap(int64_t value);
int64_t  rt_union_wrap(int64_t value, int64_t type_index);
int64_t  rt_union_discriminant(int64_t value);
int64_t  rt_union_payload(int64_t value);
int64_t  rt_pattern_test(int64_t subject);   /* NAMED TRAP */
int64_t  rt_pattern_bind(int64_t subject);   /* NAMED TRAP */
int64_t  rt_enum_unit(int64_t discriminant); /* NAMED TRAP */
int64_t  rt_enum_with(int64_t payload);      /* NAMED TRAP */
int64_t  rt_gpu_barrier(void);               /* NAMED TRAP */
int64_t  rt_gpu_mem_fence(void);             /* NAMED TRAP */
int64_t  rt_gpu_global_id(int64_t a);  /* NAMED TRAP */
int64_t  rt_gpu_global_size(int64_t a);  /* NAMED TRAP */
int64_t  rt_gpu_group_id(int64_t a);  /* NAMED TRAP */
int64_t  rt_gpu_local_id(int64_t a);  /* NAMED TRAP */
int64_t  rt_gpu_local_size(int64_t a);  /* NAMED TRAP */
int64_t  rt_gpu_num_groups(int64_t a);  /* NAMED TRAP */
int64_t  rt_gpu_shared_alloc(int64_t a);  /* NAMED TRAP */
int64_t  rt_gpu_atomic_add(int64_t a, int64_t b);  /* NAMED TRAP */
int64_t  rt_gpu_atomic_add_i64(int64_t a, int64_t b);  /* NAMED TRAP */
int64_t  rt_gpu_atomic_sub(int64_t a, int64_t b);  /* NAMED TRAP */
int64_t  rt_gpu_atomic_sub_i64(int64_t a, int64_t b);  /* NAMED TRAP */
int64_t  rt_gpu_atomic_and(int64_t a, int64_t b);  /* NAMED TRAP */
int64_t  rt_gpu_atomic_and_i64(int64_t a, int64_t b);  /* NAMED TRAP */
int64_t  rt_gpu_atomic_or(int64_t a, int64_t b);  /* NAMED TRAP */
int64_t  rt_gpu_atomic_or_i64(int64_t a, int64_t b);  /* NAMED TRAP */
int64_t  rt_gpu_atomic_xor(int64_t a, int64_t b);  /* NAMED TRAP */
int64_t  rt_gpu_atomic_xor_i64(int64_t a, int64_t b);  /* NAMED TRAP */
int64_t  rt_gpu_atomic_min(int64_t a, int64_t b);  /* NAMED TRAP */
int64_t  rt_gpu_atomic_min_i64(int64_t a, int64_t b);  /* NAMED TRAP */
int64_t  rt_gpu_atomic_max(int64_t a, int64_t b);  /* NAMED TRAP */
int64_t  rt_gpu_atomic_max_i64(int64_t a, int64_t b);  /* NAMED TRAP */
int64_t  rt_gpu_atomic_exchange(int64_t a, int64_t b);  /* NAMED TRAP */
int64_t  rt_gpu_atomic_xchg_i64(int64_t a, int64_t b);  /* NAMED TRAP */
int64_t  rt_gpu_atomic_cmpxchg_i64(int64_t a, int64_t b, int64_t c);  /* NAMED TRAP */
int8_t   rt_is_none(int64_t value);
int8_t   rt_is_none_variant(int64_t value);
int8_t   rt_is_some(int64_t value);
/* `.?` presence: nil/None or an EMPTY array/dict/string is absent. */
int8_t   rt_is_present(int64_t value);
double   rt_math_pow(double base, double exponent);
/* Core-C-only lane twins of Rust-runtime-only kernels (runtime_native.c; see
 * the block beside rt_array_pop and doc/08_tracking/bug/
 * core_c_bootstrap_runtime_lane_missing_rt_utf8_math_array_symbols_2026-09-13.md).
 * The byte arguments are tagged RuntimeValues, not pointers. */
double   rt_math_sqrt(double x);
double   rt_math_exp(double x);
double   rt_math_cbrt(double x);
double   rt_math_sin(double x);
double   rt_math_cos(double x);
double   rt_math_tan(double x);
double   rt_math_hypot(double x, double y);
double   rt_math_fma(double x, double y, double z);
int64_t  rt_f64_to_bits(double value);
/* IEEE-754 minNum/maxNum (fmin/fmax), matching Rust f64::min / f64::max. */
double   rt_math_min(double a, double b);
double   rt_math_max(double a, double b);
/* Rust f64::round (half away from zero = C round) and f64::abs. */
double   rt_math_round(double x);
double   rt_math_abs(double x);
int64_t  rt_utf8_count_codepoints(int64_t bytes_value);
int8_t   rt_utf8_validate(int64_t bytes_value);
int64_t  rt_utf8_find_invalid(int64_t bytes_value);
int64_t  rt_numeric_dot_f64(int64_t lhs_value, int64_t rhs_value);
int64_t  rt_numeric_sum_f64(int64_t array_value);
int64_t  rt_array_sorted(int64_t receiver);
void     rt_gui_present_html(int64_t tagged_html);
void     rt_gui_begin_session(void);
void     rt_gui_session_present_html(int64_t tagged_html);
int64_t  rt_gui_poll_event(void);
void     rt_gui_end_session(void);
/* Removes and RETURNS the element at `index` (tagged). NIL for a non-array
 * receiver or an out-of-range index; a negative index is out of range here,
 * it does NOT count from the end. */
int64_t  rt_array_remove(int64_t array_value, int64_t index);
int8_t   rt_array_insert(int64_t array_value, int64_t index, int64_t value);
/* Tagged array index or dictionary key; returns the removed element/value. */
int64_t  rt_collection_remove(int64_t receiver, int64_t key);
int64_t  rt_dict_new(int64_t cap_hint);
/* Borrowed scope Dict<text, nonnegative i64>; -1 = refused/stale/invalid, -2 = lock busy. */
#define RT_DICT_SCOPE_READ_BUSY_V1 (-2)
int64_t rt_dict_scope_read_bound_v1(void);
int64_t rt_dict_scope_read_owner_v1(int64_t dict, int64_t fuel);
int64_t rt_dict_scope_read_epoch_v1(int64_t dict, int64_t owner, int64_t fuel);
int64_t rt_dict_scope_read_meta_v1(int64_t dict, int64_t owner, int64_t epoch, int64_t field, int64_t fuel);
int64_t rt_dict_scope_read_slot_v1(int64_t dict, int64_t owner, int64_t epoch, int64_t slot, int64_t field, int64_t byte_index, int64_t fuel);
int64_t  rt_dict_get(int64_t dict, int64_t key);
int64_t  rt_dict_copy(int64_t dict);
int8_t   rt_dict_set(int64_t dict, int64_t key, int64_t value);
/* Overwrite/insert an entry and release the replaced boxed numeric leaf
 * (RtCoreFloat/RtCoreWideInt/RtCoreUInt). Caller MUST prove no live alias to
 * the overwritten value exists; rt_dict_set stays alias-safe. */
int8_t   rt_dict_set_release_fresh_num(int64_t dict, int64_t key, int64_t value);
int8_t   rt_dict_contains(int64_t dict, int64_t key);
int8_t   rt_dict_remove(int64_t dict, int64_t key); /* legacy boolean result */
/* Remove an entry and release its boxed numeric leaf when unaliased. */
int8_t   rt_dict_remove_release_fresh_num(int64_t dict, int64_t key);
int64_t  rt_dict_len(int64_t dict);
int8_t   rt_dict_insert(int64_t dict, int64_t key, int64_t value);
int64_t  rt_dict_get_i64_raw(int64_t dict, int64_t key);
int8_t   rt_dict_set_i64_raw(int64_t dict, int64_t key, int64_t value);
int64_t  rt_string_repeat(int64_t value, int64_t count);
int64_t  rt_string_is_digit(int64_t value);
int64_t  rt_string_is_alpha(int64_t value);
int64_t  rt_string_is_alnum(int64_t value);
int64_t  rt_string_is_whitespace(int64_t value);
int64_t  rt_string_char_count(int64_t value);
int64_t  rt_string_to_digit(int64_t value);
int64_t  rt_string_capitalize(int64_t value);
int64_t  rt_string_swapcase(int64_t value);
int64_t  rt_string_title(int64_t value);
int64_t  rt_string_chomp(int64_t value);
int64_t  rt_string_trim_start_matches(int64_t value, int64_t pattern);
int64_t  rt_string_trim_end_matches(int64_t value, int64_t pattern);
int64_t  rt_string_remove_prefix(int64_t value, int64_t prefix);
int64_t  rt_string_remove_suffix(int64_t value, int64_t suffix);
int64_t  rt_string_squeeze(int64_t value, int64_t set);
int64_t  rt_string_replace_first(int64_t value, int64_t pattern, int64_t replacement);
int64_t  rt_string_pad_left(int64_t value, int64_t width, int64_t pad);
int64_t  rt_string_pad_right(int64_t value, int64_t width, int64_t pad);
int64_t  rt_string_center(int64_t value, int64_t width, int64_t pad);
int64_t  rt_string_zfill(int64_t value, int64_t width);
int64_t  rt_string_find_all(int64_t value, int64_t needle);
int64_t  rt_string_substr(int64_t value, int64_t start, int64_t length);
int64_t  rt_string_substr_from(int64_t value, int64_t start);
int64_t  rt_reverse(int64_t receiver);
int64_t  rt_reverse_mut(int64_t receiver);
int64_t  rt_sort(int64_t receiver);
int64_t  rt_take(int64_t receiver, int64_t n);
int64_t  rt_drop(int64_t receiver, int64_t n);
int64_t  rt_string_sorted(int64_t value);
int64_t  rt_string_partition(int64_t value, int64_t sep);
int64_t  rt_string_rpartition(int64_t value, int64_t sep);
int64_t  rt_string_replace(int64_t value, int64_t old_value, int64_t new_value);
int64_t  rt_string_trim(int64_t value);
int64_t  rt_string_trim_start(int64_t value);
int64_t  rt_string_trim_end(int64_t value);
int64_t  rt_cli_run_file(int64_t path, int64_t args, uint8_t gc_log, uint8_t gc_off);
int64_t  rt_cli_run_tests(int64_t args, int64_t gc_log, int64_t gc_off);
int64_t  rt_compile_to_native(int64_t source_path, int64_t output_path);
int64_t  rt_compile_to_native_with_opt(int64_t source_path, int64_t output_path, int64_t opt_level);
int64_t  rt_string_to_int(int64_t value);
int64_t  rt_string_to_int_lenient(int64_t value);
int64_t  rt_to_int_dynamic(int64_t value);
int64_t  rt_any_to_int(int64_t value);
int64_t  rt_any_to_int_opt(int64_t value);
int64_t  rt_any_cast_int(int64_t value);
int64_t  rt_any_cast_int_checked(int64_t value, int64_t target);
void     rt_print_str(const uint8_t* ptr, uint64_t len);
void     rt_println_str(const uint8_t* ptr, uint64_t len);
void     rt_eprint_str(const uint8_t* ptr, uint64_t len);
void     rt_eprintln_str(const uint8_t* ptr, uint64_t len);
void     rt_print_value(int64_t value);
void     rt_value_print(int64_t value);
void     rt_println_value(int64_t value);
void     rt_value_println(int64_t value);
void     serial_println(int64_t value);
void     rt_eprint_value(int64_t value);
void     rt_eprintln_value(int64_t value);
void     rt_print_err(int64_t msg);        /* stderr, no newline (sffi/diag.spl) */
void     rt_debug_exit_success(void);      /* hosted: flush + exit(0) */
int64_t  rt_perf_dump_sdn(void);           /* text; empty table in native lanes */

/* ===== Output ===== */

void     spl_print(const char* s);
void     spl_println(const char* s);
void     spl_print_i64(int64_t n);
void     spl_print_f64(double f);

/* ===== Formatting ===== */

char*    spl_i64_to_str(int64_t n);
char*    spl_f64_to_str(double f);

/* ===== Bit-cast Helpers (f64 <-> i64 for DynLoader) ===== */

int64_t  spl_f64_to_bits(double f);
double   spl_bits_to_f64(int64_t bits);
int64_t  spl_str_ptr(const char* s);           /* cast text pointer to i64 */

char*    spl_sprintf(const char* fmt, ...);

/* ===== Process ===== */

/* Owned-process capsule ABI. Lost from this header by the tree-wipe restore
 * ae55a746719 together with src/runtime/runtime_process_owned.c; restored
 * verbatim from f11bd8f0d6b. */
/* Versioned receipt for the runtime-owned bounded process capsule.  Slot and
 * generation are the capability; PID and start identity are witnesses. */
#define RT_OWNED_PROCESS_RECEIPT_VERSION 1
typedef struct RtOwnedProcessReceipt {
    uint64_t version;
    uint64_t slot;
    uint64_t generation;
    int64_t pid;
    int64_t process_group_id;
    uint64_t start_identity;
    uint64_t stdout_bytes_seen;
    uint64_t stderr_bytes_seen;
    uint64_t stdout_bytes_kept;
    uint64_t stderr_bytes_kept;
    int64_t exit_code;
    int32_t timed_out;
    int32_t term_sent;
    int32_t kill_sent;
    int32_t identity_revalidated;
    int32_t reaped;
    int32_t stdout_truncated;
    int32_t stderr_truncated;
    int32_t runtime_error;
} RtOwnedProcessReceipt;

#define RT_OWNED_PROCESS_CANCEL_RECEIPT_VERSION 1
typedef struct RtOwnedProcessCancelReceipt {
    uint64_t version;
    uint64_t slot;
    uint64_t generation;
    int64_t pid;
    uint64_t start_identity;
    int32_t accepted;
    int32_t term_sent;
    int32_t runtime_error;
} RtOwnedProcessCancelReceipt;

/* Async identity-owned process lease.  The random token is authority; the
 * diagnostic PID fields returned after start/termination are not. */
#define RT_OWNED_PROCESS_ASYNC_VERSION 2
/* UCRT has no ESTALE. Windows lease receipts use this stable stale-authority
 * error value; it is independent of native GetLastError values. */
#define RT_OWNED_PROCESS_WINDOWS_STALE_ERROR 116
#define RT_OWNED_PROCESS_INPUT_VERSION 3
#define RT_OWNED_PROCESS_OPAQUE_V3_VERSION 1
#define RT_OWNED_PROCESS_OBSERVATION_ADAPTER_VERSION 1
#define RT_PROCESS_OBSERVATION_CAP_LIFECYCLE          (1ULL << 0)
#define RT_PROCESS_OBSERVATION_CAP_PID                (1ULL << 1)
#define RT_PROCESS_OBSERVATION_CAP_DIRECT_CHILD_RUSAGE (1ULL << 2)
#define RT_PROCESS_OBSERVATION_CAP_CANCELLATION       (1ULL << 3)
#define RT_PROCESS_OBSERVATION_CAP_INDEPENDENT_CAPTURE (1ULL << 4)
#define RT_PROCESS_OBSERVATION_CAP_REQUIRED \
    (RT_PROCESS_OBSERVATION_CAP_LIFECYCLE | \
     RT_PROCESS_OBSERVATION_CAP_PID | \
     RT_PROCESS_OBSERVATION_CAP_DIRECT_CHILD_RUSAGE | \
     RT_PROCESS_OBSERVATION_CAP_CANCELLATION | \
     RT_PROCESS_OBSERVATION_CAP_INDEPENDENT_CAPTURE)
#define RT_OWNED_PROCESS_MAX_INPUT_BYTES (16U * 1024U * 1024U)
typedef struct RtOwnedProcessTokenV2 {
    uint64_t high;
    uint64_t low;
} RtOwnedProcessTokenV2;

typedef struct RtOwnedProcessStartReceiptV2 {
    uint64_t version;
    int32_t accepted;
    int32_t runtime_error;
} RtOwnedProcessStartReceiptV2;

/* V3 atomically copies one bounded immutable byte sequence into the process
 * lease.  The runtime owns delivery and closes child stdin exactly once; no
 * PID is returned as authority. */
typedef struct RtOwnedProcessInputReceiptV3 {
    uint64_t version;
    uint8_t input_sha256[32];
    uint64_t input_bytes_accepted;
    uint64_t input_bytes_written;
    int32_t stdin_closed;
    int32_t terminal;
    int32_t reaped;
    int32_t runtime_error;
} RtOwnedProcessInputReceiptV3;

typedef struct RtOwnedProcessPollReceiptV2 {
    uint64_t version;
    int32_t live;
    int32_t terminal;
    int32_t cancel_requested;
    int32_t timed_out;
    int32_t term_sent;
    int32_t kill_sent;
    int32_t reaped;
    int32_t stdout_truncated;
    int32_t stderr_truncated;
    uint64_t stdout_bytes_seen;
    uint64_t stderr_bytes_seen;
    uint64_t stdout_bytes_kept;
    uint64_t stderr_bytes_kept;
    /* Bytes copied into the caller buffers by this poll.  These are distinct
     * from retained bytes: an observer with a zero-sized buffer consumes none. */
    uint64_t stdout_bytes_delivered;
    uint64_t stderr_bytes_delivered;
    int32_t runtime_error;
} RtOwnedProcessPollReceiptV2;

typedef struct RtOwnedProcessResultV2 {
    uint64_t version;
    int64_t pid;
    int64_t process_group_id;
    uint64_t start_identity;
    int64_t exit_code;
    int32_t timed_out;
    int32_t cancel_requested;
    int32_t term_sent;
    int32_t kill_sent;
    int32_t identity_revalidated;
    int32_t reaped;
    int32_t stdout_truncated;
    int32_t stderr_truncated;
    uint64_t stdout_bytes_seen;
    uint64_t stderr_bytes_seen;
    uint64_t stdout_bytes_kept;
    uint64_t stderr_bytes_kept;
    int32_t runtime_error;
} RtOwnedProcessResultV2;

/* Additive observation receipt. Unlike the lifecycle result above, these
 * quantities are optional provider evidence and retain their exact meaning.
 * peak_direct_child_rss_bytes is wait4(2) ru_maxrss converted to bytes; it is
 * never aggregate tree RSS. Tree charge/job commit fields remain zero until a
 * provider marks them available in evidence_flags. */
#define RT_OWNED_PROCESS_OBSERVATION_VERSION 2
#define RT_PROCESS_EVIDENCE_DIRECT_CHILD_RUSAGE (1ULL << 0)
#define RT_PROCESS_EVIDENCE_TREE_CHARGE         (1ULL << 1)
#define RT_PROCESS_EVIDENCE_TREE_PIDS           (1ULL << 2)
#define RT_PROCESS_EVIDENCE_SAMPLED_TREE        (1ULL << 3)
#define RT_PROCESS_EVIDENCE_OUTPUT_EOF          (1ULL << 4)
typedef struct RtOwnedProcessObservationV1 {
    uint64_t version;
    uint64_t evidence_flags;
    int64_t user_cpu_ms;
    int64_t system_cpu_ms;
    int64_t peak_direct_child_rss_bytes;
    int64_t peak_tree_charge_bytes;
    int64_t io_read_bytes;
    int64_t io_write_bytes;
    int64_t pids_peak;
    int64_t termination_signal;
    int32_t runtime_error;
} RtOwnedProcessObservationV1;

#define RT_OWNED_PROCESS_LIMITS_VERSION 2
#define RT_OWNED_PROCESS_OBSERVATION_V2_VERSION 3
#define RT_PROCESS_LIMIT_VIOLATION_PROCESS_MEMORY  (1ULL << 0)
#define RT_PROCESS_LIMIT_VIOLATION_JOB_MEMORY      (1ULL << 1)
#define RT_PROCESS_LIMIT_VIOLATION_ACTIVE_PROCESS  (1ULL << 2)
#define RT_PROCESS_LIMIT_VIOLATION_CPU_TIME        (1ULL << 3)
#define RT_PROCESS_LIMIT_VIOLATION_WALL_TIMEOUT    (1ULL << 4)
#define RT_PROCESS_LIMIT_VIOLATION_EXTERNAL_CANCEL (1ULL << 5)
#define RT_PROCESS_LIMIT_VIOLATION_ABNORMAL_EXIT   (1ULL << 6)
#define RT_PROCESS_APPLIED_LIMIT_PROCESS_MEMORY    (1ULL << 0)
#define RT_PROCESS_APPLIED_LIMIT_JOB_MEMORY        (1ULL << 1)
#define RT_PROCESS_APPLIED_LIMIT_ACTIVE_PROCESS    (1ULL << 2)
#define RT_PROCESS_APPLIED_LIMIT_CPU_TIME          (1ULL << 3)
#define RT_PROCESS_APPLIED_LIMIT_KILL_ON_CLOSE     (1ULL << 4)
#define RT_PROCESS_APPLIED_LIMIT_FDS               (1ULL << 5)
typedef struct RtOwnedProcessLimitsV2 {
    uint64_t version;
    int64_t max_process_memory_bytes;
    int64_t max_job_memory_bytes;
    int64_t max_active_processes;
    int64_t max_cpu_ms;
    int64_t max_fds;
    int64_t cancel_after_ms;
} RtOwnedProcessLimitsV2;

typedef struct RtOwnedProcessObservationV2 {
    uint64_t version;
    uint64_t evidence_flags;
    int64_t user_cpu_ms;
    int64_t system_cpu_ms;
    int64_t peak_direct_child_rss_bytes;
    int64_t peak_tree_charge_bytes;
    int64_t io_read_bytes;
    int64_t io_write_bytes;
    int64_t pids_peak;
    int64_t termination_signal;
    int32_t runtime_error;
    uint64_t limit_violations;
    int64_t total_processes;
    int64_t active_processes_at_exit;
    uint64_t applied_limits_mask;
} RtOwnedProcessObservationV2;

int64_t  spl_shell(const char* cmd);
char*    spl_shell_output(const char* cmd);  /* capture stdout */
/* -> RuntimeValue (I64), per runtime_sffi.rs:1419. NOT a bare SplArray*. */
/* Existing Windows PTY/Job registry is confined to one pinned native thread.
 * A successful guard grants no process launch or cross-thread transfer. */
int64_t   rt_windows_pty_owner_thread_guard_v1(void);
int64_t   rt_windows_pipe_file_mode_v1(int64_t handle, int64_t storage, int64_t mode_out, int32_t operation);
int64_t   rt_process_run(const char* cmd, uint64_t cmd_len, SplArray* args);
int64_t   rt_process_run_inherit(const char* cmd, uint64_t cmd_len, SplArray* args);
int64_t   rt_process_run_inherit_value(int64_t cmd, SplArray* args);
int64_t   rt_process_spawn_guarded_value(int64_t cmd, SplArray* args);
int64_t   rt_process_spawn_async_value(int64_t cmd, SplArray* args);
/* Session-leader spawn for tree cleanup; see runtime_process_tree.h. */
int64_t   rt_process_spawn_session_value(int64_t cmd, SplArray* args);
/* -> RuntimeValue (I64), per runtime_sffi.rs:1423. NOT a bare SplArray*. */
int64_t   rt_process_run_timeout(const char* cmd, uint64_t cmd_len, SplArray* args, int64_t timeout_ms);
SplArray* rt_process_run_bounded(const char* cmd, uint64_t cmd_len, SplArray* args,
                                 int64_t timeout_ms, int64_t max_output_bytes);
#if defined(_WIN32)
SplArray* rt_process_run_win_limited(const char* cmd, uint64_t cmd_len, SplArray* args,
                                     int64_t max_output_bytes);
#endif
SplArray* rt_process_run_with_limits(const char* cmd, uint64_t cmd_len, SplArray* args,
                                     int64_t timeout_ms, int64_t memory_bytes,
                                     int64_t cpu_seconds, int64_t max_fds,
                                     int64_t max_procs);
int64_t* rt_process_run_with_limits_tuple(const char* cmd, uint64_t cmd_len, SplArray* args,
                                          int64_t timeout_ms, int64_t memory_bytes,
                                          int64_t cpu_seconds, int64_t max_fds,
                                          int64_t max_procs);
/* Strict Windows argv, raw prefix byte arrays, registered tuple; timeout -1.
 * Each array contains at most max_output_bytes, with no injected markers. */
int64_t rt_process_run_bounded_bytes(const char* cmd, uint64_t cmd_len, SplArray* args,
                                    int64_t timeout_ms, int64_t max_output_bytes);
#if !defined(_WIN32)
int64_t simple_fork_parent_wait_bounded_bytes(int64_t child_pid, int64_t timeout_ms, uint64_t max_output_bytes);
#endif
bool      rt_process_run_owned_bounded(const char* cmd, const char* const* argv,
                                       int64_t timeout_ms, uint64_t max_output_bytes,
                                       char* out, uint64_t out_cap, char* err,
                                       uint64_t err_cap, RtOwnedProcessReceipt* receipt);
bool      rt_process_run_owned_observed_bounded(const char* cmd, const char* const* argv,
                                                int64_t timeout_ms, uint64_t max_output_bytes,
                                                char* out, uint64_t out_cap, char* err,
                                                uint64_t err_cap, RtOwnedProcessReceipt* receipt,
                                                RtOwnedProcessObservationV1* observation);
int64_t*  rt_process_run_owned_bounded_value(const char* cmd, uint64_t cmd_len,
                                             SplArray* args, int64_t timeout_ms,
                                             int64_t max_output_bytes);
int64_t*  rt_process_run_owned_observed_bounded_value(const char* cmd, uint64_t cmd_len,
                                                      SplArray* args, int64_t timeout_ms,
                                                      int64_t max_output_bytes);
bool      rt_process_run_owned_contained_bounded_v2(const char* cmd, const char* const* argv,
                                                    int64_t timeout_ms, uint64_t max_output_bytes,
                                                    const RtOwnedProcessLimitsV2* limits,
                                                    char* out, uint64_t out_cap, char* err,
                                                    uint64_t err_cap, RtOwnedProcessReceipt* receipt,
                                                    RtOwnedProcessObservationV2* observation);
int64_t*  rt_process_run_owned_contained_bounded_v2_value(const char* cmd, uint64_t cmd_len,
                                                          SplArray* args, int64_t timeout_ms,
                                                          int64_t max_output_bytes,
                                                          SplArray* limits);
int64_t*  rt_process_run_owned_contained_bounded_v2_text(const char* cmd, uint64_t cmd_len,
                                                         SplArray* args, int64_t timeout_ms,
                                                         int64_t max_output_bytes,
                                                         SplArray* limits);
int64_t   rt_process_owned_v2_set_pending_limits(int64_t max_process_memory_bytes,
                                                 int64_t max_job_memory_bytes,
                                                 int64_t max_active_processes,
                                                 int64_t max_cpu_ms,
                                                 int64_t cancel_after_ms);
SplArray* rt_process_owned_v2_last_receipt_value(void);
#ifdef _WIN32
char* rt_windows_build_command_line(const char* cmd, const char** args, int64_t arg_count);
#endif

/* ===== Process Async ===== */

/* Darwin async children inherit only open, non-CLOEXEC stdin/out/err.
 * Descriptors above stderr are closed; this API has no extra-fd handoff.
 * Other platforms retain their existing descriptor inheritance policy. */
int64_t  rt_process_spawn_async(const char* cmd, const char** args, int64_t arg_count);
/* Admission-bounded synchronous capture. mode1=exact Windows child env;
 * mode2=trusted inherited env (never an implicit empty Linux environment).
 * Borrowed per-thread four-word receipt; flags extend the ordinary capture
 * bits with32=confirmed expiry before workload entry,64=other confirmed
 * pre-entry provider rejection. Postfork uncertainty carries neither bit. */
int64_t* rt_process_run_bounded_admitted_tuple_v1(const char* cmd,uint64_t cmd_len,
    SplArray* args,SplArray* environment,int64_t mode,int64_t timeout_ms,
    int64_t max_output_bytes,int64_t expires_at_unix_ms);
/* Ordinary bounded inherited-environment capture with authoritative limit
 * flags. No deadline policy and no ProcessOwnedV4 lifetime assertion. */
int64_t* rt_process_run_bounded_observed_tuple_v1(const char* cmd,uint64_t cmd_len,
    SplArray* args,int64_t timeout_ms,int64_t max_output_bytes);
#ifdef _WIN32
/* Core-C PID/handle ownership shared with rt_process_wait. */
int64_t  rt_process_spawn_async_owned_windows(const char* cmd, const char** args, int64_t arg_count);
/* Native child-env v1: mode 0 overlays a copied parent environment; mode 1 is
 * exact replacement. The four-word capture result is borrowed per-thread:
 * text handles, untagged exit status, authoritative flags (timeout/output/error).
 * Ordinary capture/async lifetime only: no ProcessOwnedV4 proof is implied. */
int64_t* rt_process_run_bounded_environment_tuple_v1(const char* cmd,uint64_t cmd_len,
    SplArray* args,SplArray* environment,int64_t mode,int64_t timeout_ms,int64_t max_output_bytes);
int64_t rt_process_spawn_async_environment_v1(const char* cmd,uint64_t cmd_len,
    SplArray* args,SplArray* environment,int64_t mode);
#endif
/* Text-ABI explicit child environment ("KEY=VALUE" entries; mode 0 overlay,
 * 1 exact). PID > 0, -22 rejected request, -1 spawn failure. The piped form
 * joins the rt_process_spawn_piped registry; the async form the wait registry. */
int64_t rt_process_spawn_piped_environment_v1(const char* cmd, SplArray* args,
    SplArray* environment, int64_t mode);
int64_t rt_process_spawn_async_env_v1(const char* cmd, SplArray* args,
    SplArray* environment, int64_t mode);
/* Bounded readiness of a piped child stream (1 stdout, 2 stderr): 1 ready,
 * 0 timeout, -2 unknown child, -3 stream not piped, -5 OS error, -22 invalid. */
int64_t rt_process_wait_readable_v1(int64_t pid, int64_t stream, int64_t timeout_ms);
int64_t  rt_process_spawn_guarded(const char* cmd, const char** args, int64_t arg_count);
/* Spawn the installed MCP wrapper with inherited stdio; result is waitable. */
int64_t  rt_process_spawn_inherit(void);
int64_t  rt_process_wait(int64_t pid, int64_t timeout_ms);
bool     rt_process_is_running(int64_t pid);
int64_t  rt_process_start_identity(int64_t pid);
bool     rt_process_kill(int64_t pid);
/* C lane of the rt_pty_* family's liveness probe. POSIX takes the pty MASTER
   fd and answers from POLLHUP; Windows answers from this lane's own ConPTY
   session table. See runtime_process.c for the full contract. */
#if defined(_WIN32) || defined(__linux__) || defined(__APPLE__)
/* Hosted PTY owners use RuntimeValue strings. */
int32_t  rt_pty_open(int32_t rows, int32_t cols);
int64_t  rt_pty_spawn(int32_t handle, int64_t program);
int64_t  rt_pty_read(int64_t handle, int64_t timeout_ms);
int64_t  rt_pty_write(int64_t handle, int64_t data);
int64_t  rt_pty_close(int64_t handle);
#endif
int64_t  rt_pty_is_running(int64_t handle);
bool     rt_pty_resize(int64_t handle, int32_t rows, int32_t cols);
bool     rt_pty_hangup(int64_t handle);
int64_t  rt_pty_spawn_exec_v1(int32_t handle, const char* program, SplArray* args,
                              const char* cwd, SplArray* env);
int64_t  rt_pty_write_bytes_v1(int64_t handle, SplArray* data);
int64_t  rt_pty_exit_code_v1(int64_t handle);
bool     rt_process_owned_cancel(uint64_t slot, uint64_t generation,
                                 int64_t pid, uint64_t start_identity,
                                 RtOwnedProcessCancelReceipt* receipt);
bool     rt_process_owned_cancel_value(uint64_t slot, uint64_t generation,
                                       int64_t pid, uint64_t start_identity);
/* Legacy raw identity helper retained only as a fail-closed ABI tombstone. */
bool     rt_process_owned_terminate(int64_t pid, uint64_t identity);
bool     rt_process_owned_start_v2(const char* cmd, const char* const* argv,
                                   int64_t timeout_ms, int64_t term_grace_ms,
                                   uint64_t max_output_bytes,
                                   RtOwnedProcessTokenV2* token,
                                   RtOwnedProcessStartReceiptV2* receipt);
bool     rt_process_owned_start_v3(const char* cmd, const char* const* argv,
                                   const uint8_t* input, uint64_t input_len,
                                   int64_t timeout_ms, int64_t term_grace_ms,
                                   uint64_t max_output_bytes,
                                   RtOwnedProcessTokenV2* token,
                                   RtOwnedProcessStartReceiptV2* receipt);
/* Executes only a duplicated, sealed static ELF admitted by
 * rt_process_pin_executable; it never resolves a path or consults PATH. */
bool     rt_process_owned_start_pinned_v3(int64_t executable_handle,
                                          const char* const* argv,
                                          const uint8_t* input, uint64_t input_len,
                                          int64_t timeout_ms, int64_t term_grace_ms,
                                          uint64_t max_output_bytes,
                                          RtOwnedProcessTokenV2* token,
                                          RtOwnedProcessStartReceiptV2* receipt);
bool     rt_process_owned_input_receipt_v3(RtOwnedProcessTokenV2 token,
                                           RtOwnedProcessInputReceiptV3* receipt);
bool     rt_process_owned_poll_v2(RtOwnedProcessTokenV2 token, int64_t wait_ms,
                                  char* out, uint64_t out_cap, char* err,
                                  uint64_t err_cap,
                                  RtOwnedProcessPollReceiptV2* receipt);
bool     rt_process_owned_cancel_v2(RtOwnedProcessTokenV2 token,
                                    RtOwnedProcessCancelReceipt* receipt);
bool     rt_process_owned_result_v2(RtOwnedProcessTokenV2 token,
                                    RtOwnedProcessResultV2* result);
bool     rt_process_owned_observation_v1(RtOwnedProcessTokenV2 token,
                                         RtOwnedProcessObservationV1* observation);
bool     rt_process_owned_collect_v2(RtOwnedProcessTokenV2 token,
                                     RtOwnedProcessResultV2* result);

/* Runtime-owned Simple ABI facade for V3.  The handle is a positive random
 * capability mapped privately to a token; no PID, token word, or start
 * identity crosses this boundary.  All numeric receipts are SplArray values.
 * poll returns [stdout_bytes, stderr_bytes, receipt], where both byte arrays
 * retain all bytes (including NUL) and receipt contains delivered counts. */
SplArray* rt_process_owned_v3_start_value(const char* command_data,
                                          uint64_t command_len,
                                          SplArray* args, SplArray* input,
                                          int64_t timeout_ms,
                                          int64_t term_grace_ms,
                                          int64_t max_output_bytes);
SplArray* rt_process_owned_v3_start_pinned_value(int64_t executable_handle,
                                                  SplArray* args, SplArray* input,
                                                  int64_t timeout_ms,
                                                  int64_t term_grace_ms,
                                                  int64_t max_output_bytes);
/* [adapter_version, available, capability_bits]. Querying never starts a
 * process.  available=1 only when the complete required hosted provider is
 * usable on the current host. */
SplArray* rt_process_owned_v3_capabilities_value(void);
/* Atomically specializes a fresh V3 lease's preallocated capture arena into
 * independent stdout/stderr ceilings. Returns [version, accepted, errno]. */
SplArray* rt_process_owned_v3_set_capture_limits_value(int64_t handle,
                                                        int64_t stdout_limit,
                                                        int64_t stderr_limit);
/* [adapter_version, pid, wall_ms, observation_version, evidence_flags,
 * user_ms, system_ms, direct_rss_bytes, tree_charge_bytes, io_read_bytes,
 * io_write_bytes, pids_peak, termination_signal, eintr_retries, errno]. */
SplArray* rt_process_owned_v3_observation_value(int64_t handle);
SplArray* rt_process_owned_v3_poll_value(int64_t handle, int64_t wait_ms,
                                         int64_t stdout_capacity,
                                         int64_t stderr_capacity);
int64_t*  rt_process_owned_v3_poll_tuple(int64_t handle, int64_t wait_ms,
                                         int64_t stdout_capacity,
                                         int64_t stderr_capacity);
SplArray* rt_process_owned_v3_input_value(int64_t handle);
SplArray* rt_process_owned_v3_cancel_value(int64_t handle);
SplArray* rt_process_owned_v3_result_value(int64_t handle);
SplArray* rt_process_owned_v3_collect_value(int64_t handle);
bool       rt_process_owned_v3_release_value(int64_t handle);

/* Process Observation V4. The common Simple module owns the canonical request
 * codec and 64-word receipt schema. start_pinned is the sole spawning entry:
 * executable and cwd handles are opaque, separately supplied capabilities and
 * must match the canonical binding. Every operation result is
 * [stdout_bytes, stderr_bytes, binding_digest, receipt_words]. */
/* Cooperative Darwin snapshots use a separate ABI and never advertise V4. */
SplArray* rt_sosix_darwin_snapshot_v1_capabilities_value(void);
SplArray* rt_sosix_darwin_snapshot_v1_start_value(int64_t profile, SplArray* invocation, SplArray* environment, SplArray* limits);
SplArray* rt_sosix_darwin_bound_image_v1_start_value(int64_t expected_sha256, SplArray* invocation, SplArray* environment, SplArray* limits);
SplArray* rt_sosix_darwin_snapshot_v1_poll_value(int64_t handle, int64_t wait_ns);
SplArray* rt_sosix_darwin_snapshot_v1_cancel_value(int64_t handle);
SplArray* rt_sosix_darwin_snapshot_v1_output_value(int64_t handle, int64_t stream);
int64_t rt_sosix_darwin_snapshot_v1_ack_value(int64_t handle);
SplArray* rt_process_observation_v4_capabilities_value(void);
int64_t   rt_process_observation_v4_pin_cwd_value(const char* path_data,
                                                   uint64_t path_len);
SplArray* rt_process_observation_v4_cwd_digest_value(int64_t handle);
int       rt_process_observation_v4_close_cwd_value(int64_t handle);
/* Reservation V4: scalar authority precedes child launch. NULL observations
 * are errors with authority retained; explicit confirm releases a terminal slot. */
int64_t rt_process_observation_v4_reserve_value(void);
int64_t rt_process_observation_v4_reserved_matches_value(int64_t token,
    int64_t rh, int64_t rl, int64_t th, int64_t tl);
int64_t rt_process_observation_v4_reserved_state_value(int64_t token);
int64_t rt_process_observation_v4_reserved_start_pinned_value(
    int64_t token, int64_t executable, int64_t cwd, SplArray* binding);
/* Additive submission-deadline admission. The same V4 reservation owns every
 * outcome; expired/unknown pre-create attempts are consumed, never replayed. */
int64_t rt_process_observation_v5_reserved_start_admitted_value(
    int64_t token, int64_t executable, int64_t cwd, SplArray* binding,
    int64_t expires_at_unix_ms);
/* Additive Linux-only scalar launch progression; no V4 pending receipt. */
int64_t rt_process_observation_v6_reserved_start_deferred_admitted_value(int64_t,int64_t,int64_t,SplArray*,int64_t);
int64_t rt_process_observation_v6_reserved_poll_launch_value(int64_t,int64_t);

SplArray* rt_process_observation_v4_reserved_observe_value(
    int64_t token, int64_t wait_ns, int64_t retire);
SplArray* rt_process_observation_v4_reserved_ack_value(int64_t token, SplArray* digest);
int64_t rt_process_observation_v4_reserved_confirm_release_value(int64_t token);
int64_t rt_process_observation_v4_reserved_abandon_value(int64_t token);
SplArray* rt_process_observation_v4_start_value(SplArray* binding);
SplArray* rt_process_observation_v4_start_pinned_value(
              int64_t executable_handle, int64_t cwd_handle,
              SplArray* binding);
SplArray* rt_process_observation_v4_poll_value(SplArray* ticket,
                                                int64_t caller_wait_ns);
SplArray* rt_process_observation_v4_cancel_value(SplArray* ticket,
                                                  int64_t caller_wait_ns);
SplArray* rt_process_observation_v4_collect_value(SplArray* ticket,
                                                   int64_t caller_wait_ns);
SplArray* rt_process_observation_v4_ack_collect_value(SplArray* ticket,
                                                       SplArray* digest);

/* Inspector input V1 uses the same pinned exact-environment process and V4
 * ticket. Its 75-word input receipt binds written/closed facts and SHA-256
 * to that ticket and to the domain-separated request digest. */
SplArray* rt_process_inspection_v1_start_pinned_value(
              int64_t executable_handle, int64_t cwd_handle,
              SplArray* binding, SplArray* atomic_input,
              SplArray* expected_input_digest);
SplArray* rt_process_inspection_v1_input_receipt_value(SplArray* ticket);

/* Broker-only Linux cgroup-v2/pidfd owner. The start result is [token,error];
 * poll/collect return [error,terminal,leader_reaped,tree_empty,active,
 * exit_code,timed_out,cancelled,memory_peak,memory_current]. The latter is
 * cgroup memory.current while live and zero after the tree is reaped.
 * Unsupported hosts fail closed. */
#ifdef __linux__
/* Counted-byte group-stream profile; unsupported providers return explicit errors. */
/* V3 numeric profile is exactly twelve tagged i64 words, as documented in
 * piped_group_cpu_profile_v3.md. No new ABI alters a V2 entry point. */
int64_t rt_linux_group_stream_admit_profiled_v3(const char*,int64_t,const char*,int64_t,const char*,int64_t,SplArray*);
int64_t rt_linux_group_stream_verify_broker_profiled_v3(const char*,int64_t,const char*,int64_t,const char*,int64_t,SplArray*);
SplArray* rt_linux_group_parent_acquire_profiled_at_v3(const char*,uint64_t,const char*,uint64_t,const char*,uint64_t);
SplArray* rt_linux_group_launch_stream_broker_profiled_v3(const char*,int64_t,const char*,int64_t,
    SplArray*,int64_t,const char*,int64_t,const char*,int64_t,const char*,int64_t,int64_t,
    const char*,int64_t,const char*,int64_t,SplArray*);
SplArray* rt_linux_group_start_stream_profiled_v3(const char*,int64_t,const char*,int64_t,
    SplArray*,SplArray*,const char*,int64_t,const char*,int64_t,const char*,int64_t,int64_t,int64_t,int64_t,
    const char*,int64_t,const char*,int64_t,SplArray*);
int64_t rt_linux_group_stream_admit_v2(const char*,int64_t);
SplArray* rt_linux_group_launch_stream_broker_v2(const char*,int64_t,const char*,int64_t,
    SplArray*,int64_t,const char*,int64_t,const char*,int64_t,const char*,int64_t,int64_t);
SplArray* rt_linux_group_start_stream_v2(const char*,int64_t,const char*,int64_t,
    SplArray*,SplArray*,const char*,int64_t,const char*,int64_t,const char*,int64_t,int64_t,int64_t,int64_t);
SplArray* rt_linux_group_collected_stream_v2(int64_t);
int64_t rt_linux_group_stream_no_child_scope_v2(const char*,int64_t,const char*,int64_t);
int64_t rt_linux_group_stream_collect_no_child_v2(const char*,int64_t,const char*,int64_t);
int64_t rt_linux_group_stream_recover_lease_v2(const char*,int64_t,const char*,int64_t);
int64_t rt_linux_group_stream_release_inherited_v2(void);
#endif

/* Generic callers can query the Linux group ABI on every provider. Unsupported
 * providers return ENOTSUP, never a token, successful launch or cleanup claim.
 * Capacity returns [error, available_memory_bytes, available_disk_bytes]; parent
 * acquisition returns [error, token, device, inode]; start/broker [token, error].
 * Poll/collect retain the ten-word observation shape described above; nonzero
 * status makes the remaining placeholder fields unavailable, not observations. */
SplArray* rt_linux_group_available_capacity_v1(const char* path, uint64_t path_len);
SplArray* rt_linux_group_parent_acquire_v1(const char* attempt, uint64_t attempt_len,
    const char* identity, uint64_t identity_len);
SplArray* rt_linux_group_parent_acquire_at_v2(const char* path, uint64_t path_len,
    const char* attempt, uint64_t attempt_len, const char* identity, uint64_t identity_len);
int64_t rt_linux_group_parent_release_v1(int64_t token);
SplArray* rt_linux_group_launch_broker_v1(const char* program,
    uint64_t program_len, const char* digest, uint64_t digest_len, SplArray* args);
SplArray* rt_linux_group_start_v1(const char* program, uint64_t program_len,
    const char* digest, uint64_t digest_len, SplArray* args, SplArray* environment,
    const char* directory, uint64_t directory_len, const char* root, uint64_t root_len,
    const char* identity, uint64_t identity_len, int64_t memory_limit, int64_t timeout_ms,
    const char* stdout_path, uint64_t stdout_len, const char* stderr_path, uint64_t stderr_len);
SplArray* rt_linux_group_poll_v1(int64_t token);
int64_t rt_linux_group_cancel_v1(int64_t token);
SplArray* rt_linux_group_collect_v1(int64_t token);

/* ===== Process Piped (editor LSP transport) ===== */

int64_t     rt_process_spawn_piped(const char* cmd, SplArray* args);
/* Split-stderr / byte-safe piped family (runtime_process.c; Rust twin in
 * compiler_rust/runtime/src/piped_process_observer.rs). Spawn gives stderr its
 * own pipe (legacy spawn merges it into stdout on Windows, inherits on POSIX).
 * Every read/write is one nonblocking step; byte reads return [] when idle.
 * stderr state: -2 not separately piped, -1 error/unknown, 0 open, 1 EOF. */
int64_t     rt_process_spawn_piped_split_v1(const char* cmd, int64_t cmd_len, SplArray* args);
SplArray*   rt_process_read_stdout_bytes_v1(int64_t pid, int64_t max_bytes);
SplArray*   rt_process_read_stderr_bytes_v1(int64_t pid, int64_t max_bytes);
const char* rt_process_read_stderr(int64_t pid);
int64_t     rt_process_stderr_state_v1(int64_t pid);
int64_t     rt_process_write_stdin_bytes_some_v1(int64_t pid, SplArray* data, int64_t offset, int64_t max_bytes);
int64_t     rt_process_close_stdin_v1(int64_t pid);
/* Additive v1 receipt [version=1, state=-1/0/1, actual_exit_code, native_error].
 * Query only before close; success requires drained stdout and observed/reaped
 * leader status. No status is fabricated from ECHILD or close success. */
SplArray*   rt_process_piped_exit_status_value(int64_t pid);
/* Ref V1: generation comes from the actual reserved spawn slot, never PID adoption.
 * Scalar actions return -2 stale/invalid, -1 runtime failure; close 0 success,
 * alive 0 stopped/1 running, write >=0 accepted. stdout state 0 deferred/1 EOF.
 * Valid POSIX Ref liveness/close return -3 unsupported: no reap/signal/free.
 * Reads use the same thread-local buffer and UTF-8 framing as legacy PID reads. */
/* Group-stream V2 tickets and binding-aware stream actions. No language FD or
 * pointer lease crosses this ABI. POSIX proof retirement uses the pinned root. */
int64_t rt_process_stream_reserve_v2(void);
int64_t rt_process_stream_bind_v2(int64_t,const char*,int64_t,const char*,int64_t);
int64_t rt_process_stream_abandon_unlaunched_v2(int64_t,const char*,int64_t,const char*,int64_t);
int64_t rt_process_stream_pid_v2(int64_t,const char*,int64_t,const char*,int64_t);
int64_t rt_process_stream_retire_v2(int64_t,const char*,int64_t,const char*,int64_t,const char*,int64_t);
const char* rt_process_read_stdout_owned_v2(int64_t,int64_t,const char*,int64_t,const char*,int64_t);
int64_t rt_process_stdout_state_owned_v2(int64_t,int64_t,const char*,int64_t,const char*,int64_t);
int64_t rt_process_validate_piped_owned_v2(int64_t,int64_t,const char*,int64_t,const char*,int64_t);
/* Linux same-slot input revision barrier. NULL retains possible write outcome;
 * all arrays are preallocated before effects. State is exactly268words. */
SplArray* rt_process_input_enable_v1(int64_t pid,int64_t generation,const char* root,int64_t root_bytes,const char* identity,int64_t identity_bytes);
SplArray* rt_process_input_install_v1(int64_t pid,int64_t generation,const char* root,int64_t root_bytes,const char* identity,int64_t identity_bytes,const char* target,int64_t target_bytes,const char* nonce,int64_t nonce_bytes,int64_t revision,int64_t expires_monotonic_ns);
SplArray* rt_process_input_revoke_v1(int64_t pid,int64_t generation,const char* root,int64_t root_bytes,const char* identity,int64_t identity_bytes,const char* target,int64_t target_bytes,const char* nonce,int64_t nonce_bytes,int64_t revision);
SplArray* rt_process_input_state_v1(int64_t pid,int64_t generation,const char* root,int64_t root_bytes,const char* identity,int64_t identity_bytes);
SplArray* rt_process_input_write_some_v1(int64_t pid,int64_t generation,const char* root,int64_t root_bytes,const char* identity,int64_t identity_bytes,const char* target,int64_t target_bytes,const char* nonce,int64_t nonce_bytes,int64_t revision,int64_t attempt_sequence,const char* data,int64_t data_bytes,int64_t offset,int64_t maximum);
int64_t rt_process_write_stdin_some_owned_v2(int64_t,int64_t,const char*,int64_t,const char*,int64_t,const char*,int64_t,int64_t,int64_t);
/* Native-private explicit owned descriptor transfer, never a language API. */
int rt_process_stream_claim_launch_v2(int64_t,const char*,int64_t,const char*,int64_t,int*,int*,int*);
int rt_process_stream_launch_not_started_v2(int64_t,const char*,int64_t,const char*,int64_t);
int rt_process_stream_publish_broker_v2(int64_t,const char*,int64_t,const char*,int64_t,int64_t);
int64_t rt_process_spawn_piped_generation_v1(const char* cmd, int64_t cmd_len, SplArray* args);
int64_t rt_process_piped_pid_for_generation_v1(int64_t generation);
const char* rt_process_read_stdout_ref_v1(int64_t pid, int64_t generation);
int64_t rt_process_stdout_state_ref_v1(int64_t pid, int64_t generation);
/* Validation observes registry ownership only, never kernel liveness or I/O. */
int64_t rt_process_validate_piped_ref_v1(int64_t pid, int64_t generation);
/* Descriptor-only endpoint: no PID, process liveness, or cleanup authority. */
int64_t rt_process_validate_byte_endpoint_v1(int64_t generation, const char* binding, int64_t binding_bytes);
int64_t rt_process_byte_endpoint_state_v1(int64_t generation, const char* binding, int64_t binding_bytes);
SplArray* rt_process_read_byte_endpoint_v1(int64_t generation, const char* binding, int64_t binding_bytes);
SplArray* rt_process_close_byte_endpoint_v1(int64_t generation, const char* binding, int64_t binding_bytes);
int64_t rt_process_write_stdin_some_ref_v1(int64_t pid, int64_t generation,
    const char* data, int64_t data_len, int64_t offset, int64_t max_bytes);
int64_t rt_process_is_piped_alive_ref_v1(int64_t pid, int64_t generation);
int64_t rt_process_close_piped_ref_v1(int64_t pid, int64_t generation);

int64_t     rt_process_pin_executable(const char* canonical_path);
/* Separately named opaque owner for consumers that cannot safely retain a raw
 * descriptor.  It is acquired only through rt_process_acquire_pinned_executable. */
int64_t     rt_process_pin_executable_owned(const char* canonical_path);
bool        rt_process_close_pinned_executable_owned(int64_t handle);
/* Length-safe language values: the path is copied, bounded, absolute, and
 * rejects embedded NUL.  Digest bytes describe the final sealed owner image. */
int64_t     rt_process_pin_executable_owned_value(const uint8_t* path, uint64_t path_len);
int         rt_process_close_pinned_executable_owned_value(int64_t handle);
SplArray*   rt_process_pinned_executable_sha256_value(int64_t handle);
SplArray*   rt_process_pinned_executable_producer_sha256_value(int64_t handle);
/* Runtime-private borrow of an opaque owned pin.  Returns a CLOEXEC duplicate held
 * independently of the caller's handle, or -1; it is not a language ABI. */
int64_t     rt_process_acquire_pinned_executable(int64_t handle);
bool        rt_process_close_pinned_executable(int64_t handle);
int64_t     rt_process_spawn_pinned_piped(int64_t executable_handle, SplArray* args);
int64_t     rt_browser_renderer_spawn_sandboxed(const char* cmd, SplArray* args);
bool        rt_browser_renderer_sandbox_enter(void);
bool        rt_browser_renderer_sandbox_netns_active(void);
const char* rt_browser_renderer_read_stdin_some(int64_t max_bytes);
int64_t     rt_browser_renderer_write_stdout_some(const char* data, int64_t data_len, int64_t offset, int64_t max_bytes);
int64_t     rt_browser_renderer_write_protocol_some(const char* data, int64_t data_len, int64_t offset, int64_t max_bytes);
/* Explicit startup entry for lanes where the .preinit_array registration is
   compiled out (core-C standalone archive). The generated native entry main
   calls this before runtime init; no-op unless argv[0] is the renderer
   worker marker ("simple-browser-renderer"). Idempotent once the jail is up. */
void        rt_browser_renderer_preinit_enter(int argc, char** argv, char** envp);
bool        rt_process_write_stdin(int64_t pid, const char* data);
int64_t     rt_process_write_stdin_some(int64_t pid, const char* data, int64_t data_len, int64_t offset, int64_t max_bytes);
const char* rt_process_read_stdout(int64_t pid);
bool        rt_process_is_alive(int64_t pid);
/* 0=stdout open/deferred, 1=observed EOF, -1=unknown/terminal error. */
int64_t     rt_process_stdout_state(int64_t pid);
bool        rt_process_close_piped(int64_t pid);
int64_t     rt_editor_spawn_simple_dap(void);
bool        rt_editor_start_simple_dap(int64_t pid);
bool        rt_editor_poll_simple_dap_stopped(int64_t pid);
bool        rt_editor_wait_simple_dap_stopped(int64_t pid);

/* ===== Environment ===== */

const char* spl_env_get(const char* key);
int64_t     rt_env_get(const uint8_t* key, uint64_t key_len);
int64_t     rt_env_get_raw(const uint8_t* key, uint64_t key_len);
int64_t     rt_env_get_value(int64_t key);
int64_t     rt_env_get_i64(const uint8_t* key, uint64_t key_len, int64_t default_value);
void        spl_env_set(const char* key, const char* value);
bool        rt_env_set(const uint8_t* key, uint64_t key_len, const uint8_t* value, uint64_t value_len);
bool        rt_lexer_source_set(const uint8_t* source, uint64_t source_len);
int64_t     rt_lexer_source_slice(int64_t start, int64_t end);
/* -> RuntimeValue (I64), per runtime_sffi.rs:1791. NOT a C string. */
int64_t     rt_platform_name(void);
int64_t     rt_cpu_arch_name(void);
int64_t     rt_term_enable_ansi(void);
int64_t     rt_path_join(const uint8_t* left, uint64_t left_len, const uint8_t* right, uint64_t right_len);

/* ===== Cross-Platform System Functions ===== */

char*    rt_getcwd(void);
/* -> RuntimeValue (I64), per runtime_sffi.rs:1773. NOT a C string;
 * use rt_getcwd() above for the C-string form. */
int64_t  rt_env_cwd(void);
bool     rt_is_dir(const char* path);
bool     rt_rename(const char* src, const char* dst);
void     rt_sleep_ms_native(int64_t ms);
int64_t  rt_getpid(void);
int64_t  rt_getppid(void);
int64_t  rt_parent_watchdog_start(int64_t expected_ppid, int64_t interval_ms);
char*    rt_hostname(void);
int64_t  rt_thread_available_parallelism(void);
void     rt_thread_sleep(int64_t millis);
int64_t  rt_time_now_unix_micros(void);

int64_t  rt_signal_install(int64_t signal_num);
int64_t  rt_signal_check(int64_t signal_num);
int64_t  rt_install_crash_handler(void);
int64_t  rt_atexit_install(void);
int64_t  rt_atexit_check(void);

/* ===== Terminal ===== */

bool     rt_terminal_enable_raw_mode(void);
bool     rt_terminal_disable_raw_mode(void);
int64_t  rt_terminal_get_size(void); /* tagged `(i64, i64)` tuple handle */
bool     rt_terminal_is_tty(void);
bool     rt_terminal_stdout_is_tty(void);
int64_t  rt_stdin_read_byte(void); /* 0..255, or -1 on EOF/error */
bool     rt_term_poll(int64_t timeout_ms);
int64_t  rt_term_read_timeout(int64_t max_len, int64_t timeout_ms);
/* ===== Memory ===== */

void*    spl_malloc(int64_t size);
void     spl_free(void* ptr);
char*    spl_strdup(const char* s);

/* ===== Atomic Handles ===== */

/* CPU parallel raw-pointer atomics: valid aligned i64 storage and SeqCst.
 * RMW operations return the previous value (also on failed compare-exchange);
 * load returns the observed scalar value. */
/* Capability query accepts a live caller-owned atomic i64 cell. Returns 1
 * only when the target's raw 8-byte cell layout is supported lock-free. */
int64_t  rt_par_atomic_i64_is_lock_free(int64_t* ptr);
int64_t  rt_par_atomic_load_i64(int64_t* ptr);
int64_t  rt_par_atomic_add_i64(int64_t* ptr, int64_t value);
int64_t  rt_par_atomic_sub_i64(int64_t* ptr, int64_t value);
int64_t  rt_par_atomic_xchg_i64(int64_t* ptr, int64_t value);
int64_t  rt_par_atomic_cmpxchg_i64(int64_t* ptr, int64_t expected, int64_t value);
int64_t  rt_par_atomic_min_i64(int64_t* ptr, int64_t value);
int64_t  rt_par_atomic_max_i64(int64_t* ptr, int64_t value);
int64_t  rt_atomic_int_new(int64_t initial);
int64_t  rt_atomic_int_load(int64_t handle);
void     rt_atomic_int_store(int64_t handle, int64_t value);
int64_t  rt_atomic_int_swap(int64_t handle, int64_t value);
bool     rt_atomic_int_compare_exchange(int64_t handle, int64_t current, int64_t new_value);
int64_t  rt_atomic_int_fetch_add(int64_t handle, int64_t value);
int64_t  rt_atomic_int_fetch_sub(int64_t handle, int64_t value);
int64_t  rt_atomic_int_fetch_and(int64_t handle, int64_t value);
int64_t  rt_atomic_int_fetch_or(int64_t handle, int64_t value);
int64_t  rt_atomic_int_fetch_xor(int64_t handle, int64_t value);
void     rt_atomic_int_free(int64_t handle);
int64_t  rt_atomic_bool_new(bool initial);
bool     rt_atomic_bool_load(int64_t handle);
void     rt_atomic_bool_store(int64_t handle, bool value);
bool     rt_atomic_bool_swap(int64_t handle, bool value);
bool     rt_atomic_bool_compare_exchange(int64_t handle, bool current, bool new_value);
void     rt_atomic_bool_free(int64_t handle);
int64_t  rt_atomic_flag_new(void);
bool     rt_atomic_flag_test_and_set(int64_t handle);
bool     rt_atomic_flag_load(int64_t handle);
void     rt_atomic_flag_clear(int64_t handle);
void     rt_atomic_flag_free(int64_t handle);
void     rt_spin_loop_hint(void);
void     rt_bdd_describe_start_rv(int64_t name_rv);
void     rt_bdd_describe_end(void);
void     rt_bdd_it_start_rv(int64_t name_rv);
void     rt_bdd_it_end(int64_t passed);
void     rt_bdd_record_result(int64_t passed);
int64_t  rt_bdd_executed_total(void);
int64_t  rt_bdd_executed_count(void);
int64_t  rt_bdd_failed_total(void);
int64_t  rt_bdd_has_failure(void);
void     rt_bdd_note_skip(void);
void     rt_bdd_skip_tag_rv(int64_t name_rv);
void     rt_bdd_expect_fail(int64_t msg_ptr, int64_t msg_len);
void     rt_bdd_fail_rv(int64_t msg_rv);
void     rt_bdd_expect_eq_rv(int64_t actual, int64_t expected);
void     rt_bdd_expect_truthy_rv(int64_t value);
int64_t  rt_bdd_format_results(void);
void     rt_bdd_clear_state(void);

/* ===== Command-Line Arguments ===== */

void        spl_init_args(int argc, char** argv);
int64_t     spl_arg_count(void);
const char* spl_get_arg(int64_t idx);
void        rt_set_args(int argc, char** argv);
#ifdef _WIN32
/* Windows wide-argv entry point (wmain). Converts each UTF-16 argv
 * element to UTF-8 and forwards to rt_set_args's underlying storage
 * (spl_init_args), so CLI arg access is identical to the narrow path.
 * See src/compiler_rust/compiler/src/pipeline/native_project/linker.rs
 * compile_main_stub -- the generated MSVC wmain() calls this. */
void        rt_set_args_wide(int argc, const wchar_t** argv);
#endif
int32_t     rt_get_argc(void);
SplArray*   rt_get_args(void);
SplArray*   sys_get_args(void);
bool        rt_math_is_nan(double value);
bool        rt_math_is_inf(double value);
bool        rt_math_is_finite(double value);

/* ===== File Prefetch (CLI keyword support) ===== */

void        spl_prefetch_start(const char* path);  /* warm page cache via fork+madvise */
void        spl_prefetch_wait(void);               /* reap prefetch child */
void        rt_prefetch_start(const char* path);   /* FFI alias */
void        rt_prefetch_wait(void);                /* FFI alias */

/* ===== rt_ Aliases (FFI-compatible wrappers) ===== */

/* -> RuntimeValue (I64), per runtime_sffi.rs:1852. NOT a C string. */
int64_t     rt_file_read_text(const uint8_t* path_ptr, uint64_t path_len);
int64_t     rt_file_read_regular_no_follow_bounded(
                const uint8_t* path_ptr, uint64_t path_len, int64_t max_bytes);
/* Byte-array sibling for binary payloads (images/archives); identical
 * admission arms, no UTF-8 decode. Returns a [u8] RuntimeValue. */
int64_t     rt_file_read_regular_no_follow_bounded_bytes(const uint8_t* path_ptr, uint64_t path_len, int64_t max_bytes);
int64_t     rt_file_read_under_root_bytes(const uint8_t* root_ptr, uint64_t root_len, const uint8_t* rel_ptr, uint64_t rel_len, int64_t max_bytes);
int8_t      rt_file_write_under_root_bytes(int64_t root, int64_t rel, int64_t data);
int64_t     rt_dir_is_root_owned_no_follow_tagged_v1(int64_t path_value);
int64_t     rt_file_read_root_owned_no_follow_bounded_tagged_v1(int64_t path_value, int64_t max_bytes);
int64_t     rt_file_read_text_raw(const uint8_t* path_ptr, uint64_t path_len);
int64_t     rt_file_read_regular_no_follow_bounded_raw(const uint8_t* path_ptr, uint64_t path_len, int64_t max_bytes);
/* Arm code of the last bounded no-follow read: 77 never called, 100 succeeded,
 * 1..10 a named rejection, 0 this extern unresolved in the reading lane. */
int64_t     rt_file_read_regular_no_follow_last_failure(void);
int64_t     rt_file_read_text_rv(int64_t path);
bool         rt_file_exists(const uint8_t* path_ptr, uint64_t path_len);
/* Failed-existence-probe measurement. begin returns a non-reusable monotonic
 * generation and end returns a nonnegative packed (total << 32) | failed
 * snapshot. Negative values are fail-closed errors. The counter observes this
 * rt_* facade only, never an underlying libc/syscall operation. */
int64_t     rt_file_exists_probe_begin(void);
int64_t     rt_file_exists_probe_end(int64_t token);
#if defined(SIMPLE_RUNTIME_TESTING)
int64_t     rt_file_exists_probe_test_seed_generation(int64_t generation);
int64_t     rt_file_exists_probe_test_seed_counters(int64_t total, int64_t failed);
#endif
bool         rt_file_is_regular_no_follow(const uint8_t* path_ptr, uint64_t path_len);
int         rt_file_is_char_device(const uint8_t* path_ptr, uint64_t path_len);
bool         rt_dir_exists(const uint8_t* path_ptr, uint64_t path_len);
int         rt_dir_is_real_no_follow(const uint8_t* path_ptr, uint64_t path_len);
int32_t     rt_win_compare_object_handles(int64_t first, int64_t second);
/* Encoded byte-array RuntimeValues, not semantic text pointer/length pairs. */
int64_t     rt_sosix_directory_pair_open_v1(int64_t shared_bytes, int64_t private_bytes);
int64_t     rt_sosix_directory_pair_check_v1(int64_t shared_bytes, int64_t private_bytes);
int64_t     rt_sosix_directory_pair_revalidate_v1(int64_t token);
int64_t     rt_sosix_directory_pair_snapshot_v1(int64_t token, int64_t output, int64_t bytes);
int64_t     rt_sosix_directory_pair_close_v1(int64_t token);
int64_t     rt_fd_stat_snapshot_v1(int64_t descriptor, int64_t out_addr, int64_t out_bytes);
int64_t     rt_shared_parse_cell_read_v1(const uint8_t* path_ptr, uint64_t path_len, int64_t maximum);
int         rt_file_write(const char* path, const char* content);
int64_t     rt_file_atomic_write(int64_t path_value, int64_t content_value);
int8_t      rt_file_atomic_write_bytes_array(int64_t path, int64_t data);
int         rt_file_write_text(const uint8_t* path, uint64_t path_len, const uint8_t* content, uint64_t content_len);
int         rt_file_append(const char* path, const char* content);
int         rt_file_append_text(const uint8_t* path, uint64_t path_len, const uint8_t* content, uint64_t content_len);
bool         rt_file_delete(const uint8_t* path_ptr, uint64_t path_len);
int         rt_file_copy(const uint8_t* src_ptr, uint64_t src_len,
                         const uint8_t* dst_ptr, uint64_t dst_len);
bool        rt_file_rename(const uint8_t* old_ptr, uint64_t old_len,
                           const uint8_t* new_ptr, uint64_t new_len);
/* Lower-case hex SHA-256 of the file as a runtime string; nil if unreadable. */
int64_t     rt_file_hash_sha256(const uint8_t* path_ptr, uint64_t path_len);
int64_t     rt_xxh3_128_text(int64_t data_value);
/* Tagged text cmd -> captured stdout, recording this thread's last shell status. */
int64_t     rt_shell_exec(int64_t cmd_value);
int64_t     rt_shell_exit_code(void);
/* Registered (stdout, stderr, status) tuple; does not change scalar-shell status. */
int64_t     rt_shell_exec_tuple(int64_t cmd_value);
int         rt_file_move(const uint8_t* src_ptr, uint64_t src_len,
                         const uint8_t* dst_ptr, uint64_t dst_len);
int64_t     rt_file_size(const uint8_t* path_ptr, uint64_t path_len);
bool         rt_file_fsync(const uint8_t* path_ptr, uint64_t path_len);
int         rt_file_fsync_cached(const uint8_t* path_ptr, uint64_t path_len);
int         rt_file_sync(const uint8_t* path_ptr, uint64_t path_len);
int         rt_dir_sync(const uint8_t* path_ptr, uint64_t path_len);
int64_t     rt_crc32_text(const char* text, int64_t text_len);
int         rt_file_create_excl(const char* path, int64_t path_len,
                                const char* content, int64_t content_len);
/* Descriptor-pinned read-only view ABI. The root/path parameters are tagged
 * runtime text values; byte-returning operations return a tagged [u8] array
 * or the runtime nil sentinel on failure. */
int64_t     rt_file_view_open_beneath_no_follow_v1(int64_t root_value,
                                                    int64_t path_value);
int8_t      rt_file_view_mapping_supported_v1(int64_t descriptor);
int64_t     rt_file_view_map_copy_v1(int64_t descriptor, uint64_t offset,
                                     uint64_t length);
int8_t      rt_file_view_prefetch_v1(int64_t descriptor, uint64_t offset,
                                     uint64_t length);
int8_t      rt_file_view_close_v1(int64_t descriptor);
int64_t     rt_file_view_pread_exact_v1(int64_t descriptor, uint64_t offset,
                                        uint64_t length);
int64_t     rt_file_view_device_v1(int64_t descriptor);
int64_t     rt_file_view_inode_v1(int64_t descriptor);
int64_t     rt_file_view_size_v1(int64_t descriptor);
int64_t     rt_file_view_map_ro_open_v1(int64_t descriptor);
int64_t     rt_file_view_map_ro_size_v1(int64_t map_handle);
int64_t     rt_file_view_map_ro_read_slice_v1(int64_t map_handle, uint64_t offset,
                                              uint64_t length);
int64_t     rt_file_view_map_ro_read_u32_le_v1(int64_t map_handle, uint64_t offset);
int64_t     rt_file_view_map_ro_read_u64_le_v1(int64_t map_handle, uint64_t offset);
int64_t     rt_file_view_map_ro_read_utf8_v1(int64_t map_handle, uint64_t offset,
                                             uint64_t byte_len);
int8_t      rt_file_view_map_ro_close_v1(int64_t map_handle);
int64_t     rt_pinned_archive_open_beneath_v1(int64_t root_value,
                                               int64_t path_value);
int64_t     rt_pinned_archive_device_v1(int64_t descriptor);
int64_t     rt_pinned_archive_inode_v1(int64_t descriptor);
int64_t     rt_pinned_archive_size_v1(int64_t descriptor);
int8_t      rt_pinned_archive_close_v1(int64_t descriptor);
int         rt_file_copy_create_excl_no_follow(
                    const char* source, int64_t source_len,
                    const char* destination, int64_t destination_len);
int         rt_file_link_create_excl_no_follow(
                    const char* source, int64_t source_len,
                    const char* destination, int64_t destination_len);
int         rt_file_clone_extents(
                    const char* source, int64_t source_len,
                    const char* destination, int64_t destination_len);
int64_t     rt_mem_snapshot_open(const char* path, int64_t path_len);
int         rt_mem_snapshot_append_flush(int64_t fd, const char* record, int64_t record_len);
int         rt_mem_trace_append_bytes(int64_t fd, const uint8_t* data, int64_t len);
int         rt_mem_snapshot_record(int64_t fd, int64_t seq,
                    const char* event, int64_t event_len,
                    const char* phase, int64_t phase_len, int64_t source_index,
                    const char* source_path, int64_t source_path_len,
                    int64_t retained_modules, int64_t validation_keys,
                    int64_t validation_values, int64_t shared_traits,
                    int64_t hir_names, int64_t hir_symbols,
                    int64_t hir_functions, int64_t hir_constants,
                    int64_t hir_enums, int64_t hir_structs, int64_t hir_classes);
int         rt_phase_profile_record(int64_t fd, int64_t seq, const char* message, int64_t message_len);
bool         rt_mem_snapshot_close(int64_t fd);
int64_t     rt_process_rss_kib(void);
int64_t     rt_process_hwm_kib(void);
int64_t     rt_process_last_child_peak_rss_kib(void);
int64_t     rt_process_last_child_peak_commit_kib(void);
int64_t     rt_process_last_child_cpu_ms(void);
int64_t     rt_heap_live_bytes(void);
int64_t     rt_heap_peak_bytes(void);
int64_t     rt_push(int64_t receiver, int64_t value);
int64_t     rt_file_stat(const uint8_t* path_ptr, uint64_t path_len);
/* Native extern ABI (2026-08-31): `rt_shell_output` is absent from
 * text_arg_indices (50.mir/text_extern_abi.spl + codegen/instr/calls.rs),
 * so generated code passes the command as ONE tagged text value and reads
 * the return as a tagged text value. The old `const char*` shape never
 * matched any caller that actually linked. */
int64_t     rt_shell_output(int64_t cmd_value);
SplArray*   rt_cli_get_args(void);
int64_t     rt_cli_arg_count(void);
int64_t     rt_simple_abi_version(void);
int64_t     rt_simple_abi_version_deferred(void);
#if defined(SPL_LEGACY_VALUE_RUNTIME)
SplValue    rt_cli_arg_at(int64_t index);
#else
int64_t     rt_cli_arg_at(int64_t index);
#endif
/* -> RuntimeValue (I64) array of text, per runtime_sffi.rs:1896. */
int64_t     rt_dir_walk(const uint8_t* path_ptr, uint64_t path_len);
SplArray*   rt_dir_list_array(const char* path);
int         rt_dir_create_all(const uint8_t* path_ptr, uint64_t path_len);
int         rt_mkdir_p(const char* path);

/* ===== Dynamic Loading (WFFI) ===== */
int64_t spl_dlopen(int64_t path_value);
int64_t spl_dlopen_checked(int64_t path_value, int64_t* out_handle);
int64_t spl_dynlib_snapshot_linux(int64_t path_value);
int64_t spl_dlsym(int64_t handle, int64_t name_value);
int64_t spl_dlsym_checked(int64_t handle, int64_t name_value, int64_t* out_symbol);
int64_t spl_dlsym_process_checked(int64_t name_value, int64_t* out_symbol);
int64_t spl_dlclose(int64_t handle);
/* 4-OS exact DSO admission status codes:
 * 0 = OK, 1 = PlatformUnavailable, 2 = ArtifactAbsent,
 * 3 = DigestUnreadable, 4 = DigestMismatch, 5 = LoadFailed,
 * 6 = SwappedDuringLoad. */
int64_t spl_dynlib_admit_exact_v1(const char *path,
                                  const char *expected_sha256_hex,
                                  int64_t *out_handle);
int64_t spl_dynlib_admit_exact_checked_v1(int64_t path_value,
                                          int64_t expected_hex_value,
                                          int64_t *out_handle);
int64_t spl_wffi_try_call_i64_c(void* fptr, const int64_t* args, int64_t nargs, int64_t* out);
int64_t spl_wffi_call_i64_c(void* fptr, int64_t* args, int64_t nargs);
int64_t spl_wffi_call_i64(int64_t fptr, int64_t args_value, int64_t nargs);
/* Raw addresses from a pinned, admitted CUTLASS V1 mapping and owned records. */
int64_t spl_wffi_cutlass_gemm_inspect_v1(int64_t fptr, int64_t gemm, int64_t result);
int64_t spl_wffi_cutlass_gemm_submit_v1(int64_t fptr, int64_t gemm,
                                       int64_t submission, int64_t result);
int64_t spl_wffi_tile_aot_executor_prepare_v1(int64_t fptr, int64_t prepare, int64_t result);
int64_t spl_wffi_tile_aot_executor_retire_v1(int64_t fptr, int64_t context,
                                            int64_t stream, int64_t result);
int64_t spl_wffi_call_i32_i64_u32_u32_f64_bits(int64_t fptr, int64_t arg0,
                                                 int64_t arg1, int64_t arg2,
                                                 int64_t arg3_bits);
int64_t rt_bytes_from_raw(int64_t ptr, int64_t len);
int64_t spl_static_llvm_coff_baseline_object_v1(int64_t ir_bytes);
int64_t spl_backend_plugin_run_v1(int64_t path_bytes, int64_t request_bytes,
                                  int64_t mir_bytes);
int64_t spl_backend_plugin_describe_v1(int64_t provider_bytes);
int64_t spl_backend_plugin_batch_open_v1(int64_t provider_bytes,
                                         int64_t request_bytes);
int64_t spl_backend_plugin_batch_compile_v1(int64_t batch_handle,
                                            int64_t mir_bytes);
int64_t spl_backend_plugin_batch_finalize_v1(int64_t batch_handle);
int32_t spl_backend_plugin_batch_close_v1(int64_t batch_handle);
SplArray* rt_strsplit(const char* value, const char* delimiter);

/* ===== JIT Exec Manager (stubs) ===== */

int64_t  rt_exec_manager_create(const char* backend);
const char* rt_exec_manager_compile(int64_t handle, const char* mir_data);
int64_t  rt_exec_manager_execute(int64_t handle, const char* name, SplArray* args);
bool     rt_exec_manager_has_function(int64_t handle, const char* name);
void     rt_exec_manager_cleanup(int64_t handle);

/* ===== Stderr output ===== */
void     spl_eprintln(const char* s);

/* ===== Power ===== */
int64_t  __simple_pow(int64_t base, int64_t exp);

/* ===== Intrinsics (C backend stubs) ===== */
int64_t  __simple_intrinsic_unreachable(void);
int64_t  __simple_intrinsic_trap(void);
int64_t  __simple_intrinsic_assume(int64_t cond);
int64_t  __simple_intrinsic_likely(int64_t cond);
int64_t  __simple_intrinsic_unlikely(int64_t cond);
int64_t  __simple_intrinsic_bounds_check(int64_t index, int64_t len);
int64_t  __simple_intrinsic_prefetch(void* ptr);
int64_t  __simple_intrinsic_memcpy(void* dst, const void* src, int64_t n);
int64_t  __simple_intrinsic_memset(void* dst, int64_t val, int64_t n);

/* ===== Async I/O Driver (FFI bridge) ===== */
/* Handle-based API: Simple's FFI passes i64, not pointers.               */
/* rt_driver_poll_* return completion fields by index since Simple can't   */
/* receive C structs directly.                                            */

int64_t     rt_driver_create(int64_t queue_depth);
void        rt_driver_destroy(int64_t handle);
int64_t     rt_driver_submit_accept(int64_t handle, int64_t listen_fd);
int64_t     rt_driver_submit_connect(int64_t handle, int64_t fd, const char* addr,
                                      int64_t addr_len, int64_t port);
int64_t     rt_driver_submit_recv(int64_t handle, int64_t fd, int64_t buf_size);
int64_t     rt_driver_submit_send(int64_t handle, int64_t fd, const char* data, int64_t len);
int64_t     rt_driver_submit_sendfile(int64_t handle, int64_t sock_fd, int64_t file_fd,
                                       int64_t offset, int64_t len);
int64_t     rt_driver_submit_read(int64_t handle, int64_t fd, int64_t buf_size, int64_t offset);
int64_t     rt_driver_submit_write(int64_t handle, int64_t fd, const char* data,
                                    int64_t len, int64_t offset);
int64_t     rt_driver_submit_open(int64_t handle, const char* path, int64_t path_len,
                                   int64_t flags, int64_t mode);
int64_t     rt_driver_submit_close(int64_t handle, int64_t fd);
int64_t     rt_driver_submit_fsync(int64_t handle, int64_t fd);
int64_t     rt_driver_submit_timeout(int64_t handle, int64_t timeout_ms);
int64_t     rt_driver_flush(int64_t handle);
int64_t     rt_driver_poll(int64_t handle, int64_t max, int64_t timeout_ms);
int64_t     rt_driver_poll_id(int64_t handle, int64_t index);
int64_t     rt_driver_poll_result(int64_t handle, int64_t index);
int64_t     rt_driver_poll_flags(int64_t handle, int64_t index);
int64_t     rt_driver_poll_data(int64_t handle, int64_t index);
int64_t     rt_driver_poll_data_len(int64_t handle, int64_t index);
const uint8_t* rt_driver_poll_data_ptr(int64_t handle, int64_t index);
bool        rt_driver_cancel(int64_t handle, int64_t op_id);
int64_t     rt_driver_backend_name(int64_t handle);
const char* rt_driver_backend_name_ptr(int64_t handle);
bool        rt_driver_supports_sendfile(int64_t handle);
bool        rt_driver_supports_zero_copy(int64_t handle);

/* ===== QMP Unix-Socket Primitives ===== */

int64_t     rt_unix_socket_connect(const uint8_t* path_ptr, uint64_t path_len);
int64_t     rt_unix_socket_connect_timeout(const char* path, int64_t timeout_ms);
int64_t     rt_fd_write(int64_t fd, const char* data, int64_t len);
const char* rt_fd_read_until(int64_t fd, uint8_t stop_byte, int64_t max);
bool        rt_fd_close(int64_t fd);

/* ===== Legacy epoll/socket FFI (event_loop.spl) ===== */

int64_t     rt_epoll_create(void);
int64_t     rt_epoll_ctl(int64_t epfd, int64_t op, int64_t fd, int64_t events);
SplArray*   rt_epoll_wait(int64_t epfd, int64_t max_events, int64_t timeout_ms);
bool        rt_socket_set_nonblocking(int64_t fd, bool enabled);
int64_t     rt_socket_nonblock_prepare(int64_t fd, int64_t mode);
int64_t     rt_socket_nonblock_commit(int64_t fd, int64_t flags);
int64_t     rt_socket_nonblock_mask(void);
/* Local Unix byte owner. All receipts are reserved before descriptor effects;
 * read result [status,eof,count,padded byte capacity], connect has 7 words. */
SplArray* rt_local_unix_connect_v1(const char*,int64_t,int64_t,int64_t);
SplArray* rt_local_unix_read_v1(int64_t,int64_t,int64_t);
SplArray* rt_local_unix_write_some_v1(int64_t,SplArray*,int64_t,int64_t,int64_t);
SplArray* rt_local_unix_write_some_admitted_v1(int64_t,SplArray*,int64_t,int64_t,int64_t,int64_t);
SplArray* rt_local_unix_close_v1(int64_t);
/* Listener roles and zero-wait byte operations use the same local registry. */
SplArray* rt_local_unix_listen_v1(const char*,int64_t,int64_t,int64_t);
SplArray* rt_local_unix_accept_v1(int64_t,int64_t);
SplArray* rt_local_unix_poll_v1(int64_t,int64_t,int64_t);
SplArray* rt_local_unix_read_now_v1(int64_t,int64_t);
SplArray* rt_local_unix_write_some_now_v1(int64_t,SplArray*,int64_t,int64_t);
SplArray* rt_local_unix_listener_close_v1(int64_t);
SplArray* rt_local_unix_peer_v1(int64_t);
SplArray* rt_local_unix_shutdown_write_v1(int64_t);
SplArray* rt_local_unix_claim_request_v1(int64_t,const char*,int64_t);
SplArray* rt_local_unix_stage_stdout_v1(int64_t,int64_t,int64_t,const char*,int64_t,const char*,int64_t,const char*,int64_t);
SplArray* rt_local_unix_read_handoff_now_v1(int64_t,int64_t);
SplArray* rt_local_unix_adopt_byte_endpoint_v1(int64_t,const char*,int64_t);
SplArray* rt_local_unix_handoff_state_v1(int64_t);




/* ===== Raw 32-bit framebuffer operations ===== */

void        rt_fb_fill32(uint64_t dst_addr, uint64_t pixel_count, uint64_t color);
void        rt_fb_blit32(uint64_t dst_addr, uint64_t dst_stride_pixels,
                         uint64_t src_addr, uint64_t src_stride_pixels,
                         uint64_t copy_w, uint64_t copy_h);

/* ===== Audio (miniaudio backend) ===== */

int64_t  rt_audio_init(void);
int64_t  rt_audio_shutdown(int64_t engine_handle);
int64_t  rt_audio_load_sound(const char* path);
void     rt_audio_unload_sound(int64_t handle);
int64_t  rt_audio_play(int64_t sound_handle);
int64_t  rt_audio_play_looped(int64_t sound_handle);
int64_t  rt_audio_play_pcm_f32(SplArray* samples, int64_t channels, int64_t sample_rate);
void     rt_audio_stop(int64_t playback_handle);
void     rt_audio_pause(int64_t playback_handle);
void     rt_audio_resume(int64_t playback_handle);
void     rt_audio_set_volume(int64_t playback_handle, double volume);
int64_t  rt_audio_set_pitch(int64_t playback_handle, double pitch);
void     rt_audio_set_master_volume(double volume);
double   rt_audio_get_master_volume(void);
int64_t  rt_audio_is_playing(int64_t playback_handle);
int64_t  rt_audio_live_source_count(void);
int64_t  rt_audio_live_playback_count(void);
int64_t  rt_audio_live_device_count(void);
const char* rt_audio_backend_name(void);
int64_t  rt_audio_backend_is_real(void);

int64_t rt_sdl3_available(void);
int64_t rt_sdl3_init(void);
void rt_sdl3_quit(void);
int64_t rt_sdl3_create_window(const char* title, int64_t width, int64_t height);
int64_t rt_sdl3_destroy_window(int64_t handle);
int64_t rt_sdl3_live_window_count(void);
int64_t rt_sdl3_normalize_event_type(uint32_t type);
int64_t rt_sdl3_pop_event(void);
int64_t rt_sdl3_event_window(void);
int64_t rt_sdl3_event_sequence(void);
int64_t rt_sdl3_event_timestamp_ns(void);
int64_t rt_sdl3_event_key(void);
int64_t rt_sdl3_event_scancode(void);
int64_t rt_sdl3_event_action(void);
int64_t rt_sdl3_event_modifiers(void);
int64_t rt_sdl3_event_x_milli(void);
int64_t rt_sdl3_event_y_milli(void);
int64_t rt_sdl3_event_dx_milli(void);
int64_t rt_sdl3_event_dy_milli(void);
int64_t rt_sdl3_event_width(void);
int64_t rt_sdl3_event_height(void);
const char* rt_sdl3_event_text(void);
const char* rt_sdl3_last_error(void);
void rt_sdl3_unload(void);

/* ===== Audio (SDL2 queued-device backend) ===== */

int64_t  rt_audio_sdl2_init(void);
int64_t  rt_audio_sdl2_queue_pcm_f64_raw(int64_t handle, int64_t samples_addr,
                                         int64_t sample_count, int64_t channels,
                                         int64_t sample_rate);
int64_t  rt_audio_sdl2_submitted_frames(int64_t handle);
int64_t  rt_audio_sdl2_queued_bytes(int64_t handle);
int64_t  rt_audio_sdl2_underrun_count(int64_t handle);
int64_t  rt_audio_sdl2_live_device_count(void);
int64_t  rt_audio_sdl2_close(int64_t handle);

/* ===== Audio spatial (3D positioning) ===== */

void     rt_audio_set_sound_position(int64_t playback_handle, double x, double y, double z);
void     rt_audio_set_spatialization_enabled(int64_t playback_handle, int64_t enabled);
void     rt_audio_set_listener_position(double x, double y, double z);
void     rt_audio_set_listener_direction(double x, double y, double z);
void     rt_audio_set_listener_world_up(double x, double y, double z);
void     rt_audio_set_sound_min_distance(int64_t playback_handle, double distance);
void     rt_audio_set_sound_max_distance(int64_t playback_handle, double distance);

/* ===== Image Loading (stb_image backend) ===== */

int64_t  rt_image_load(const char* path);
void     rt_image_free(int64_t handle);
int64_t  rt_image_width(int64_t handle);
int64_t  rt_image_height(int64_t handle);
int64_t  rt_image_channels(int64_t handle);
int64_t  rt_image_get_pixel(int64_t handle, int64_t x, int64_t y);

/* ===== Font Rendering (stb_truetype backend) ===== */

int64_t  rt_font_load(const char* path);
int64_t  rt_font_load_bytes(int64_t data_ptr, int64_t size);
int64_t  rt_font_load_array(int64_t bytes);
void     rt_font_free(int64_t handle);
int64_t  rt_font_glyph_bitmap(int64_t font_handle, int64_t codepoint, double size);
int64_t  rt_font_glyph_index(int64_t font_handle, int64_t codepoint);
int64_t  rt_font_glyph_bitmap_index(int64_t font_handle, int64_t glyph_index, double size);
int64_t  rt_font_bitmap_width(int64_t bitmap_handle);
int64_t  rt_font_bitmap_height(int64_t bitmap_handle);
int64_t  rt_font_bitmap_xoff(int64_t bitmap_handle);
int64_t  rt_font_bitmap_yoff(int64_t bitmap_handle);
int64_t  rt_font_bitmap_get_pixel(int64_t bitmap_handle, int64_t x, int64_t y);
void     rt_font_bitmap_free(int64_t bitmap_handle);
int64_t  rt_font_glyph_advance(int64_t font_handle, int64_t codepoint, double size);
int64_t  rt_font_glyph_advance_index(int64_t font_handle, int64_t glyph_index, double size);
int64_t  rt_font_line_height(int64_t font_handle, double size);
int64_t  rt_font_ascent(int64_t font_handle, double size);
int64_t  rt_font_descent(int64_t font_handle, double size);
int64_t  rt_font_line_gap(int64_t font_handle, double size);

/* ===== SDL2 Windowing Runtime ===== */

/* Initialization */
int64_t  rt_sdl2_init(void);
bool     rt_sdl2_quit(void);

/* Window management */
int64_t  rt_sdl2_create_window(const char* title, int64_t width, int64_t height);
bool     rt_sdl2_destroy_window(int64_t handle);
int64_t  rt_sdl2_get_window_width(int64_t handle);
int64_t  rt_sdl2_get_window_height(int64_t handle);
bool     rt_sdl2_set_window_title(int64_t handle, const char* title);

/* Framebuffer present (pixels = SplArray* of packed i64 RGBA) */
bool     rt_sdl2_present_rgba(int64_t window_handle, SplArray* pixels,
                              int64_t width, int64_t height);

/* Event polling (returns event type code: 0=none, 1=quit, 2=keydown, etc.) */
int64_t  rt_sdl2_poll_event(void);
int64_t  rt_sdl2_wait_event(int64_t timeout_ms);
int64_t  rt_sdl2_event_key_code(void);
int64_t  rt_sdl2_event_key_sym(void);
int64_t  rt_sdl2_event_key_mod(void);
const char* rt_sdl2_event_text(void);
int64_t  rt_sdl2_event_mouse_x(void);
int64_t  rt_sdl2_event_mouse_y(void);
int64_t  rt_sdl2_event_mouse_button(void);
int64_t  rt_sdl2_event_wheel_x(void);
int64_t  rt_sdl2_event_wheel_y(void);

/* Keyboard state (polled) */
int64_t  rt_sdl2_is_key_pressed(int64_t scancode);

/* Mouse state (polled) */
int64_t  rt_sdl2_get_mouse_x(void);
int64_t  rt_sdl2_get_mouse_y(void);
int64_t  rt_sdl2_is_mouse_button_pressed(int64_t button);

/* Time */
int64_t  rt_sdl2_get_ticks_ms(void);
int64_t  rt_sdl2_get_ticks_ns(void);

/* Window state */
int64_t  rt_sdl2_window_should_close(void);
bool     rt_sdl2_clear_quit(void);

/* SDL editor-facing aliases. These forward to the existing SDL2 backend. */
int64_t  rt_sdl_init(void);
void     rt_sdl_quit(void);
int64_t  rt_sdl_create_window(const char* title, int64_t width, int64_t height);
void     rt_sdl_destroy_window(int64_t handle);
int64_t  rt_sdl_get_window_width(int64_t handle);
int64_t  rt_sdl_get_window_height(int64_t handle);
void     rt_sdl_set_window_title(int64_t handle, const char* title);
bool     rt_sdl_present_rgba(int64_t window_handle, SplArray* pixels,
                             int64_t width, int64_t height);
int64_t  rt_sdl_poll_event(void);
int64_t  rt_sdl_event_key_sym(void);
int64_t  rt_sdl_event_key_mod(void);
const char* rt_sdl_event_text(void);
int64_t  rt_sdl_event_mouse_x(void);
int64_t  rt_sdl_event_mouse_y(void);
int64_t  rt_sdl_event_mouse_button(void);
int64_t  rt_sdl_window_should_close(void);
void     rt_sdl_clear_quit(void);
int64_t  rt_sdl_event_window_event_id(void);
int64_t  rt_sdl_event_window_data1(void);
int64_t  rt_sdl_event_window_data2(void);

/* Window events */
int64_t  rt_sdl2_event_window_event_id(void);
int64_t  rt_sdl2_event_window_data1(void);
int64_t  rt_sdl2_event_window_data2(void);

/* Window properties */
bool     rt_sdl2_set_window_resizable(int64_t handle, int64_t resizable);
bool     rt_sdl2_set_window_fullscreen_checked(int64_t handle, int64_t fullscreen);
bool     rt_sdl2_set_window_size(int64_t handle, int64_t width, int64_t height);
bool     rt_sdl2_set_window_position(int64_t handle, int64_t x, int64_t y);
int64_t  rt_sdl2_get_window_position_x(int64_t handle);
int64_t  rt_sdl2_get_window_position_y(int64_t handle);
bool     rt_sdl2_show_window(int64_t handle);
bool     rt_sdl2_hide_window(int64_t handle);
bool     rt_sdl2_set_window_minimum_size(int64_t handle, int64_t width, int64_t height);
bool     rt_sdl2_set_window_maximum_size(int64_t handle, int64_t width, int64_t height);
bool     rt_sdl2_minimize_window(int64_t handle);
bool     rt_sdl2_maximize_window(int64_t handle);
bool     rt_sdl2_restore_window(int64_t handle);
bool     rt_sdl2_set_window_bordered(int64_t handle, int64_t bordered);
bool     rt_sdl2_set_window_always_on_top(int64_t handle, int64_t on_top);
bool     rt_sdl2_focus_window(int64_t handle);
int64_t  rt_sdl2_window_flags(int64_t handle);
const char* rt_sdl2_last_error(void);

/* Cursor */
bool     rt_sdl2_set_cursor_visible(int64_t visible);
bool     rt_sdl2_set_cursor_grab(int64_t handle, int64_t grab);
bool     rt_sdl2_warp_mouse(int64_t handle, int64_t x, int64_t y);

/* Clipboard */
const char* rt_sdl2_clipboard_get(void);
bool     rt_sdl2_clipboard_set(const char* text);
int64_t  rt_sdl2_clipboard_has_text(void);

/* ===== GLFW Windowing Runtime ===== */
int64_t rt_glfw_init(void);
void rt_glfw_terminate(void);
int64_t rt_glfw_create_window(const char* title, int64_t width, int64_t height);
int64_t rt_glfw_destroy_window(int64_t handle);
int64_t rt_glfw_present_argb(int64_t handle, SplArray* pixels, int64_t width, int64_t height);
int64_t rt_glfw_present_argb_words_raw(int64_t handle, int64_t pixels_addr, int64_t pixel_count, int64_t width, int64_t height);
int64_t rt_glfw_poll_event(void);
int64_t rt_glfw_pump_events(void);
int64_t rt_glfw_pop_event(void);
int64_t rt_glfw_event_window(void);
int64_t rt_glfw_event_sequence(void);
int64_t rt_glfw_event_timestamp_ns(void);
int64_t rt_glfw_event_key(void);
int64_t rt_glfw_event_scancode(void);
int64_t rt_glfw_event_action(void);
int64_t rt_glfw_event_modifiers(void);
int64_t rt_glfw_event_x_milli(void);
int64_t rt_glfw_event_y_milli(void);
int64_t rt_glfw_event_dx_milli(void);
int64_t rt_glfw_event_dy_milli(void);
int64_t rt_glfw_event_width(void);
int64_t rt_glfw_event_height(void);
const char* rt_glfw_event_text(void);
int64_t rt_glfw_dropped_event_count(void);
int64_t rt_glfw_queued_event_count(void);
int64_t rt_glfw_live_window_count(void);
int64_t rt_glfw_should_close(int64_t handle);
int64_t rt_glfw_set_visible(int64_t handle, int64_t visible);
int64_t rt_glfw_focus(int64_t handle);
int64_t rt_glfw_minimize(int64_t handle);
int64_t rt_glfw_maximize(int64_t handle);
int64_t rt_glfw_restore(int64_t handle);
int64_t rt_glfw_framebuffer_width(int64_t handle);
int64_t rt_glfw_framebuffer_height(int64_t handle);
int64_t rt_glfw_window_width(int64_t handle);
int64_t rt_glfw_window_height(int64_t handle);
int64_t rt_glfw_content_scale_milli(int64_t handle);
int64_t rt_glfw_frame_sequence(int64_t handle);
int64_t rt_glfw_buffer_growth_count(int64_t handle);
const char* rt_glfw_clipboard_get(int64_t handle);
int64_t rt_glfw_clipboard_set(int64_t handle, const char* text);

/* ===== Winit Windowing Runtime (lazy dlopen bridge -> spl_winit) ===== */
int64_t rt_winit_event_loop_new(void);
int64_t rt_winit_event_loop_poll_events(int64_t el, int64_t max);
int64_t rt_winit_window_poll_event(int64_t win, int64_t max);
int64_t rt_winit_event_loop_wait_events(int64_t el, int64_t timeout_ms);
int64_t rt_winit_event_loop_window_count(int64_t el);
bool    rt_winit_event_loop_free(int64_t el);
int64_t rt_winit_window_new(int64_t el, int64_t w, int64_t h, int64_t title);
int64_t rt_winit_window_staging_ptr(int64_t win, int64_t w, int64_t h);
int64_t rt_winit_window_stage_clear(int64_t win, int64_t w, int64_t h, int64_t color);
int64_t rt_winit_window_stage_blit_rect(int64_t window_id, int64_t dst_xy_packed,
                                        int64_t src_wh_packed, int64_t rect_xy_packed,
                                        int64_t rect_wh_packed, int64_t pixels_ptr);
int64_t rt_winit_window_stage_fill_rect(int64_t win, int64_t x, int64_t y,
                                        int64_t w, int64_t h, int64_t color);
int64_t rt_winit_window_present_staged(int64_t win, int64_t w, int64_t h);
bool    rt_winit_window_free(int64_t win);
int64_t rt_winit_window_position_x(int64_t win);
int64_t rt_winit_window_position_y(int64_t win);
int64_t rt_winit_window_set_position(int64_t win, int64_t x, int64_t y);
bool    rt_winit_window_set_fullscreen(int64_t win, bool on);
bool    rt_winit_window_is_fullscreen(int64_t win);
int64_t rt_winit_window_set_decorations(int64_t window_id, int64_t decorated);
int64_t rt_winit_window_drag(int64_t window_id);
int64_t rt_winit_window_drag_resize(int64_t window_id, int64_t dir_code);
int64_t rt_winit_window_set_minimized(int64_t window_id, int64_t minimized);
int64_t rt_winit_window_set_maximized(int64_t window_id, int64_t maximized);
int64_t rt_winit_window_is_maximized(int64_t window_id);
int64_t rt_winit_window_inner_width(int64_t win);
int64_t rt_winit_window_inner_height(int64_t win);
int64_t rt_winit_window_surface_kind(int64_t win);
int64_t rt_winit_window_surface_display(int64_t win);
int64_t rt_winit_window_surface_window(int64_t win);
int64_t rt_winit_window_scale_factor_milli(int64_t win);
int64_t rt_winit_event_get_type(int64_t ev);
int64_t rt_winit_event_get_window_id(int64_t ev);
int64_t rt_winit_event_window_x(int64_t ev);
int64_t rt_winit_event_window_y(int64_t ev);
int64_t rt_winit_event_key_scancode(int64_t ev);
int64_t rt_winit_event_key_keycode(int64_t ev);
int64_t rt_winit_event_key_pressed(int64_t ev);
int64_t rt_winit_event_key_packed(int64_t ev);
int64_t rt_winit_event_key_shifted(int64_t ev);
int64_t rt_winit_event_text_len(int64_t ev);
int64_t rt_winit_event_text_byte(int64_t ev, int64_t index);
int64_t rt_winit_event_mouse_button(int64_t ev);
int64_t rt_winit_event_mouse_pressed(int64_t ev);
int64_t rt_winit_event_mouse_x_milli(int64_t ev);
int64_t rt_winit_event_mouse_y_milli(int64_t ev);
int64_t rt_winit_event_wheel_x_milli(int64_t ev);
int64_t rt_winit_event_wheel_y_milli(int64_t ev);
bool    rt_winit_event_free(int64_t ev);

/* Display info */
int64_t  rt_sdl2_get_num_displays(void);
const char* rt_sdl2_get_display_name(int64_t index);
int64_t  rt_sdl2_get_display_bounds_x(int64_t index);
int64_t  rt_sdl2_get_display_bounds_y(int64_t index);
int64_t  rt_sdl2_get_display_bounds_w(int64_t index);
int64_t  rt_sdl2_get_display_bounds_h(int64_t index);
double   rt_sdl2_get_display_dpi(int64_t index);
int64_t  rt_sdl2_get_display_usable_x(int64_t index);
int64_t  rt_sdl2_get_display_usable_y(int64_t index);
int64_t  rt_sdl2_get_display_usable_w(int64_t index);
int64_t  rt_sdl2_get_display_usable_h(int64_t index);

/* ===== Panic / Abort ===== */

/* SPL_WEAK: portable spelling of `__attribute__((weak))`.
 *
 * cl.exe (MSVC proper) has no `__attribute__` syntax at all -- it is a hard
 * parse error (C2143/C2059), which is what blocked the embedded runtime-compile
 * path on the Windows MSVC lane. MSVC has no weak-symbol concept either, so the
 * only portable expansion there is nothing: the definition becomes strong.
 *
 * CROSS-PLATFORM: gated on `_MSC_VER && !__clang__`, so clang-cl (which DOES
 * accept the attribute, and whose weak-external lowering the SPL_CLI_ARGS_WEAK
 * note below depends on) is byte-identical, as are Linux, macOS and FreeBSD. */
/* Windows <sys/stat.h> defines _S_IFMT/_S_IFDIR/_S_IFREG but none of the POSIX
 * classification macros. runtime.c carried private copies of these, so every
 * OTHER translation unit that used them -- runtime_native.c uses S_ISREG/S_ISDIR
 * in nine places -- compiled them as implicit function calls instead, which C
 * permits with only a warning and which then fail at link:
 *
 *     LNK2019: unresolved external symbol S_ISDIR referenced in
 *              rt_io_file_meta_flags
 *
 * Defining them in the shared header fixes every consumer at once. The
 * `#ifndef` guards keep runtime.c's own copies harmless, and POSIX hosts, which
 * already provide the real macros, are unaffected. */
#ifdef _WIN32
#include <sys/stat.h>
#ifndef S_ISDIR
#define S_ISDIR(m) (((m) & _S_IFMT) == _S_IFDIR)
#endif
#ifndef S_ISREG
#define S_ISREG(m) (((m) & _S_IFMT) == _S_IFREG)
#endif
#endif

#if defined(_MSC_VER) && !defined(__clang__)
#  define SPL_WEAK
#else
#  define SPL_WEAK __attribute__((weak))
#endif

/* Hosted ELF C runtime linked BESIDE the Rust archive libsimple_native_all.a.
 * That link (Linux/FreeBSD native_all) always carries
 * --allow-multiple-definition with the C objects first, so a STRONG C
 * definition owns its name, but a WEAK one silently loses to the Rust strong
 * copy whenever that archive member is pulled in for any other symbol, while
 * the C allocator / string / array owners stay C (builder3, 2026-12-08: 26
 * weak C rt_* names lost; PR #15521). Among the runtime composers in
 * runtime_compiler.spl it is the only hosted ELF one that passes
 * SIMPLE_RUNTIME_MEMORY_OWNER without SIMPLE_CORE_C_STANDALONE; Stage4,
 * core-C, alloc-observer, dynload and the cargo-built runtime_sffi_c all
 * differ. Some C-only check scripts under scripts/check/ also pass that pair,
 * so they get strong definitions too; they link no Rust peer, and a strong
 * definition is harmless there. SimpleOS (__simpleos__) and
 * non-hosted builds keep their pure-Simple owners. Mach-O/COFF are not ELF:
 * they cede strong C names from the Rust archive at link time instead.
 * SPL_RUST_PEER_WEAK: weak everywhere it was weak before, strong in exactly
 * this composition. Use it for a C definition whose family (handle,
 * string, array or per-thread state) the C runtime owns. Deliberate
 * "a real provider may replace this" fallbacks stay plain weak and are
 * listed in scripts/check/hosted_rust_peer_weak_allowlist.txt, which
 * scripts/check/check-hosted-rust-peer-weak-owner.shs enforces. */
#if defined(__ELF__) && defined(SIMPLE_RUNTIME_MEMORY_OWNER) && \
    !defined(SIMPLE_CORE_C_STANDALONE) && !defined(__simpleos__) && \
    defined(__STDC_HOSTED__) && __STDC_HOSTED__
#  define SPL_HOSTED_RUST_ARCHIVE_PEER 1
#  define SPL_RUST_PEER_WEAK
#else
#  define SPL_RUST_PEER_WEAK SPL_WEAK
#endif

#ifdef _MSC_VER
__declspec(noreturn) void spl_panic(const char* msg);
#else
void     spl_panic(const char* msg) __attribute__((noreturn));
#endif
void     panic(int64_t msg);

/* ===== SIMD Text Dispatch ===== */

void     simd_text_init(void);
bool     rt_simd_has_sse(void);
bool     rt_simd_has_avx(void);
bool     rt_simd_has_avx2(void);
bool     rt_x86_avx512_os_state_usable(void);
bool     rt_simd_has_neon(void);
bool     rt_simd_has_rvv(void);

/* ===== Engine2D CPU SIMD Span Kernels ===== */

int64_t  rt_engine2d_simd_fill_u32(SplArray* dst, int64_t offset, int64_t count, int64_t color);
int64_t  rt_engine2d_simd_copy_u32(SplArray* dst, int64_t dst_off, SplArray* src, int64_t src_off, int64_t count);
SplArray* rt_engine2d_simd_fill_span_u32(SplArray* dst, int64_t offset, int64_t count, int64_t color);
SplArray* rt_engine2d_simd_copy_span_u32(SplArray* dst, int64_t dst_off, SplArray* src, int64_t src_off, int64_t count);
SplArray* rt_engine2d_simd_blend_span_u32(SplArray* dst, int64_t dst_off, SplArray* src, int64_t src_off, int64_t count);
SplArray* rt_engine2d_simd_blend_const_span_u32(SplArray* dst, int64_t offset, int64_t count, int64_t const_color);

/* RETURN-style row kernels: build and return a NEW SplArray of packed i64 pixels. */
SplArray* rt_simd_fill_row_u32(int64_t count, int64_t color);
SplArray* rt_simd_copy_row_u32(SplArray* src);
SplArray* rt_engine2d_simd_fill_row_u32(int64_t count, int64_t color);
SplArray* rt_engine2d_simd_fill_rows_u32(int64_t width, int64_t height,
                                         int64_t color, int64_t worker_limit);
SplArray* rt_engine2d_simd_copy_row_u32(SplArray* src);
SplArray* rt_engine2d_simd_blend_row_u32(SplArray* dst, SplArray* src);

/* ===== Generic OpenCL ICD Runtime Hooks ===== */

bool     rt_opencl_is_available(void);
int64_t  rt_opencl_platform_count(void);
int64_t  rt_opencl_create_context(int64_t platform);
int64_t  rt_opencl_create_queue(int64_t context);
int64_t  rt_opencl_create_program(int64_t context, const uint8_t* source_ptr, uint64_t source_len);
bool     rt_opencl_build_program(int64_t program);
int64_t  rt_opencl_create_kernel(int64_t program, const uint8_t* name_ptr, uint64_t name_len);
int64_t  rt_opencl_mem_alloc(int64_t context, int64_t size);
bool     rt_opencl_mem_free(int64_t buffer);
bool     rt_opencl_write_buffer(int64_t queue, int64_t buffer, int64_t host_ptr, int64_t size);
bool     rt_opencl_write_buffer_at(int64_t queue, int64_t buffer, int64_t host_ptr, int64_t size, int64_t offset);
bool     rt_opencl_read_buffer(int64_t queue, int64_t buffer, int64_t host_ptr, int64_t size);
bool     rt_opencl_set_kernel_arg_i64(int64_t kernel, int64_t index, int64_t value);
bool     rt_opencl_set_kernel_arg_buffer(int64_t kernel, int64_t index, int64_t buffer);
bool     rt_opencl_enqueue_ndrange(int64_t queue, int64_t kernel, int64_t gx, int64_t gy, int64_t gz, int64_t lx, int64_t ly, int64_t lz);
bool     rt_opencl_finish(int64_t queue);
bool     rt_opencl_release_kernel(int64_t kernel);
bool     rt_opencl_release_program(int64_t program);
bool     rt_opencl_release_queue(int64_t queue);
bool     rt_opencl_release_context(int64_t context);

/* ===== SIMD UTF-8 Operations ===== */

int64_t  rt_text_count_codepoints_cached(int64_t value);
int64_t  rt_text_count_codepoints(int64_t value);
int64_t  rt_text_validate_utf8(int64_t value);
int64_t  rt_text_validate_utf8_bytes(const uint8_t* data, uint64_t len);

/* ===== UTF-8 slice-boundary audit (COUNTING MODE, stage 1) =====
 * Level-gated by SIMPLE_UTF8_SLICE_AUDIT, DEFAULT OFF. Records a violation
 * when a slice turns valid UTF-8 into invalid UTF-8; never fails. Defined in
 * runtime_simd_utf8.c. See that file for the full contract. */

#define RT_TEXT_SLICE_SITE_RT_SLICE_C      0
#define RT_TEXT_SLICE_SITE_SPL_STR_SLICE   1
#define RT_TEXT_SLICE_SITE_SPL_LEGACY      2
#define RT_TEXT_SLICE_SITE_RT_SLICE_SIMPLE 3
#define RT_TEXT_SLICE_SITE_SELF_TEST       4

int64_t  rt_text_slice_audit_level(void);
int64_t  rt_text_slice_audit_violations(void);
int64_t  rt_text_slice_audit_note(int site_id, const char* site_name,
                                  int64_t start, int64_t end,
                                  const uint8_t* src, uint64_t src_len,
                                  const uint8_t* out, uint64_t out_len);
int64_t  rt_text_slice_audit_note_range(int64_t src, int64_t src_len,
                                        int64_t begin, int64_t finish);
int64_t  rt_text_slice_audit_self_test(void);
int64_t  rt_text_find_invalid_utf8(int64_t value);

/* ===== SIMD String Search & Equality ===== */

int64_t  rt_simd_str_search(int64_t haystack, int64_t needle);
int64_t  rt_simd_str_last_index_of(int64_t haystack, int64_t needle);
int64_t  rt_simd_str_equal(int64_t a, int64_t b);

/* ===== SIMD ASCII Case Operations ===== */

int64_t  rt_text_is_ascii(int64_t value);
int64_t  rt_text_to_upper_ascii(int64_t value);
int64_t  rt_text_to_lower_ascii(int64_t value);

/* ===== String Index (char↔byte offset conversion) ===== */

int64_t  rt_swi_build(int64_t value);
int64_t  rt_swi_char_to_byte(int64_t handle, int64_t char_idx);
int64_t  rt_swi_byte_to_char(int64_t handle, int64_t byte_idx);
void     rt_swi_free(int64_t handle);

int64_t  rt_rank_select_build(int64_t value);
int64_t  rt_rank_query(int64_t handle, int64_t pos);
int64_t  rt_select_query(int64_t handle, int64_t k);
void     rt_rank_select_free(int64_t handle);

/* ===== Reserved-Field Cache Helpers ===== */

/* Workspace storage ABI: tagged text, scalar leases, no cleanup side effects. */
#include "runtime_workspace_storage_v1.h"
#include "runtime_retained_private_credential_v1.h"
#include "runtime_privdrop_v1.h"

/* Forward decl: RtCoreString is defined in runtime_native.c */
struct RtCoreString;
void     rt_str_cache_cp_count(struct RtCoreString* s, uint64_t count);
int64_t  rt_str_cached_cp_count(struct RtCoreString* s);
void     rt_str_set_ascii_flag(struct RtCoreString* s, int is_ascii);
int      rt_str_is_ascii_cached(struct RtCoreString* s);

/* ---- Shared static-inline bodies (dedup of per-lane runtime copies) --------
 * Several runtime TUs are compiled into different, mutually exclusive build
 * lanes and each must keep defining its own exported symbols. The bodies that
 * were byte-identical copies live here instead; each TU keeps a one-line
 * wrapper so symbol provision per lane is unchanged. */

/* Hex digit value, or -1. Used by runtime.c and runtime_tls_hosted.c. */
static inline int rt__shared_hex_digit_value(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

/* Decode 2*blen hex chars into out[blen]; 0 on success, -1 on a bad digit. */
static inline int rt__shared_hex_decode_into(const char* hex, size_t blen, uint8_t* out) {
    for (size_t i = 0; i < blen; i++) {
        int hi = rt__shared_hex_digit_value(hex[2 * i]);
        int lo = rt__shared_hex_digit_value(hex[2 * i + 1]);
        if (hi < 0 || lo < 0) return -1;
        out[i] = (uint8_t)((hi << 4) | lo);
    }
    return 0;
}

/* Encode n bytes as lowercase hex plus NUL into out[2n+1]. */
static inline void rt__shared_hex_encode_into(const uint8_t* data, size_t n, char* out) {
    static const char digits[] = "0123456789abcdef";
    for (size_t i = 0; i < n; i++) {
        out[2 * i] = digits[(data[i] >> 4) & 0x0F];
        out[2 * i + 1] = digits[data[i] & 0x0F];
    }
    out[2 * n] = '\0';
}

/* Little-endian u32 from 4 bytes (byte-wise: no alignment/endian assumption). */
static inline uint32_t rt__shared_read_u32_le(const uint8_t* p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

/* FNV-1a 64-bit; NULL hashes to the offset basis. */
static inline uint64_t rt__shared_str_hash(const char* s) {
    uint64_t h = 14695981039346656037ULL;
    if (!s) return h;
    while (*s) {
        h ^= (uint64_t)(unsigned char)*s++;
        h *= 1099511628211ULL;
    }
    return h;
}

/* Free a rt_dir_list result: each entry, then the array. */
static inline void rt__shared_dir_list_free(const char** entries, int64_t count) {
    if (!entries) return;
    for (int64_t i = 0; i < count; i++) free((void*)entries[i]);
    free((void*)entries);
}

/* Text bytes of a tagged heap string or a raw char* (> 4096); NULL otherwise. */
static inline const char* rt__shared_file_text_at_string_data(int64_t value, int64_t* len_out) {
    const uint64_t tag_mask = 0x7ULL;
    const uint64_t heap_tag = 0x1ULL;
    uint64_t raw = (uint64_t)value;
    if ((raw & tag_mask) == heap_tag) {
        const uint8_t* data = rt_string_data(value);
        int64_t len = rt_string_len(value);
        if (data) {
            *len_out = len;
            return (const char*)data;
        }
    }
    if (raw > 4096) {
        const char* s = (const char*)(uintptr_t)raw;
        *len_out = (int64_t)strlen(s);
        return s;
    }
    *len_out = 0;
    return NULL;
}

#if defined(_WIN32)
/* rt_secure_temp_dir failure diagnostic (stderr). Caller passes the Win32
 * error captured at the failure site and whether the quiet env knob is set;
 * each TU reads that knob its own way (getenv vs rt_env_present). */
static inline void rt__shared_secure_temp_dir_diag(const char* stage, unsigned long err,
                                                   int quiet, const char* detail) {
    if (quiet) return;
    fprintf(stderr, "rt_secure_temp_dir: %s failed (GetLastError=%lu) %s\n",
            stage, err, detail ? detail : "");
    fflush(stderr);
}
#endif

/* Raw pixel transfer (runtime_native.c) */
int64_t  rt_write_u32s_to_raw(int64_t ptr, int64_t values);
int64_t  rt_write_u32s_strided_to_raw(int64_t ptr, int64_t capacity_bytes,
                                      int64_t destination_row_bytes, int64_t values,
                                      int64_t source_stride, int64_t source_x,
                                      int64_t source_y, int64_t width, int64_t height);

/* Raw pixel transfer (runtime_native.c) */
int64_t  rt_write_u32s_to_raw(int64_t ptr, int64_t values);
int64_t  rt_write_u32s_strided_to_raw(int64_t ptr, int64_t capacity_bytes,
                                      int64_t destination_row_bytes, int64_t values,
                                      int64_t source_stride, int64_t source_x,
                                      int64_t source_y, int64_t width, int64_t height);

/* ===== Structured Logging (runtime_native.c) ===== */
void     rt_log_set_global_level(int64_t level);
int64_t  rt_log_get_global_level(void);
void     rt_log_set_scope_level(const uint8_t* scope_ptr, uint64_t scope_len, int64_t level);
int64_t  rt_log_get_scope_level(const uint8_t* scope_ptr, uint64_t scope_len);
void     rt_log_clear_scope_levels(void);
void     rt_log_emit(int64_t level, const uint8_t* scope_ptr, uint64_t scope_len,
                     const uint8_t* msg_ptr, uint64_t msg_len);
int64_t  rt_log_is_enabled(int64_t level, const uint8_t* scope_ptr, uint64_t scope_len);

/* ===== Collections / Network / Coverage / Host GPU (runtime_native.c, runtime_coverage_core.c) ===== */
int64_t  rt_range(int64_t start, int64_t end);
int64_t  rt_dns_lookup_timeout_ms(int64_t hostname_value, int64_t timeout_ms);
int64_t  rt_dns_lookup_start(int64_t hostname_value);
int64_t  rt_dns_lookup_poll(int64_t handle);
bool     rt_dns_lookup_cancel(int64_t handle);
int64_t  rt_browser_http_job_start(int64_t scheme, int64_t host, int64_t port,
                                   int64_t request, int64_t timeout_ms);
int64_t  rt_browser_http_job_start_public_limited(int64_t scheme, int64_t host, int64_t port,
                                                  int64_t request, int64_t timeout_ms,
                                                  int64_t max_response_bytes);
int64_t  rt_browser_http_job_poll(int64_t handle);
int64_t  rt_browser_http_job_take_response(int64_t handle);
int64_t  rt_browser_http_job_take_error(int64_t handle);
bool     rt_browser_http_job_cancel(int64_t handle);
bool     rt_browser_http_job_free(int64_t handle);
int64_t  rt_host_gpu_queue_emit_payload(int64_t lane_code, int64_t kind_code, int64_t payload_size,
                                        int64_t backend_handle, int64_t payload_hash);
char*    rt_coverage_dump_sdn_cstr(void);

#ifdef __cplusplus
}
#endif

#endif /* SPL_RUNTIME_H */
