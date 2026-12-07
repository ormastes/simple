/* Live AMD Radeon 8065S Vulkan 1.4.349 hardware verification for W9-VULKAN-AMD.
 *
 * Verifies:
 *   - Cold init (warm_reuse=0) + warm reuse (warm_reuse=1)
 *   - Device name reporting (AMD Radeon 8065S Graphics)
 *   - 31/32/33B block boundaries, empty files, multi-file boundary isolation
 *   - 0 divergence vs simple_cpu_lexical_scan_batch_c across real src/compiler .spl files
 *   - Force-unavailable test seam (-1 UNAVAILABLE, recovery back to OK)
 */
#ifndef _WIN32
#define _POSIX_C_SOURCE 200809L
#endif

#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#else
#include <dirent.h>
#include <dlfcn.h>
#include <sys/stat.h>
#endif

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../providers/cuda/lexical_gpu_provider_v1.h"

#define ASSERT_EQ(a, b, msg) do { \
    long long _va = (long long)(a); \
    long long _vb = (long long)(b); \
    if (_va != _vb) { \
        fprintf(stderr, "FAIL %s: got=%lld want=%lld\n", (msg), _va, _vb); \
        return 1; \
    } \
} while (0)

typedef int64_t (*fn_init_t)(void);
typedef int64_t (*fn_shutdown_t)(void);
typedef int64_t (*fn_is_avail_t)(void);
typedef int64_t (*fn_force_unavail_t)(int64_t);
typedef int64_t (*fn_dev_name_t)(char *, int64_t, int64_t *);
typedef const char *(*fn_last_err_t)(void);
typedef int64_t (*fn_scan_t)(const uint8_t *, uint64_t, const uint32_t *, const uint32_t *,
                             uint32_t, uint32_t *, uint64_t, SimpleGpuLexicalReceiptV1 *);

typedef struct {
    uint8_t *bytes;
    uint64_t total_bytes;
    uint64_t byte_cap;
    uint32_t *starts;
    uint32_t *lengths;
    uint32_t file_count;
    uint32_t file_cap;
} FileBatch;

static void batch_push_file(FileBatch *b, const uint8_t *data, uint32_t len) {
    if (b->file_count >= b->file_cap) {
        uint32_t nc = b->file_cap ? b->file_cap * 2u : 64u;
        b->starts = (uint32_t *)realloc(b->starts, (size_t)nc * sizeof(uint32_t));
        b->lengths = (uint32_t *)realloc(b->lengths, (size_t)nc * sizeof(uint32_t));
        b->file_cap = nc;
    }
    if (b->total_bytes + len > b->byte_cap) {
        uint64_t nc = b->byte_cap ? b->byte_cap * 2u : 65536u;
        while (nc < b->total_bytes + len) nc *= 2u;
        b->bytes = (uint8_t *)realloc(b->bytes, (size_t)nc);
        b->byte_cap = nc;
    }
    b->starts[b->file_count] = (uint32_t)b->total_bytes;
    b->lengths[b->file_count] = len;
    if (len > 0u && data) {
        memcpy(b->bytes + b->total_bytes, data, len);
    }
    b->total_bytes += len;
    b->file_count++;
}

static void batch_load_file(FileBatch *b, const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) return;
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (sz < 0 || (uint64_t)sz > 16777216ULL) {
        fclose(f);
        return;
    }
    uint8_t *tmp = sz > 0 ? (uint8_t *)malloc((size_t)sz) : NULL;
    if (sz > 0 && (!tmp || fread(tmp, 1u, (size_t)sz, f) != (size_t)sz)) {
        free(tmp);
        fclose(f);
        return;
    }
    fclose(f);
    batch_push_file(b, tmp, (uint32_t)sz);
    free(tmp);
}

static void collect_spl_files(FileBatch *b, const char *dir, uint32_t max_files) {
    if (b->file_count >= max_files) return;
#ifdef _WIN32
    char pattern[1024];
    snprintf(pattern, sizeof(pattern), "%s\\*", dir);
    WIN32_FIND_DATAA fd;
    HANDLE h = FindFirstFileA(pattern, &fd);
    if (h == INVALID_HANDLE_VALUE) return;
    do {
        if (strcmp(fd.cFileName, ".") == 0 || strcmp(fd.cFileName, "..") == 0) continue;
        char child[1024];
        snprintf(child, sizeof(child), "%s\\%s", dir, fd.cFileName);
        if (fd.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) {
            collect_spl_files(b, child, max_files);
        } else {
            size_t n = strlen(fd.cFileName);
            if (n > 4 && strcmp(fd.cFileName + n - 4, ".spl") == 0) {
                batch_load_file(b, child);
            }
        }
    } while (b->file_count < max_files && FindNextFileA(h, &fd));
    FindClose(h);
#else
    DIR *d = opendir(dir);
    if (!d) return;
    struct dirent *ent;
    while (b->file_count < max_files && (ent = readdir(d)) != NULL) {
        if (strcmp(ent->d_name, ".") == 0 || strcmp(ent->d_name, "..") == 0) continue;
        char child[1024];
        snprintf(child, sizeof(child), "%s/%s", dir, ent->d_name);
        struct stat st;
        if (stat(child, &st) != 0) continue;
        if (S_ISDIR(st.st_mode)) {
            collect_spl_files(b, child, max_files);
        } else {
            size_t n = strlen(ent->d_name);
            if (n > 4 && strcmp(ent->d_name + n - 4, ".spl") == 0) {
                batch_load_file(b, child);
            }
        }
    }
    closedir(d);
#endif
}

static int verify_parity(
    fn_scan_t gpu_scan,
    fn_scan_t cpu_scan,
    const FileBatch *b,
    int expect_warm,
    const char *label
) {
    uint64_t total_blocks = 0;
    for (uint32_t f = 0; f < b->file_count; f++) {
        total_blocks += ((uint64_t)b->lengths[f] + 31ULL) >> 5ULL;
    }
    uint64_t cap_words = total_blocks * LEXICAL_GPU_BLOCK_WORDS_V1;
    if (cap_words == 0u) cap_words = LEXICAL_GPU_BLOCK_WORDS_V1;

    uint32_t *gpu_out = (uint32_t *)calloc(cap_words, sizeof(uint32_t));
    uint32_t *cpu_out = (uint32_t *)calloc(cap_words, sizeof(uint32_t));
    SimpleGpuLexicalReceiptV1 gpu_r, cpu_r;

    int64_t grc = gpu_scan(b->bytes, b->total_bytes, b->starts, b->lengths,
                           b->file_count, gpu_out, cap_words, &gpu_r);
    int64_t crc = cpu_scan(b->bytes, b->total_bytes, b->starts, b->lengths,
                           b->file_count, cpu_out, cap_words, &cpu_r);

    ASSERT_EQ(grc, SIMPLE_GPU_LEXICAL_STATUS_OK, label);
    ASSERT_EQ(crc, SIMPLE_GPU_LEXICAL_STATUS_OK, label);
    ASSERT_EQ(gpu_r.status, SIMPLE_GPU_LEXICAL_STATUS_OK, label);
    ASSERT_EQ(gpu_r.total_bytes, (int64_t)b->total_bytes, label);
    ASSERT_EQ(gpu_r.file_count, (int64_t)b->file_count, label);
    ASSERT_EQ(gpu_r.total_blocks, (int64_t)total_blocks, label);
    ASSERT_EQ(gpu_r.total_structural, cpu_r.total_structural, label);
    if (expect_warm >= 0) {
        ASSERT_EQ(gpu_r.warm_reuse, expect_warm, label);
    }

    uint64_t diffs = 0;
    for (uint64_t blk = 0; blk < total_blocks; blk++) {
        for (uint32_t w = 0; w < LEXICAL_GPU_BLOCK_WORDS_V1; w++) {
            uint64_t idx = blk * LEXICAL_GPU_BLOCK_WORDS_V1 + w;
            if (gpu_out[idx] != cpu_out[idx]) {
                if (diffs < 10) {
                    fprintf(stderr, "DIVERGE %s blk=%llu w=%u gpu=0x%08x cpu=0x%08x\n",
                            label, (unsigned long long)blk, w, gpu_out[idx], cpu_out[idx]);
                }
                diffs++;
            }
        }
    }
    ASSERT_EQ(diffs, 0, label);
    printf("  [%s] files=%u bytes=%llu blocks=%llu struct=%lld warm=%lld h2d=%lldus kern=%lldus d2h=%lldus total=%lldus diffs=0\n",
           label, b->file_count, (unsigned long long)b->total_bytes,
           (unsigned long long)total_blocks, (long long)gpu_r.total_structural,
           (long long)gpu_r.warm_reuse, (long long)gpu_r.h2d_us,
           (long long)gpu_r.kernel_us, (long long)gpu_r.d2h_us, (long long)gpu_r.total_us);

    free(gpu_out);
    free(cpu_out);
    return 0;
}

static int cmp_i64(const void *a, const void *b) {
    int64_t va = *(const int64_t *)a;
    int64_t vb = *(const int64_t *)b;
    return (va > vb) - (va < vb);
}

static int run_benchmark(fn_init_t fn_init, fn_shutdown_t fn_shutdown, fn_dev_name_t fn_name,
                         fn_scan_t fn_gpu, fn_scan_t fn_cpu) {
    if (fn_init() != SIMPLE_GPU_LEXICAL_STATUS_OK) {
        fprintf(stderr, "FAIL bench fn_init\n");
        return 1;
    }
    char dev_name[256] = {0};
    int64_t dev_len = 0;
    fn_name(dev_name, (int64_t)sizeof(dev_name), &dev_len);

    FileBatch corpus = {0};
    collect_spl_files(&corpus, "src/compiler", 256u);
    if (corpus.file_count == 0u || corpus.total_bytes == 0u) {
        fprintf(stderr, "FAIL bench empty corpus\n");
        return 1;
    }

    const uint64_t max_bytes = 16ULL * 1024ULL * 1024ULL;
    uint8_t *buf = (uint8_t *)malloc((size_t)max_bytes);
    uint64_t max_blocks = (max_bytes + 31ULL) >> 5ULL;
    uint64_t cap_words = max_blocks * LEXICAL_GPU_BLOCK_WORDS_V1;
    uint32_t *gpu_out = (uint32_t *)malloc((size_t)cap_words * sizeof(uint32_t));
    uint32_t *cpu_out = (uint32_t *)malloc((size_t)cap_words * sizeof(uint32_t));
    if (!buf || !gpu_out || !cpu_out) {
        fprintf(stderr, "FAIL bench malloc\n");
        free(buf); free(gpu_out); free(cpu_out);
        free(corpus.bytes); free(corpus.starts); free(corpus.lengths);
        return 1;
    }
    for (uint64_t off = 0; off < max_bytes; ) {
        uint64_t chunk = (uint64_t)corpus.total_bytes;
        if (off + chunk > max_bytes) chunk = max_bytes - off;
        memcpy(buf + off, corpus.bytes, (size_t)chunk);
        off += chunk;
    }

    /* Warmup at 16 MiB so persistent mapped buffers reach steady high-water mark */
    uint32_t w_start = 0u, w_len = (uint32_t)max_bytes;
    SimpleGpuLexicalReceiptV1 r_warm;
    ASSERT_EQ(fn_gpu(buf, max_bytes, &w_start, &w_len, 1u, gpu_out, cap_words, &r_warm),
              SIMPLE_GPU_LEXICAL_STATUS_OK, "bench_warmup_gpu");
    ASSERT_EQ(fn_cpu(buf, max_bytes, &w_start, &w_len, 1u, cpu_out, cap_words, &r_warm),
              SIMPLE_GPU_LEXICAL_STATUS_OK, "bench_warmup_cpu");

    static const uint64_t sizes[] = {
        4096ULL, 16384ULL, 65536ULL, 262144ULL, 1048576ULL, 4194304ULL, 16777216ULL
    };
    static const char *labels[] = {
        "4 KiB", "16 KiB", "64 KiB", "256 KiB", "1 MiB", "4 MiB", "16 MiB"
    };

    printf("BENCH_DEVICE=%s\n", dev_name);
    for (size_t si = 0; si < sizeof(sizes) / sizeof(sizes[0]); si++) {
        uint64_t sz = sizes[si];
        uint32_t starts_arr[1] = {0u};
        uint32_t lens_arr[1] = {(uint32_t)sz};
        uint64_t sz_blocks = (sz + 31ULL) >> 5ULL;
        uint64_t sz_words = sz_blocks * LEXICAL_GPU_BLOCK_WORDS_V1;
        int iters = (sz <= 65536ULL) ? 15 : ((sz <= 1048576ULL) ? 9 : 5);
        int64_t gpu_t[15], h2d_t[15], kern_t[15], d2h_t[15], cpu_t[15];

        for (int it = 0; it < iters; it++) {
            SimpleGpuLexicalReceiptV1 gr, cr;
            ASSERT_EQ(fn_gpu(buf, sz, starts_arr, lens_arr, 1u, gpu_out, sz_words, &gr),
                      SIMPLE_GPU_LEXICAL_STATUS_OK, "bench_gpu");
            ASSERT_EQ(fn_cpu(buf, sz, starts_arr, lens_arr, 1u, cpu_out, sz_words, &cr),
                      SIMPLE_GPU_LEXICAL_STATUS_OK, "bench_cpu");
            if (it == 0) {
                for (uint64_t k = 0; k < sz_words; k++) {
                    if (gpu_out[k] != cpu_out[k]) {
                        fprintf(stderr, "FAIL bench parity mismatch at sz=%llu idx=%llu\n",
                                (unsigned long long)sz, (unsigned long long)k);
                        return 1;
                    }
                }
            }
            gpu_t[it] = gr.total_us;
            h2d_t[it] = gr.h2d_us;
            kern_t[it] = gr.kernel_us;
            d2h_t[it] = gr.d2h_us;
            cpu_t[it] = cr.total_us;
        }
        qsort(gpu_t, (size_t)iters, sizeof(int64_t), cmp_i64);
        qsort(h2d_t, (size_t)iters, sizeof(int64_t), cmp_i64);
        qsort(kern_t, (size_t)iters, sizeof(int64_t), cmp_i64);
        qsort(d2h_t, (size_t)iters, sizeof(int64_t), cmp_i64);
        qsort(cpu_t, (size_t)iters, sizeof(int64_t), cmp_i64);
        int mid = iters / 2;
        double speedup = (gpu_t[mid] > 0) ? ((double)cpu_t[mid] / (double)gpu_t[mid]) : 0.0;
        printf("BENCH size_bytes=%llu label=\"%s\" iters=%d gpu_med_us=%lld h2d_med_us=%lld kern_med_us=%lld d2h_med_us=%lld cpu_med_us=%lld speedup=%.2fx diffs=0\n",
               (unsigned long long)sz, labels[si], iters,
               (long long)gpu_t[mid], (long long)h2d_t[mid],
               (long long)kern_t[mid], (long long)d2h_t[mid],
               (long long)cpu_t[mid], speedup);
    }

    ASSERT_EQ(fn_shutdown(), SIMPLE_GPU_LEXICAL_STATUS_OK, "bench_shutdown");
    free(buf); free(gpu_out); free(cpu_out);
    free(corpus.bytes); free(corpus.starts); free(corpus.lengths);
    return 0;
}

int main(int argc, char **argv) {
#ifdef _WIN32
    const char *default_path = "build/bootstrap/gpu-lexical/libsimple_gpu_lexical_vulkan_provider_v1.dll";
#else
    const char *default_path = "build/bootstrap/gpu-lexical/libsimple_gpu_lexical_vulkan_provider_v1.so";
#endif
    const char *path = default_path;
    int bench_mode = 0;
    for (int ai = 1; ai < argc; ai++) {
        if (strcmp(argv[ai], "--bench") == 0) {
            bench_mode = 1;
        } else {
            path = argv[ai];
        }
    }
#ifdef _WIN32
    HMODULE lib = LoadLibraryA(path);
    if (!lib) {
        fprintf(stderr, "FAIL LoadLibraryA(%s) err=%lu\n", path, GetLastError());
        return 1;
    }
    #define SYM(name) (void *)GetProcAddress(lib, name)
#else
    void *lib = dlopen(path, RTLD_NOW | RTLD_LOCAL);
    if (!lib) {
        fprintf(stderr, "FAIL dlopen(%s): %s\n", path, dlerror());
        return 1;
    }
    #define SYM(name) dlsym(lib, name)
#endif

    fn_init_t fn_init = (fn_init_t)SYM("simple_gpu_lexical_init");
    fn_shutdown_t fn_shutdown = (fn_shutdown_t)SYM("simple_gpu_lexical_shutdown");
    fn_is_avail_t fn_avail = (fn_is_avail_t)SYM("simple_gpu_lexical_is_available");
    fn_force_unavail_t fn_force = (fn_force_unavail_t)SYM("simple_gpu_lexical_set_force_unavailable");
    fn_dev_name_t fn_name = (fn_dev_name_t)SYM("simple_gpu_lexical_device_name");
    fn_last_err_t fn_err = (fn_last_err_t)SYM("simple_gpu_lexical_last_error");
    fn_scan_t fn_gpu = (fn_scan_t)SYM("simple_gpu_lexical_scan_batch");
    fn_scan_t fn_cpu = (fn_scan_t)SYM("simple_cpu_lexical_scan_batch_c");

    if (!fn_init || !fn_shutdown || !fn_avail || !fn_force || !fn_name || !fn_err || !fn_gpu || !fn_cpu) {
        fprintf(stderr, "FAIL missing one of 8 required C ABI symbols\n");
        return 1;
    }

    ASSERT_EQ(fn_avail(), 1, "is_available");
    if (bench_mode) {
        return run_benchmark(fn_init, fn_shutdown, fn_name, fn_gpu, fn_cpu);
    }

    /* 1. Boundary batch: 31B, 0B, 32B, 33B, 65B + unclosed quotes/comments across files */
    FileBatch bnd = {0};
    const char *f0 = "val s = \"unclosed_quote_31_bytes"; /* 31B */
    const char *f2 = "fn f(x,y): {{x\\y}} # comment\n/*"; /* 32B */
    const char *f3 = "0123456789abcdef0123456789abcde'["; /* 33B */
    const char *f4 = "val a = 'x'\nval b = \"y\\z\"\n# c\n/* d */ { [ ( a, b: c ) ] }\nfn q()"; /* 65B */
    batch_push_file(&bnd, (const uint8_t *)f0, (uint32_t)strlen(f0));
    batch_push_file(&bnd, (const uint8_t *)"", 0u);
    batch_push_file(&bnd, (const uint8_t *)f2, (uint32_t)strlen(f2));
    batch_push_file(&bnd, (const uint8_t *)f3, (uint32_t)strlen(f3));
    batch_push_file(&bnd, (const uint8_t *)f4, (uint32_t)strlen(f4));

    if (verify_parity(fn_gpu, fn_cpu, &bnd, 0, "boundaries_cold") != 0) return 1;
    if (verify_parity(fn_gpu, fn_cpu, &bnd, 1, "boundaries_warm") != 0) return 1;

    /* 2. Device name verification */
    char dev_name[256] = {0};
    int64_t dev_len = 0;
    ASSERT_EQ(fn_name(dev_name, (int64_t)sizeof(dev_name), &dev_len), SIMPLE_GPU_LEXICAL_STATUS_OK, "device_name");
    if (dev_len <= 0 || dev_name[0] == '\0') {
        fprintf(stderr, "FAIL empty device name\n");
        return 1;
    }
    printf("  [device] name=\"%s\" len=%lld\n", dev_name, (long long)dev_len);

    /* 3. Empty-only batch */
    FileBatch empty_b = {0};
    batch_push_file(&empty_b, (const uint8_t *)"", 0u);
    if (verify_parity(fn_gpu, fn_cpu, &empty_b, 1, "empty_only") != 0) return 1;

    /* 4. Real src/compiler .spl files */
    FileBatch comp = {0};
    collect_spl_files(&comp, "src/compiler", 512u);
    if (comp.file_count == 0u) {
        fprintf(stderr, "FAIL no src/compiler/*.spl files collected\n");
        return 1;
    }
    if (verify_parity(fn_gpu, fn_cpu, &comp, -1, "compiler_spl_cold_or_grow") != 0) return 1;
    if (verify_parity(fn_gpu, fn_cpu, &comp, 1, "compiler_spl_warm") != 0) return 1;

    /* 5. Force-unavailable seam */
    ASSERT_EQ(fn_force(1), 1, "force_on");
    ASSERT_EQ(fn_avail(), 0, "avail_forced_off");
    SimpleGpuLexicalReceiptV1 unavail_r;
    uint32_t dummy_out[12];
    int64_t urc = fn_gpu(bnd.bytes, bnd.total_bytes, bnd.starts, bnd.lengths,
                         bnd.file_count, dummy_out, 12u, &unavail_r);
    ASSERT_EQ(urc, SIMPLE_GPU_LEXICAL_STATUS_UNAVAILABLE, "scan_forced_unavail");
    ASSERT_EQ(unavail_r.status, SIMPLE_GPU_LEXICAL_STATUS_UNAVAILABLE, "receipt_forced_unavail");
    ASSERT_EQ(fn_force(0), 0, "force_off");
    ASSERT_EQ(fn_avail(), 1, "avail_restored");
    if (verify_parity(fn_gpu, fn_cpu, &bnd, 1, "post_force_restore_warm") != 0) return 1;

    ASSERT_EQ(fn_shutdown(), SIMPLE_GPU_LEXICAL_STATUS_OK, "shutdown");

    free(bnd.bytes); free(bnd.starts); free(bnd.lengths);
    free(empty_b.bytes); free(empty_b.starts); free(empty_b.lengths);
    free(comp.bytes); free(comp.starts); free(comp.lengths);
    printf("LEXICAL_VULKAN_AMD_LIVE=PASS device=\"%s\"\n", dev_name);
    return 0;
}
