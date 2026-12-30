/* Opt-in host round-trip benchmark for the released OpenCL alpha kernel. */
#include <psapi.h>

static uint32_t alpha_reference(uint32_t src, uint32_t dst, cl_uint alpha) {
    uint32_t result = UINT32_C(0xff000000);
    for (unsigned shift = 0; shift < 24; shift += 8) {
        uint32_t s = (src >> shift) & 255u;
        uint32_t d = (dst >> shift) & 255u;
        result |= ((s * alpha + d * (255u - alpha)) >> 8) << shift;
    }
    return result;
}

static void alpha_cpu(const uint32_t *src, const uint32_t *dst, uint32_t *out,
                      cl_uint count, cl_uint alpha) {
    for (cl_uint i = 0; i < count; ++i) out[i] = alpha_reference(src[i], dst[i], alpha);
}

static void (*volatile timed_cpu_alpha)(const uint32_t *, const uint32_t *, uint32_t *,
                                        cl_uint, cl_uint) = alpha_cpu;

static uint64_t measure_cpu_alpha(const uint32_t *src, const uint32_t *dst, uint32_t *out,
                                  cl_uint count, cl_uint alpha, LARGE_INTEGER frequency) {
    LARGE_INTEGER start, stop;
    if (!QueryPerformanceCounter(&start)) return 0;
    timed_cpu_alpha(src, dst, out, count, alpha);
    if (!QueryPerformanceCounter(&stop)) return 0;
    return qpc_elapsed_ns(start, stop, frequency);
}

static int measure_gpu_alpha(cl_command_queue queue, cl_kernel kernel, cl_mem src, cl_mem dst,
                             const uint32_t *host_src, const uint32_t *host_dst, uint32_t *out,
                             cl_uint count, cl_uint alpha, LARGE_INTEGER frequency,
                             uint64_t *host_ns, uint64_t *kernel_ns) {
    cl_event event = NULL;
    LARGE_INTEGER start, stop;
    size_t words = count, bytes = words * sizeof(*out);
    uint64_t kernel_start = 0, kernel_stop = 0;
    if (g_fns.SetKernelArg(kernel, 0, sizeof(src), &src) != CL_SUCCESS ||
        g_fns.SetKernelArg(kernel, 1, sizeof(dst), &dst) != CL_SUCCESS ||
        g_fns.SetKernelArg(kernel, 2, sizeof(alpha), &alpha) != CL_SUCCESS ||
        g_fns.SetKernelArg(kernel, 3, sizeof(count), &count) != CL_SUCCESS ||
        !QueryPerformanceCounter(&start)) return 0;
    /* Both input transfers are in the host interval, on the same in-order queue. */
    int ok = g_fns.EnqueueWriteBuffer(queue, src, CL_TRUE, 0, bytes, host_src, 0, NULL, NULL) == CL_SUCCESS &&
             g_fns.EnqueueWriteBuffer(queue, dst, CL_TRUE, 0, bytes, host_dst, 0, NULL, NULL) == CL_SUCCESS &&
             g_fns.EnqueueNDRangeKernel(queue, kernel, 1, NULL, &words, NULL, 0, NULL, &event) == CL_SUCCESS && event &&
             g_fns.EnqueueReadBuffer(queue, dst, CL_TRUE, 0, bytes, out, 0, NULL, NULL) == CL_SUCCESS &&
             QueryPerformanceCounter(&stop) &&
             g_fns.GetEventProfilingInfo(event, CL_PROFILING_COMMAND_START, sizeof(kernel_start),
                                         &kernel_start, NULL) == CL_SUCCESS &&
             g_fns.GetEventProfilingInfo(event, CL_PROFILING_COMMAND_END, sizeof(kernel_stop),
                                         &kernel_stop, NULL) == CL_SUCCESS && kernel_stop > kernel_start;
    if (event && g_fns.ReleaseEvent(event) != CL_SUCCESS) ok = 0;
    if (!ok) return 0;
    *host_ns = qpc_elapsed_ns(start, stop, frequency);
    *kernel_ns = kernel_stop - kernel_start;
    return *host_ns != 0;
}

static int compare_windows_alpha(cl_device_id device, cl_context context, cl_command_queue queue,
                                 cl_kernel kernel, const char *csv_path, const char *driver) {
    static const cl_uint counts[] = {4096, 65536, 262144, 2097152};
    static const cl_uint alphas[] = {37, 201, 0, 255, 1, 254, 128, 127, 64, 192, 3, 252, 85, 170};
    enum { warmups = 2, samples = 12 };
    const size_t sizes = sizeof(counts) / sizeof(counts[0]);
    LARGE_INTEGER frequency;
    size_t resolution = 0;
    cl_uint vendor = 0;
    if (!QueryPerformanceFrequency(&frequency) || frequency.QuadPart <= 0 ||
        g_fns.GetDeviceInfo(device, CL_DEVICE_PROFILING_TIMER_RESOLUTION, sizeof(resolution),
                            &resolution, NULL) != CL_SUCCESS || !resolution ||
        g_fns.GetDeviceInfo(device, CL_DEVICE_VENDOR_ID, sizeof(vendor), &vendor, NULL) != CL_SUCCESS ||
        !vendor || strcmp(driver, "opencl-icd") == 0) {
        fail("opencl-alpha-compare-clock-or-device", -1, 0, 0);
        return 3;
    }

    const size_t bytes = counts[sizes - 1] * sizeof(uint32_t);
    cl_int err = CL_SUCCESS;
    cl_mem src = g_fns.CreateBuffer(context, CL_MEM_READ_WRITE, bytes, NULL, &err);
    cl_mem dst = NULL;
    uint32_t *host_src = NULL, *host_dst = NULL, *cpu = NULL, *gpu = NULL;
    FILE *csv = NULL;
    const char *failure = "opencl-alpha-compare-buffer-allocation";
    uint64_t measured_words = 0;
    PROCESS_MEMORY_COUNTERS memory = {0};
    if (err != CL_SUCCESS || !src) goto cleanup;
    dst = g_fns.CreateBuffer(context, CL_MEM_READ_WRITE, bytes, NULL, &err);
    host_src = malloc(bytes);
    host_dst = malloc(bytes);
    cpu = malloc(bytes);
    gpu = malloc(bytes);
    if (err != CL_SUCCESS || !dst || !host_src || !host_dst || !cpu || !gpu) goto cleanup;
    memset(cpu, 0, bytes);
    memset(gpu, 0, bytes);
    csv = fopen(csv_path, "wb");
    failure = "opencl-alpha-compare-write-csv";
    if (!csv || fputs("bytes,pair,order,alpha,cpu_ns,gpu_round_trip_ns,gpu_kernel_ns,checked_words\n", csv) < 0)
        goto cleanup;

    for (unsigned round = 0; round < warmups + samples; ++round) {
        for (size_t size = 0; size < sizes; ++size) {
            const cl_uint count = counts[size], alpha = alphas[round];
            const int gpu_first = (round + size) % 2 != 0;
            uint64_t cpu_ns = 0, gpu_ns = 0, kernel_ns = 0;
            for (cl_uint i = 0; i < count; ++i) {
                host_src[i] = i * UINT32_C(2654435761) + round * UINT32_C(0x01030507);
                host_dst[i] = i * UINT32_C(2246822519) ^ (round + 1u) * UINT32_C(0x0b070503);
            }
            failure = "opencl-alpha-compare-kernel-or-clock";
            if (!gpu_first) cpu_ns = measure_cpu_alpha(host_src, host_dst, cpu, count, alpha, frequency);
            if (!measure_gpu_alpha(queue, kernel, src, dst, host_src, host_dst, gpu,
                                   count, alpha, frequency, &gpu_ns, &kernel_ns)) goto cleanup;
            if (gpu_first) cpu_ns = measure_cpu_alpha(host_src, host_dst, cpu, count, alpha, frequency);
            if (!cpu_ns) goto cleanup;
            for (cl_uint i = 0; i < count; ++i) {
                uint32_t expected = alpha_reference(host_src[i], host_dst[i], alpha);
                if (cpu[i] != expected || gpu[i] != expected) {
                    fprintf(stderr, "alpha mismatch: words=%u round=%u word=%u expected=%08x cpu=%08x gpu=%08x\n",
                            count, round, i, expected, cpu[i], gpu[i]);
                    failure = "opencl-alpha-compare-word-mismatch";
                    goto cleanup;
                }
            }
            if (round < warmups) continue;
            measured_words += count;
            failure = "opencl-alpha-compare-write-csv";
            if (fprintf(csv, "%zu,%u,%s,%u,%llu,%llu,%llu,%u\n", count * sizeof(*cpu), round - warmups + 1,
                        gpu_first ? "gpu-cpu" : "cpu-gpu", alpha, (unsigned long long)cpu_ns,
                        (unsigned long long)gpu_ns, (unsigned long long)kernel_ns, count) < 0)
                goto cleanup;
        }
    }
    memory.cb = (DWORD)sizeof(memory);
    if (!K32GetProcessMemoryInfo(GetCurrentProcess(), &memory, memory.cb) || !memory.PeakWorkingSetSize) {
        failure = "opencl-alpha-compare-process-memory-unavailable";
        goto cleanup;
    }
    failure = NULL;

cleanup:
    if (csv && fclose(csv) != 0) failure = "opencl-alpha-compare-close-csv";
    if (src && g_fns.ReleaseMemObject(src) != CL_SUCCESS) failure = "opencl-alpha-compare-release-src";
    if (dst && g_fns.ReleaseMemObject(dst) != CL_SUCCESS) failure = "opencl-alpha-compare-release-dst";
    free(host_src);
    free(host_dst);
    free(cpu);
    free(gpu);
    if (failure) {
        fail(failure, err, 0, 0);
        return 3;
    }
    printf("opencl_windows_alpha_compare_vendor_id=0x%04x\n", vendor);
    printf("opencl_windows_alpha_compare_qpc_hz=%lld\n", (long long)frequency.QuadPart);
    printf("opencl_windows_alpha_compare_device_timer_resolution_ns=%zu\n", resolution);
    printf("opencl_windows_alpha_compare_peak_working_set_bytes=%zu\n", (size_t)memory.PeakWorkingSetSize);
    printf("opencl_windows_alpha_compare_measured_pairs=%zu\n", samples * sizes);
    printf("opencl_windows_alpha_compare_warmup_pairs=%zu\n", warmups * sizes);
    printf("opencl_windows_alpha_compare_measured_words_per_backend=%llu\n", (unsigned long long)measured_words);
    printf("opencl_windows_alpha_compare_status=pass\n");
    return 0;
}
