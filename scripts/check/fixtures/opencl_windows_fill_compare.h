/* Included only by the opt-in Windows OpenCL C readback harness. */

#define CL_DEVICE_VENDOR_ID 0x1001u
#define CL_DEVICE_PROFILING_TIMER_RESOLUTION 0x1025u
#define CL_PROFILING_COMMAND_START 0x1282u
#define CL_PROFILING_COMMAND_END 0x1283u

static void fill_cpu(uint32_t *output, size_t count, uint32_t value) {
    for (size_t i = 0; i < count; ++i) output[i] = value;
}

/* Let the compiler vectorize stores, but keep the timed call opaque so it
 * cannot substitute the expected value for later reads of the output. */
static void (*volatile timed_cpu_fill)(uint32_t *, size_t, uint32_t) = fill_cpu;

static uint64_t qpc_elapsed_ns(LARGE_INTEGER start, LARGE_INTEGER finish, LARGE_INTEGER frequency) {
    if (finish.QuadPart <= start.QuadPart) return 0;
    return (uint64_t)((double)(finish.QuadPart - start.QuadPart) * 1e9 / (double)frequency.QuadPart);
}

static uint64_t measure_cpu_fill(uint32_t *cpu, cl_uint count, cl_uint value, LARGE_INTEGER frequency) {
    LARGE_INTEGER start, finish;
    if (!QueryPerformanceCounter(&start)) return 0;
    timed_cpu_fill(cpu, count, value);
    if (!QueryPerformanceCounter(&finish)) return 0;
    return qpc_elapsed_ns(start, finish, frequency);
}

static int measure_gpu_fill(cl_command_queue queue, cl_kernel kernel, cl_mem dst, uint32_t *gpu,
                            cl_uint count, cl_uint value, LARGE_INTEGER frequency,
                            uint64_t *host_ns, uint64_t *kernel_ns) {
    cl_event event = NULL;
    LARGE_INTEGER start, finish;
    size_t global = count;
    uint64_t kernel_start = 0, kernel_finish = 0;
    if (g_fns.SetKernelArg(kernel, 0, sizeof(dst), &dst) != CL_SUCCESS ||
        g_fns.SetKernelArg(kernel, 1, sizeof(value), &value) != CL_SUCCESS ||
        g_fns.SetKernelArg(kernel, 2, sizeof(count), &count) != CL_SUCCESS ||
        !QueryPerformanceCounter(&start)) return 0;
    if (g_fns.EnqueueNDRangeKernel(queue, kernel, 1, NULL, &global, NULL, 0, NULL, &event) != CL_SUCCESS ||
        !event) return 0;
    /* On this in-order queue, the blocking read also completes the kernel. */
    int ok = g_fns.EnqueueReadBuffer(queue, dst, CL_TRUE, 0, count * sizeof(*gpu),
                                     gpu, 0, NULL, NULL) == CL_SUCCESS &&
             QueryPerformanceCounter(&finish) &&
             g_fns.GetEventProfilingInfo(event, CL_PROFILING_COMMAND_START, sizeof(kernel_start),
                                         &kernel_start, NULL) == CL_SUCCESS &&
             g_fns.GetEventProfilingInfo(event, CL_PROFILING_COMMAND_END, sizeof(kernel_finish),
                                         &kernel_finish, NULL) == CL_SUCCESS &&
             kernel_finish > kernel_start;
    if (g_fns.ReleaseEvent(event) != CL_SUCCESS || !ok) return 0;
    *host_ns = qpc_elapsed_ns(start, finish, frequency);
    *kernel_ns = kernel_finish - kernel_start;
    return *host_ns != 0;
}

static int compare_windows_fill(cl_device_id device, cl_context context, cl_command_queue queue,
                                cl_kernel kernel, const char *csv_path, const char *driver) {
    static const cl_uint counts[] = {4096, 65536, 262144, 2097152};
    const size_t sizes = sizeof(counts) / sizeof(counts[0]);
    enum { warmups = 2, samples = 12 };
    LARGE_INTEGER frequency;
    size_t resolution = 0;
    cl_uint vendor = 0;
    if (!QueryPerformanceFrequency(&frequency) || frequency.QuadPart <= 0 ||
        g_fns.GetDeviceInfo(device, CL_DEVICE_PROFILING_TIMER_RESOLUTION, sizeof(resolution),
                            &resolution, NULL) != CL_SUCCESS || !resolution ||
        g_fns.GetDeviceInfo(device, CL_DEVICE_VENDOR_ID, sizeof(vendor), &vendor, NULL) != CL_SUCCESS ||
        !vendor || strcmp(driver, "opencl-icd") == 0) {
        fail("opencl-fill-compare-clock-or-device", -1, 0, 0);
        return 3;
    }

    cl_int err = CL_SUCCESS;
    size_t bytes = counts[sizes - 1] * sizeof(uint32_t);
    cl_mem dst = g_fns.CreateBuffer(context, CL_MEM_READ_WRITE, bytes, NULL, &err);
    uint32_t *cpu = malloc(bytes);
    uint32_t *gpu = malloc(bytes);
    FILE *csv = NULL;
    const char *failure = "opencl-fill-compare-buffer-allocation";
    uint64_t measured_words = 0;
    if (err != CL_SUCCESS || !dst || !cpu || !gpu) goto cleanup;
    /* Warm up physical pages outside all timings. */
    memset(cpu, 0, bytes);
    memset(gpu, 0, bytes);
    csv = fopen(csv_path, "wb");
    failure = "opencl-fill-compare-write-csv";
    if (!csv || fputs("bytes,pair,order,value,cpu_ns,gpu_submit_readback_ns,gpu_kernel_ns,checked_words\n", csv) < 0)
        goto cleanup;

    for (unsigned round = 0; round < warmups + samples; ++round) {
        for (size_t size = 0; size < sizes; ++size) {
            const cl_uint count = counts[size];
            const cl_uint value = UINT32_C(0x81230000) + (cl_uint)(round * sizes + size);
            const int gpu_first = (round + size) % 2 != 0;
            uint64_t cpu_ns = 0, gpu_ns = 0, kernel_ns = 0;
            failure = "opencl-fill-compare-kernel-or-clock";
            if (!gpu_first) cpu_ns = measure_cpu_fill(cpu, count, value, frequency);
            if (!measure_gpu_fill(queue, kernel, dst, gpu, count, value, frequency, &gpu_ns, &kernel_ns))
                goto cleanup;
            if (gpu_first) cpu_ns = measure_cpu_fill(cpu, count, value, frequency);
            if (!cpu_ns) goto cleanup;
            /* Every CPU and GPU word must equal the independently chosen scalar.
             * The value changes on every pair, including warmups. */
            for (cl_uint word = 0; word < count; ++word) {
                if (cpu[word] != value || gpu[word] != value) {
                    fprintf(stderr, "fill mismatch: words=%u round=%u word=%u expected=%08x cpu=%08x gpu=%08x\n",
                            count, round, word, value, cpu[word], gpu[word]);
                    failure = "opencl-fill-compare-word-mismatch";
                    goto cleanup;
                }
            }
            if (round < warmups) continue;
            measured_words += count;
            failure = "opencl-fill-compare-write-csv";
            if (fprintf(csv, "%zu,%u,%s,%u,%llu,%llu,%llu,%u\n", count * sizeof(*cpu), round - warmups + 1,
                        gpu_first ? "gpu-cpu" : "cpu-gpu", value, (unsigned long long)cpu_ns,
                        (unsigned long long)gpu_ns, (unsigned long long)kernel_ns, count) < 0)
                goto cleanup;
        }
    }
    failure = NULL;

cleanup:
    if (csv && fclose(csv) != 0) failure = "opencl-fill-compare-close-csv";
    if (dst && g_fns.ReleaseMemObject(dst) != CL_SUCCESS) failure = "opencl-fill-compare-release-buffer";
    free(cpu);
    free(gpu);
    if (failure) {
        fail(failure, err, 0, 0);
        return 3;
    }
    printf("opencl_windows_fill_compare_vendor_id=0x%04x\n", vendor);
    printf("opencl_windows_fill_compare_qpc_hz=%lld\n", (long long)frequency.QuadPart);
    printf("opencl_windows_fill_compare_device_timer_resolution_ns=%zu\n", resolution);
    printf("opencl_windows_fill_compare_measured_pairs=%zu\n", samples * sizes);
    printf("opencl_windows_fill_compare_warmup_pairs=%zu\n", warmups * sizes);
    printf("opencl_windows_fill_compare_measured_words_per_backend=%llu\n", (unsigned long long)measured_words);
    printf("opencl_windows_fill_compare_status=pass\n");
    return 0;
}
