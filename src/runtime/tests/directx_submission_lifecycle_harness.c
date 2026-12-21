/* Native Windows behaviour harness for the D3D11 event-query receipt ABI. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <windows.h>

int64_t rt_directx_submission_submit(int64_t width, int64_t height, const int64_t *words, int64_t words_len);
int64_t rt_directx_submission_poll(int64_t submission_id);
int64_t rt_directx_submission_complete(int64_t submission_id);
int64_t rt_directx_submission_retire(int64_t submission_id);
int64_t rt_directx_submission_readback_pixel(int64_t submission_id);

static int check_lifecycle(void) {
    /* Header + one CLEAR record, the smallest accepted real D3D11 workload. */
    const int64_t words[] = {
        0x44583131, 1, 1, 12,
        1, 8, 0, 0, 0, 0, 0xff102030, 0
    };
    int64_t submission = rt_directx_submission_submit(1, 1, words, 12);
    const int64_t invalid_words[] = { 0, 1, 1, 12, 1, 8, 0, 0, 0, 0, 0xff102030, 0 };
    int64_t phase;
    int retries = 2000;
    if (submission <= 0) return 10;
    if (rt_directx_submission_submit(1, 1, invalid_words, 12) != 0) return 16;
    phase = rt_directx_submission_poll(submission);
    if (phase != 1 && phase != 2) return 11;
    while (phase == 1 && retries-- > 0) {
        Sleep(1);
        phase = rt_directx_submission_poll(submission);
    }
    if (phase != 2) return 12;
    if (rt_directx_submission_readback_pixel(submission) != 0xff102030) return 17;
    if (rt_directx_submission_complete(submission) != 3) return 13;
    if (rt_directx_submission_retire(submission) != 4) return 14;
    return 0;
}

static int measure_sample(int width, int height, uint32_t pixel, LONGLONG frequency,
                          LONGLONG *elapsed) {
    int64_t words[] = { 0x44583131, 1, 1, 12, 1, 8, 0, 0, 0, 0, pixel, 0 };
    LARGE_INTEGER start, now;
    int64_t submission, phase;

    if (!QueryPerformanceCounter(&start)) return 0;
    submission = rt_directx_submission_submit(width, height, words, 12);
    if (submission <= 0) return 0;
    while ((phase = rt_directx_submission_poll(submission)) == 1) {
        if (!QueryPerformanceCounter(&now) || now.QuadPart - start.QuadPart >= 5 * frequency)
            return 0;
        SwitchToThread();
    }
    if (phase != 2 || rt_directx_submission_readback_pixel(submission) != pixel ||
        rt_directx_submission_complete(submission) != 3 ||
        rt_directx_submission_retire(submission) != 4 ||
        !QueryPerformanceCounter(&now) || now.QuadPart <= start.QuadPart)
        return 0;
    *elapsed = now.QuadPart - start.QuadPart;
    return 1;
}

static int measure_latency(void) {
    enum { WARMUP = 3, SAMPLES = 30 };
    const int dimensions[][2] = { { 64, 64 }, { 1920, 1080 }, { 3840, 2160 } };
    LARGE_INTEGER frequency;

    if (!QueryPerformanceFrequency(&frequency) || frequency.QuadPart <= 0) return 20;
    puts("width,height,sample,argb,elapsed_ticks,qpc_hz");
    for (size_t size = 0; size < sizeof(dimensions) / sizeof(dimensions[0]); ++size) {
        const int width = dimensions[size][0];
        const int height = dimensions[size][1];
        for (int sample = -WARMUP; sample < SAMPLES; ++sample) {
            uint32_t color = UINT32_C(0xff000000) |
                (((uint32_t)width * 31u + (uint32_t)(sample + WARMUP + 1) * 65537u) & UINT32_C(0xffffff));
            LONGLONG elapsed;
            if (!measure_sample(width, height, color, frequency.QuadPart, &elapsed)) {
                fprintf(stderr, "D3D11 sample failed at %dx%d sample=%d\n", width, height, sample);
                return 21;
            }
            if (sample >= 0 && printf("%d,%d,%d,%08lx,%lld,%lld\n", width, height, sample + 1,
                    (unsigned long)color, (long long)elapsed, (long long)frequency.QuadPart) < 0)
                return 22;
        }
    }
    return fflush(stdout) == EOF ? 22 : 0;
}

int main(int argc, char **argv) {
    if (argc == 1) return check_lifecycle();
    if (argc == 2 && strcmp(argv[1], "--latency-csv") == 0) return measure_latency();
    return 2;
}
