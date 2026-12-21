/* Cross-check the released OpenCL and packed Direct3D font shaders on hardware. */
#define COBJMACROS
#define INITGUID
#include <windows.h>
#include <dxgi.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "spl_directx.h"

#define CHECK(expr) do { if (!(expr)) { fprintf(stderr, "FAIL line=%d: %s\n", __LINE__, #expr); return 0; } } while (0)
#define HOST(p) ((int64_t)(uintptr_t)(p))

enum { AW = 5, AH = 4, DW = 6, DH = 5, QW = 3, QH = 3 };
static const uint32_t atlas[AW * AH] = {
    0xff000000u, 0x30000000u, 0x80000000u, 0x54000000u, 0xe1000000u,
    0x10000000u, 0xff000000u, 0x00000000u, 0xab000000u, 0x70000000u,
    0x66000000u, 0x00000000u, 0xfb000000u, 0x76000000u, 0x23000000u,
    0x24000000u, 0x63000000u, 0x2b000000u, 0xff000000u, 0x00000000u,
};

typedef struct { const char *name; int x, y; uint32_t color; } Draw;
static const Draw draws[] = {{"clip-left", -1, 1, UINT32_C(0xa3e15791)},
                             {"clip-bottom-right", 4, 3, UINT32_C(0xff2ac3f1)}};

static char *read_source(const char *name, size_t *length) {
    FILE *file = NULL;
    if (fopen_s(&file, name, "rb") || !file) return NULL;
    if (fseek(file, 0, SEEK_END)) { fclose(file); return NULL; }
    long end = ftell(file);
    if (end <= 0 || end > 65536 || fseek(file, 0, SEEK_SET)) { fclose(file); return NULL; }
    char *source = malloc((size_t)end + 1u);
    if (!source || fread(source, 1, (size_t)end, file) != (size_t)end) {
        free(source);
        fclose(file);
        return NULL;
    }
    fclose(file);
    source[end] = '\0';
    *length = (size_t)end;
    return source;
}

static int physical_dxgi(void) {
    IDXGIFactory1 *factory = NULL;
    IDXGIAdapter1 *adapter = NULL;
    DXGI_ADAPTER_DESC1 desc;
    CHECK(SUCCEEDED(CreateDXGIFactory1(&IID_IDXGIFactory1, (void **)&factory)));
    CHECK(SUCCEEDED(IDXGIFactory1_EnumAdapters1(factory, 0, &adapter)));
    CHECK(SUCCEEDED(IDXGIAdapter1_GetDesc1(adapter, &desc)));
    CHECK(!(desc.Flags & DXGI_ADAPTER_FLAG_SOFTWARE) && desc.VendorId == 0x10deu && desc.DeviceId == 0x104cu);
    printf("dxgi_adapter=%ls pci=%04x:%04x luid=%08lx:%08lx\n", desc.Description,
           desc.VendorId, desc.DeviceId, (unsigned long)desc.AdapterLuid.HighPart,
           (unsigned long)desc.AdapterLuid.LowPart);
    IDXGIAdapter1_Release(adapter);
    IDXGIFactory1_Release(factory);
    CHECK(spl_dx_adapter_count() == 1);
    return 1;
}

static int report_module(const wchar_t *name) {
    wchar_t file[MAX_PATH];
    HMODULE loaded = GetModuleHandleW(name);
    CHECK(loaded);
    DWORD length = GetModuleFileNameW(loaded, file, MAX_PATH);
    CHECK(length > 0 && length < MAX_PATH);
    printf("module=%ls,%ls\n", name, file);
    return 1;
}

static int run_directx(const char *source, size_t length, const Draw *draw,
                       const uint32_t *initial, uint32_t *result) {
    static const char entry[] = "cs_font_atlas_composite_packed";
    const uint32_t words[] = {AW, AH, AW * AH, DW, DH, DW * DH, 1, QW * QH,
                              1, 1, QW, QH, (uint32_t)draw->x, (uint32_t)draw->y, draw->color};
    int64_t dev = spl_dx_create_device(0);
    CHECK(dev > 0 && spl_dx_device_identity(dev) > 0);
    int64_t shader = spl_dx_compile_cs(dev, HOST(source), (int64_t)length, HOST(entry), sizeof(entry) - 1);
    if (shader <= 0) {
        char details[2048] = {0};
        spl_dx_last_error_into(HOST(details), sizeof(details));
        fprintf(stderr, "D3D11 production HLSL: %s\n", details);
    }
    CHECK(shader > 0);
    int64_t src = spl_dx_alloc_rw_buffer(dev, sizeof(atlas));
    int64_t dst = spl_dx_alloc_rw_buffer(dev, sizeof(uint32_t) * DW * DH);
    int64_t params = spl_dx_alloc_rw_buffer(dev, sizeof(words));
    CHECK(src > 0 && dst > 0 && params > 0);
    CHECK(spl_dx_upload_buffer(dev, src, HOST(atlas), sizeof(atlas)) == 1);
    CHECK(spl_dx_upload_buffer(dev, dst, HOST(initial), sizeof(uint32_t) * DW * DH) == 1);
    CHECK(spl_dx_upload_buffer(dev, params, HOST(words), sizeof(words)) == 1);
    CHECK(spl_dx_dispatch_font_packed(dev, shader, src, dst, params, 1, 1) == 1);
    CHECK(spl_dx_download_buffer(dev, dst, HOST(result), sizeof(uint32_t) * DW * DH) == 1);
    printf("dx_device_identity=%lld\n", (long long)spl_dx_device_identity(dev));
    CHECK(spl_dx_free_buffer(params) == 1 && spl_dx_free_buffer(dst) == 1 && spl_dx_free_buffer(src) == 1);
    CHECK(spl_dx_destroy_cs(shader) == 1 && spl_dx_destroy_device(dev) == 1);
    return 1;
}

/* The OpenCL ABI declarations below are restricted to the selected x64 fixture. */
typedef struct _cl_platform_id *cl_platform_id;
typedef struct _cl_device_id *cl_device_id;
typedef struct _cl_context *cl_context;
typedef struct _cl_command_queue *cl_command_queue;
typedef struct _cl_program *cl_program;
typedef struct _cl_kernel *cl_kernel;
typedef struct _cl_mem *cl_mem;
typedef struct _cl_event *cl_event;
typedef int32_t cl_int;
typedef uint32_t cl_uint;

#define OPENCL_FUNCTIONS(X) \
    X(cl_int, clGetPlatformIDs, (cl_uint, cl_platform_id *, cl_uint *)) \
    X(cl_int, clGetDeviceIDs, (cl_platform_id, uint64_t, cl_uint, cl_device_id *, cl_uint *)) \
    X(cl_int, clGetDeviceInfo, (cl_device_id, cl_uint, size_t, void *, size_t *)) \
    X(cl_context, clCreateContext, (const intptr_t *, cl_uint, const cl_device_id *, void (WINAPI *)(const char *, const void *, size_t, void *), void *, cl_int *)) \
    X(cl_command_queue, clCreateCommandQueue, (cl_context, cl_device_id, uint64_t, cl_int *)) \
    X(cl_program, clCreateProgramWithSource, (cl_context, cl_uint, const char **, const size_t *, cl_int *)) \
    X(cl_int, clBuildProgram, (cl_program, cl_uint, const cl_device_id *, const char *, void (WINAPI *)(cl_program, void *), void *)) \
    X(cl_int, clGetProgramBuildInfo, (cl_program, cl_device_id, cl_uint, size_t, void *, size_t *)) \
    X(cl_kernel, clCreateKernel, (cl_program, const char *, cl_int *)) \
    X(cl_mem, clCreateBuffer, (cl_context, uint64_t, size_t, void *, cl_int *)) \
    X(cl_int, clSetKernelArg, (cl_kernel, cl_uint, size_t, const void *)) \
    X(cl_int, clEnqueueWriteBuffer, (cl_command_queue, cl_mem, cl_uint, size_t, size_t, const void *, cl_uint, const cl_event *, cl_event *)) \
    X(cl_int, clEnqueueNDRangeKernel, (cl_command_queue, cl_kernel, cl_uint, const size_t *, const size_t *, const size_t *, cl_uint, const cl_event *, cl_event *)) \
    X(cl_int, clEnqueueReadBuffer, (cl_command_queue, cl_mem, cl_uint, size_t, size_t, void *, cl_uint, const cl_event *, cl_event *)) \
    X(cl_int, clReleaseMemObject, (cl_mem)) \
    X(cl_int, clReleaseKernel, (cl_kernel)) \
    X(cl_int, clReleaseProgram, (cl_program)) \
    X(cl_int, clReleaseCommandQueue, (cl_command_queue)) \
    X(cl_int, clReleaseContext, (cl_context))

#define DECLARE(ret, name, args) static ret (WINAPI *name) args;
OPENCL_FUNCTIONS(DECLARE)
#undef DECLARE

static HMODULE opencl_module;

static int opencl_init(cl_device_id *chosen) {
    enum { MAX_PLATFORMS = 8, MAX_DEVICES = 8, DEVICE_NOT_FOUND = -1 };
    cl_platform_id platforms[MAX_PLATFORMS];
    cl_uint platform_count = 0, matches = 0;
    opencl_module = LoadLibraryExW(L"OpenCL.dll", NULL, LOAD_LIBRARY_SEARCH_SYSTEM32);
    CHECK(opencl_module);
#define LOAD(ret, name, args) do { \
        FARPROC p = GetProcAddress(opencl_module, #name); \
        CHECK(p && sizeof(name) == sizeof(p)); \
        memcpy(&name, &p, sizeof(name)); \
    } while (0);
    OPENCL_FUNCTIONS(LOAD)
#undef LOAD
    CHECK(clGetPlatformIDs(MAX_PLATFORMS, platforms, &platform_count) == 0 &&
          platform_count > 0 && platform_count <= MAX_PLATFORMS);
    for (cl_uint i = 0; i < platform_count; i++) {
        cl_device_id devices[MAX_DEVICES];
        cl_uint count = 0;
        cl_int status = clGetDeviceIDs(platforms[i], UINT64_C(4), MAX_DEVICES, devices, &count);
        if (status == DEVICE_NOT_FOUND) continue;
        CHECK(status == 0 && count <= MAX_DEVICES);
        for (cl_uint d = 0; d < count; d++) {
            char name[128] = {0}, driver[128] = {0};
            cl_uint vendor = 0;
            uint64_t type = 0;
            CHECK(clGetDeviceInfo(devices[d], 0x1000u, sizeof(type), &type, NULL) == 0 && (type & UINT64_C(4)));
            CHECK(clGetDeviceInfo(devices[d], 0x1001u, sizeof(vendor), &vendor, NULL) == 0);
            CHECK(clGetDeviceInfo(devices[d], 0x102bu, sizeof(name), name, NULL) == 0);
            if (vendor != 0x10deu || strcmp(name, "GeForce GT 705")) continue;
            CHECK(clGetDeviceInfo(devices[d], 0x102du, sizeof(driver), driver, NULL) == 0 && driver[0]);
            printf("opencl_gpu=%s vendor=%04x driver=%s\n", name, vendor, driver);
            *chosen = devices[d];
            matches++;
        }
    }
    CHECK(matches == 1);
    return 1;
}

static int run_opencl(cl_device_id device, const char *source, size_t length,
                      const Draw *draw, const uint32_t *initial, uint32_t *result) {
    const int64_t values[] = {AW, AH, AW * AH, 1, 1, QW, QH, DW, DH, DW * DH, draw->x, draw->y, draw->color};
    const size_t out_bytes = sizeof(uint32_t) * DW * DH, threads = QW * QH;
    cl_int error = 0;
    cl_context context = clCreateContext(NULL, 1, &device, NULL, NULL, &error);
    CHECK(error == 0 && context);
    cl_command_queue queue = clCreateCommandQueue(context, device, 0, &error);
    CHECK(error == 0 && queue);
    cl_program program = clCreateProgramWithSource(context, 1, &source, &length, &error);
    CHECK(error == 0 && program);
    error = clBuildProgram(program, 1, &device, "", NULL, NULL);
    if (error != 0) {
        char details[4096] = {0};
        if (clGetProgramBuildInfo(program, device, 0x1183u, sizeof(details), details, NULL) == 0)
            fprintf(stderr, "OpenCL production kernel: %s\n", details);
    }
    CHECK(error == 0);
    cl_kernel kernel = clCreateKernel(program, "simple_font_atlas_composite_v1_u32", &error);
    CHECK(error == 0 && kernel);
    cl_mem src = clCreateBuffer(context, 1, sizeof(atlas), NULL, &error);
    CHECK(error == 0 && src);
    cl_mem dst = clCreateBuffer(context, 1, out_bytes, NULL, &error);
    CHECK(error == 0 && dst);
    CHECK(clEnqueueWriteBuffer(queue, src, 1, 0, sizeof(atlas), atlas, 0, NULL, NULL) == 0);
    CHECK(clEnqueueWriteBuffer(queue, dst, 1, 0, out_bytes, initial, 0, NULL, NULL) == 0);
    CHECK(clSetKernelArg(kernel, 0, sizeof(src), &src) == 0 && clSetKernelArg(kernel, 1, sizeof(dst), &dst) == 0);
    for (cl_uint i = 0; i < sizeof(values) / sizeof(values[0]); i++) {
        CHECK(clSetKernelArg(kernel, i + 2, sizeof(values[i]), &values[i]) == 0);
    }
    CHECK(clEnqueueNDRangeKernel(queue, kernel, 1, NULL, &threads, NULL, 0, NULL, NULL) == 0);
    CHECK(clEnqueueReadBuffer(queue, dst, 1, 0, out_bytes, result, 0, NULL, NULL) == 0);
    CHECK(clReleaseMemObject(dst) == 0 && clReleaseMemObject(src) == 0 && clReleaseKernel(kernel) == 0 &&
          clReleaseProgram(program) == 0 && clReleaseCommandQueue(queue) == 0 && clReleaseContext(context) == 0);
    return 1;
}

/* Walk destination pixels rather than reproducing either shader's dispatch geometry. */
static uint32_t reference_pixel(const Draw *draw, int x, int y, uint32_t dst) {
    int src_x = x - draw->x, src_y = y - draw->y;
    if (src_x < 0 || src_y < 0 || src_x >= QW || src_y >= QH) return dst;
    uint32_t coverage = atlas[(src_y + 1) * AW + (src_x + 1)] >> 24;
    uint32_t source_alpha = (coverage * (draw->color >> 24) + 127u) / 255u;
    if (!source_alpha) return dst;
    uint32_t dst_weight = (dst >> 24) * (255u - source_alpha) / 255u;
    uint32_t out_alpha = source_alpha + dst_weight, result = out_alpha << 24;
    for (unsigned shift = 0; shift < 24; shift += 8) {
        uint32_t src_value = (draw->color >> shift) & 255u;
        uint32_t dst_value = (dst >> shift) & 255u;
        result |= ((src_value * source_alpha + dst_value * dst_weight) / out_alpha) << shift;
    }
    return result;
}

static int compare(const char *opencl, size_t cl_length, const char *hlsl, size_t dx_length) {
    cl_device_id device = NULL;
    unsigned transparent_destinations = 0, opaque_destinations = 0;
    CHECK(physical_dxgi() && opencl_init(&device));
    CHECK(report_module(L"OpenCL.dll") && report_module(L"nvopencl.dll") && report_module(L"spl_directx.dll"));
    for (size_t c = 0; c < sizeof(draws) / sizeof(draws[0]); c++) {
        uint32_t initial[DW * DH], cl_pixels[DW * DH] = {0}, dx_pixels[DW * DH] = {0};
        unsigned changed = 0, untouched = 0, visible = 0, transparent = 0, partial = 0;
        for (unsigned i = 0; i < DW * DH; ++i) initial[i] = UINT32_C(0x10303030) + i * UINT32_C(0x05070302);
        if (c == 0) {
            initial[2 * DW] |= UINT32_C(0xff000000);
            initial[2 * DW + 1] &= UINT32_C(0x00ffffff);
        }
        CHECK(run_opencl(device, opencl, cl_length, &draws[c], initial, cl_pixels));
        CHECK(run_directx(hlsl, dx_length, &draws[c], initial, dx_pixels));
        for (int y = 0; y < DH; y++) {
            for (int x = 0; x < DW; x++) {
                int i = y * DW + x;
                uint32_t expected = reference_pixel(&draws[c], x, y, initial[i]);
                int src_x = x - draws[c].x, src_y = y - draws[c].y;
                if (src_x >= 0 && src_x < QW && src_y >= 0 && src_y < QH) {
                    visible++;
                    if (!(atlas[(src_y + 1) * AW + (src_x + 1)] >> 24)) {
                        CHECK(expected == initial[i]);
                        transparent++;
                    }
                    if (expected != initial[i] && (expected >> 24) < 255u) partial++;
                }
                if (expected != initial[i]) {
                    changed++;
                    if ((initial[i] >> 24) == 0u) transparent_destinations++;
                    if ((initial[i] >> 24) == 255u) opaque_destinations++;
                } else {
                    untouched++;
                }
                printf("pixel=%s,%d,%d,%08x,%08x,%08x\n", draws[c].name, x, y, expected, cl_pixels[i], dx_pixels[i]);
                CHECK(cl_pixels[i] == expected && dx_pixels[i] == expected);
            }
        }
        CHECK(changed > 0 && untouched > 0 && transparent > 0 && partial > 0 && visible < QW * QH);
        printf("font_parity=%s compared=%d changed=%u untouched=%u\n", draws[c].name, DW * DH, changed, untouched);
        printf("font_coverage=%s clipped=%u transparent=%u partial=%u\n",
               draws[c].name, QW * QH - visible, transparent, partial);
    }
    CHECK(transparent_destinations > 0 && opaque_destinations > 0);
    printf("font_destination_alpha=transparent:%u opaque:%u\n", transparent_destinations, opaque_destinations);
    CHECK(report_module(L"d3d11.dll") && report_module(L"dxgi.dll") && report_module(L"d3dcompiler_47.dll"));
    CHECK(FreeLibrary(opencl_module));
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    size_t cl_length = 0, dx_length = 0;
    char *opencl = read_source(argv[1], &cl_length), *hlsl = read_source(argv[2], &dx_length);
    if (!opencl || !hlsl || !compare(opencl, cl_length, hlsl, dx_length)) return 1;
    free(opencl);
    free(hlsl);
    puts("PASS Windows physical OpenCL and Direct3D11 production font kernels");
    return fflush(stdout) == EOF ? 1 : 0;
}
