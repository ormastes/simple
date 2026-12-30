/* Linux evidence probe. Build against CUDA and the nv-codec-headers revision
 * identified in the accompanying hardware receipt. No driver link dependency. */
#include <cuda.h>
#include <dynlink_cuviddec.h>
#include <dlfcn.h>
#include <stdio.h>

typedef struct {
    const char *name;
    cudaVideoCodec codec;
} DecodeQuery;

static const DecodeQuery queries[] = {
    {"avc", cudaVideoCodec_H264}, {"vp9", cudaVideoCodec_VP9},
    {"hevc", cudaVideoCodec_HEVC}, {"av1", cudaVideoCodec_AV1}
};

#define STRING_INNER(x) #x
#define STRING(x) STRING_INNER(x)
#define LOAD(lib, type, var, symbol) \
    type *var = (type *)dlsym(lib, STRING(symbol)); \
    if (!var) { fprintf(stderr, "missing symbol: %s\n", STRING(symbol)); return 2; }

static int query_driver(void *cuda, void *nvdec) {
    LOAD(cuda, __typeof__(cuInit), init, cuInit)
    LOAD(cuda, __typeof__(cuDeviceGet), get_device, cuDeviceGet)
    LOAD(cuda, __typeof__(cuDriverGetVersion), get_version, cuDriverGetVersion)
    LOAD(cuda, __typeof__(cuDeviceGetUuid), get_uuid, cuDeviceGetUuid)
    LOAD(cuda, __typeof__(cuDevicePrimaryCtxRetain), retain, cuDevicePrimaryCtxRetain)
    LOAD(cuda, __typeof__(cuCtxSetCurrent), set_current, cuCtxSetCurrent)
    LOAD(cuda, __typeof__(cuDevicePrimaryCtxRelease), release, cuDevicePrimaryCtxRelease)
    LOAD(nvdec, tcuvidGetDecoderCaps, get_caps, cuvidGetDecoderCaps)
    CUdevice device;
    CUuuid uuid;
    CUcontext context;
    int version;
    CUresult rc;
#define CHECK(call) if ((rc = (call)) != CUDA_SUCCESS) { \
    fprintf(stderr, "%s returned %d\n", #call, rc); return 1; }
    CHECK(init(0))
    CHECK(get_device(&device, 0))
    CHECK(get_version(&version))
    CHECK(get_uuid(&uuid, device))
    CHECK(retain(&context, device))
    int failed = 0;
    rc = set_current(context);
    if (rc != CUDA_SUCCESS) {
        fprintf(stderr, "cuCtxSetCurrent returned %d\n", rc);
        failed = 1;
    } else {
        printf("device_ordinal: 0\ncuda_driver_api_version: %d\ndevice_uuid: \"", version);
        for (size_t i = 0; i < sizeof(uuid.bytes); ++i)
            printf("%02x", (unsigned char)uuid.bytes[i]);
        puts("\"\nqueries |codec, chroma, depth, cuda_status, supported, max_width, max_height|");
        for (size_t i = 0; i < sizeof(queries)/sizeof(queries[0]); ++i) {
            for (unsigned depth = 8; depth <= 10; depth += 2) {
                CUVIDDECODECAPS caps = {0};
                caps.eCodecType = queries[i].codec;
                caps.eChromaFormat = cudaVideoChromaFormat_420;
                caps.nBitDepthMinus8 = depth - 8;
                rc = get_caps(&caps);
                printf("    %s, yuv420, %u, %d, ", queries[i].name, depth, rc);
                if (rc != CUDA_SUCCESS) {
                    puts("unknown, , ");
                    failed = 1;
                } else if (!caps.bIsSupported) {
                    puts("false, , ");
                } else {
                    printf("true, %u, %u\n", caps.nMaxWidth, caps.nMaxHeight);
                }
            }
        }
        puts("unmapped |codec, reason|\n    prores, no_nvdec_codec_id\n    dnxhr, no_nvdec_codec_id");
        if ((rc = set_current(NULL)) != CUDA_SUCCESS) {
            fprintf(stderr, "clear current context returned %d\n", rc);
            failed = 1;
        }
    }
    CHECK(release(device))
    return failed;
}

int main(void) {
    void *cuda = dlopen("libcuda.so.1", RTLD_NOW | RTLD_LOCAL);
    if (!cuda) { fprintf(stderr, "%s\n", dlerror()); return 2; }
    void *nvdec = dlopen("libnvcuvid.so.1", RTLD_NOW | RTLD_LOCAL);
    if (!nvdec) { fprintf(stderr, "%s\n", dlerror()); dlclose(cuda); return 2; }
    int result = query_driver(cuda, nvdec);
    dlclose(nvdec);
    dlclose(cuda);
    return result;
}
