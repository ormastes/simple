/* Optional hosted one-picture AVC provider. Link with libcuda and libnvcuvid. */
#include <cuda.h>
#include "dynlink_cuviddec.h"
#include "dynlink_nvcuvid.h"
#include <stdint.h>
#include <string.h>
extern tcuvidCreateVideoParser cuvidCreateVideoParser;
extern tcuvidDestroyVideoParser cuvidDestroyVideoParser;
extern tcuvidParseVideoData cuvidParseVideoData;
extern tcuvidCreateDecoder cuvidCreateDecoder;
extern tcuvidDestroyDecoder cuvidDestroyDecoder;
extern tcuvidDecodePicture cuvidDecodePicture;
extern tcuvidGetDecodeStatus cuvidGetDecodeStatus;
extern tcuvidMapVideoFrame64 cuvidMapVideoFrame64;
extern tcuvidUnmapVideoFrame64 cuvidUnmapVideoFrame64;

struct job {
    CUvideodecoder decoder;
    unsigned width, height, frames, pictures;
    unsigned char *out;
    int failed;
};

static int CUDAAPI sequence(void *user, CUVIDEOFORMAT *f) {
    struct job *j = user;
    if (j->failed || j->decoder || f->codec != cudaVideoCodec_H264 || !f->progressive_sequence ||
        f->bit_depth_luma_minus8 || f->bit_depth_chroma_minus8 ||
        f->chroma_format != cudaVideoChromaFormat_420 ||
        f->coded_width != j->width || f->coded_height != j->height ||
        f->display_area.left || f->display_area.top ||
        f->display_area.right != (int)j->width || f->display_area.bottom != (int)j->height) {
        j->failed = 1;
        return 0;
    }
    CUVIDDECODECREATEINFO d = {0};
    d.CodecType = f->codec;
    d.ChromaFormat = f->chroma_format;
    d.ulWidth = d.ulTargetWidth = j->width;
    d.ulHeight = d.ulTargetHeight = j->height;
    d.ulNumOutputSurfaces = 1;
    d.ulNumDecodeSurfaces = f->min_num_decode_surfaces;
    d.OutputFormat = cudaVideoSurfaceFormat_NV12;
    d.DeinterlaceMode = cudaVideoDeinterlaceMode_Weave;
    j->failed = cuvidCreateDecoder(&j->decoder, &d) != CUDA_SUCCESS;
    return j->failed ? 0 : (int)d.ulNumDecodeSurfaces;
}

static int CUDAAPI picture(void *user, CUVIDPICPARAMS *params) {
    struct job *j = user;
    if (j->failed || !j->decoder || j->pictures++ || cuvidDecodePicture(j->decoder, params) != CUDA_SUCCESS) j->failed = 1;
    return !j->failed;
}

static int CUDAAPI display(void *user, CUVIDPARSERDISPINFO *info) {
    struct job *j = user;
    unsigned pitch = 0;
    unsigned long long address = 0;
    CUVIDPROCPARAMS p = {0};
    p.progressive_frame = 1;
    if (!info || !j->decoder || j->frames++ || !info->progressive_frame ||
        cuvidMapVideoFrame64(j->decoder, info->picture_index, &address, &pitch, &p) != CUDA_SUCCESS) {
        j->failed = 1;
        return 0;
    }
    CUDA_MEMCPY2D copy = {0};
    copy.srcMemoryType = CU_MEMORYTYPE_DEVICE;
    copy.srcDevice = address;
    copy.srcPitch = pitch;
    copy.dstMemoryType = CU_MEMORYTYPE_HOST;
    copy.dstHost = j->out;
    copy.dstPitch = copy.WidthInBytes = j->width;
    copy.Height = j->height + j->height / 2;
    CUVIDGETDECODESTATUS status = {0};
    if (cuvidGetDecodeStatus(j->decoder, info->picture_index, &status) != CUDA_SUCCESS ||
        status.decodeStatus != cuvidDecodeStatus_Success || cuMemcpy2D(&copy) != CUDA_SUCCESS) j->failed = 1;
    if (cuvidUnmapVideoFrame64(j->decoder, address) != CUDA_SUCCESS) j->failed = 1;
    return !j->failed;
}

/* Caller supplies a complete Annex B access unit and an owned NV12 destination.
 * Dimensions must match the coded/display rectangles. Output valid on success. */
int64_t simple_nvdec_avc_nv12(const void *bytes, int64_t size, int64_t width,
                               int64_t height, void *output, int64_t capacity) {
    if (!bytes || !output || size <= 0 || size > 16777216 ||
        width < 64 || height < 64 || width > 4096 || height > 4096 ||
        ((width | height) & 15) || capacity < width * height * 3 / 2) return -1;
    CUdevice dev;
    CUcontext ctx, popped;
    CUresult r = cuInit(0);
    if (r) return -10000 - (int64_t)r;
    r = cuDeviceGet(&dev, 0);
    if (r) return -20000 - (int64_t)r;
    /* cuCtxCreate pushes the exclusively owned context on this thread. */
#if CUDA_VERSION >= 13000
    r = cuCtxCreate(&ctx, NULL, CU_CTX_SCHED_BLOCKING_SYNC, dev);
#else
    r = cuCtxCreate(&ctx, CU_CTX_SCHED_BLOCKING_SYNC, dev);
#endif
    if (r) return -30000 - (int64_t)r;
    struct job j = {.width = width, .height = height, .out = output};
    int ok = 0;
    CUVIDPARSERPARAMS p = {0};
    CUvideoparser parser;
    p.CodecType = cudaVideoCodec_H264;
    p.ulMaxNumDecodeSurfaces = 1;
    p.pUserData = &j;
    p.pfnSequenceCallback = sequence;
    p.pfnDecodePicture = picture;
    p.pfnDisplayPicture = display;
    if (cuvidCreateVideoParser(&parser, &p) == CUDA_SUCCESS) {
        CUVIDSOURCEDATAPACKET pkt = {0};
        pkt.payload = bytes;
        pkt.payload_size = size;
        int accepted = cuvidParseVideoData(parser, &pkt) == CUDA_SUCCESS;
        memset(&pkt, 0, sizeof(pkt));
        pkt.flags = CUVID_PKT_ENDOFSTREAM;
        ok = accepted && cuvidParseVideoData(parser, &pkt) == CUDA_SUCCESS && !j.failed && j.frames == 1;
        if (cuvidDestroyVideoParser(parser)) ok = 0;
    }
    if (j.decoder && cuvidDestroyDecoder(j.decoder)) ok = 0;
    if (cuCtxPopCurrent(&popped) || popped != ctx) ok = 0;
    if (cuCtxDestroy(ctx)) ok = 0;
    return ok ? 0 : -3;
}
