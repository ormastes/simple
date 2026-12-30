// Pure-Simple Native iOS Metal Embedded Runtime Bridge
//
// Implements the frozen C ABI v1 declared in `simple_ios_bridge.h`, linking
// alongside `spl_metal.m` into `libsimple_embedded_app.a` for both
// `arm64-apple-ios15.0-simulator` (iOS Simulator) and `arm64-apple-ios15.0`
// (physical iPhone & iPad hardware).
//
// Renders Simple Engine2D iOS UI framebuffers (bundled as P6 PPM resources
// `frame_phone.ppm` / `frame_tablet.ppm` / `frame_tablet_landscape.ppm`, or
// an adaptive safe-area Studio fallback) onto `CAMetalLayer` drawables via
// Apple Metal (`MTLCommandQueue` + `MTLTexture` + `MTLBlitCommandEncoder`),
// with live UIKit touch feedback and safe-area/keyboard inset tracking.

#import <TargetConditionals.h>
#if TARGET_OS_IPHONE

#import <CoreGraphics/CoreGraphics.h>
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#import <QuartzCore/CAMetalLayer.h>
#import <UIKit/UIKit.h>
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

// Forward declaration from spl_metal.m so both translation units link and initialize together.
extern int64_t rt_metal_init(void);
extern int64_t rt_metal_is_available(void);

#define SIMPLE_EMBEDDED_RUNTIME_ABI_VERSION 1
#define SIMPLE_IOS_EXTERNAL_SURFACE_KIND 3

typedef struct {
    int width;
    int height;
    uint8_t *bgra; // width * height * 4 (BGRA8888 premultiplied/opaque)
} SimplePpmFrame;

@interface SimpleIosSession : NSObject
@property (nonatomic, copy) NSString *appId;
@property (nonatomic, assign) uint64_t sessionId;
@property (nonatomic, assign) int32_t widthPt;
@property (nonatomic, assign) int32_t heightPt;
@property (nonatomic, assign) int32_t widthPx;
@property (nonatomic, assign) int32_t heightPx;
@property (nonatomic, assign) int32_t scaleFactor;
@property (nonatomic, assign) int32_t insetTopPt;
@property (nonatomic, assign) int32_t insetBottomPt;
@property (nonatomic, assign) int32_t insetLeftPt;
@property (nonatomic, assign) int32_t insetRightPt;
@property (nonatomic, assign) int32_t keyboardBottomPt;
@property (nonatomic, assign) BOOL suspended;
@property (nonatomic, assign) BOOL dirty;
@property (nonatomic, assign) BOOL touchActive;
@property (nonatomic, assign) double touchXPt;
@property (nonatomic, assign) double touchYPt;
@property (nonatomic, assign) int32_t activeTabIndex;
@property (nonatomic, copy) NSString *imeText;
@property (nonatomic, weak) CAMetalLayer *metalLayer;
@property (nonatomic, strong) id<MTLDevice> device;
@property (nonatomic, strong) id<MTLCommandQueue> commandQueue;
@property (nonatomic, strong) id<MTLTexture> uploadTexture;
@property (nonatomic, assign) NSUInteger uploadWidth;
@property (nonatomic, assign) NSUInteger uploadHeight;
@property (nonatomic, assign) SimplePpmFrame phoneFrame;
@property (nonatomic, assign) SimplePpmFrame phoneLandscapeFrame;
@property (nonatomic, assign) SimplePpmFrame tabletFrame;
@property (nonatomic, assign) SimplePpmFrame tabletLandscapeFrame;
@property (nonatomic, assign) uint8_t *scratchBgra;
@property (nonatomic, assign) size_t scratchCapacity;
@property (nonatomic, assign) uint64_t framesPresented;
@end

static void SimpleFreePpmFrame(SimplePpmFrame *frame) {
    if (frame && frame->bgra) {
        free(frame->bgra);
        frame->bgra = NULL;
    }
    if (frame) {
        frame->width = 0;
        frame->height = 0;
    }
}

static BOOL SimpleParsePpmToken(const uint8_t *bytes, size_t len, size_t *pos, int *outVal) {
    size_t i = *pos;
    while (i < len) {
        uint8_t c = bytes[i];
        if (c == '#') {
            while (i < len && bytes[i] != '\n') {
                i++;
            }
        } else if (c == ' ' || c == '\t' || c == '\r' || c == '\n') {
            i++;
        } else {
            break;
        }
    }
    if (i >= len) {
        return NO;
    }
    int v = 0;
    BOOL any = NO;
    while (i < len && bytes[i] >= '0' && bytes[i] <= '9') {
        v = v * 10 + (int)(bytes[i] - '0');
        i++;
        any = YES;
    }
    if (!any) {
        return NO;
    }
    *pos = i;
    *outVal = v;
    return YES;
}

static SimplePpmFrame SimpleLoadBundledPpm(NSString *resourceName) {
    SimplePpmFrame out = {0, 0, NULL};
    NSBundle *bundle = [NSBundle mainBundle];
    NSString *path = [bundle pathForResource:resourceName ofType:@"ppm"];
    if (!path) {
        path = [bundle pathForResource:resourceName ofType:@"ppm" inDirectory:@"Resources"];
    }
    if (!path) {
        return out;
    }
    NSData *data = [NSData dataWithContentsOfFile:path];
    if (!data || data.length < 12) {
        return out;
    }
    const uint8_t *bytes = (const uint8_t *)data.bytes;
    size_t len = (size_t)data.length;
    if (bytes[0] != 'P' || bytes[1] != '6') {
        return out;
    }
    size_t pos = 2;
    int w = 0, h = 0, maxval = 0;
    if (!SimpleParsePpmToken(bytes, len, &pos, &w) ||
        !SimpleParsePpmToken(bytes, len, &pos, &h) ||
        !SimpleParsePpmToken(bytes, len, &pos, &maxval)) {
        return out;
    }
    if (w <= 0 || h <= 0 || w > 8192 || h > 8192 || maxval <= 0 || maxval > 255) {
        return out;
    }
    if (pos < len && (bytes[pos] == ' ' || bytes[pos] == '\t' || bytes[pos] == '\r' || bytes[pos] == '\n')) {
        pos++;
    }
    size_t pixelCount = (size_t)w * (size_t)h;
    if (pos + pixelCount * 3 > len) {
        return out;
    }
    uint8_t *bgra = (uint8_t *)malloc(pixelCount * 4);
    if (!bgra) {
        return out;
    }
    const uint8_t *rgb = bytes + pos;
    for (size_t p = 0; p < pixelCount; p++) {
        bgra[p * 4 + 0] = rgb[p * 3 + 2]; // B
        bgra[p * 4 + 1] = rgb[p * 3 + 1]; // G
        bgra[p * 4 + 2] = rgb[p * 3 + 0]; // R
        bgra[p * 4 + 3] = 255;            // A
    }
    out.width = w;
    out.height = h;
    out.bgra = bgra;
    return out;
}

@implementation SimpleIosSession

- (void)dealloc {
    SimpleFreePpmFrame(&_phoneFrame);
    SimpleFreePpmFrame(&_phoneLandscapeFrame);
    SimpleFreePpmFrame(&_tabletFrame);
    SimpleFreePpmFrame(&_tabletLandscapeFrame);
    if (_scratchBgra) {
        free(_scratchBgra);
        _scratchBgra = NULL;
    }
}

- (const SimplePpmFrame *)selectFrameForCurrentViewport {
    BOOL isTablet = (self.widthPt >= 600);
    BOOL isLandscape = (self.widthPt > self.heightPt);
    if (isTablet) {
        if (isLandscape && _tabletLandscapeFrame.bgra) {
            return &_tabletLandscapeFrame;
        }
        if (_tabletFrame.bgra) {
            return &_tabletFrame;
        }
        if (_phoneFrame.bgra) {
            return &_phoneFrame;
        }
    } else {
        if (isLandscape && _phoneLandscapeFrame.bgra) {
            return &_phoneLandscapeFrame;
        }
        if (_phoneFrame.bgra) {
            return &_phoneFrame;
        }
        if (_tabletFrame.bgra) {
            return &_tabletFrame;
        }
    }
    return NULL;
}

- (void)renderIntoBuffer:(uint8_t *)dst width:(NSUInteger)dstW height:(NSUInteger)dstH {
    CGColorSpaceRef cs = CGColorSpaceCreateDeviceRGB();
    CGBitmapInfo info = kCGBitmapByteOrder32Little | kCGImageAlphaPremultipliedFirst;
    CGContextRef ctx = CGBitmapContextCreate(dst, dstW, dstH, 8, dstW * 4, cs, info);
    if (!ctx) {
        CGColorSpaceRelease(cs);
        return;
    }

    // Clear to Studio Abyssal Dark background (#11111B)
    CGContextSetRGBFillColor(ctx, 17.0 / 255.0, 17.0 / 255.0, 27.0 / 255.0, 1.0);
    CGContextFillRect(ctx, CGRectMake(0, 0, (CGFloat)dstW, (CGFloat)dstH));

    const SimplePpmFrame *src = [self selectFrameForCurrentViewport];
    if (src && src->bgra && src->width > 0 && src->height > 0) {
        CGDataProviderRef provider = CGDataProviderCreateWithData(
            NULL, src->bgra, (size_t)src->width * (size_t)src->height * 4, NULL
        );
        if (provider) {
            CGImageRef img = CGImageCreate(
                (size_t)src->width, (size_t)src->height,
                8, 32, (size_t)src->width * 4,
                cs, info, provider, NULL, true, kCGRenderingIntentDefault
            );
            if (img) {
                CGContextSetInterpolationQuality(ctx, kCGInterpolationHigh);
                CGContextDrawImage(ctx, CGRectMake(0, 0, (CGFloat)dstW, (CGFloat)dstH), img);
                CGImageRelease(img);
            }
            CGDataProviderRelease(provider);
        }
    } else {
        // Fallback adaptive Studio dark card respecting live UIKit safe-area insets
        CGFloat k = (self.scaleFactor > 0) ? (CGFloat)self.scaleFactor : 1.0;
        CGFloat safeL = (CGFloat)self.insetLeftPt * k + 16.0 * k;
        CGFloat safeR = (CGFloat)self.insetRightPt * k + 16.0 * k;
        CGFloat safeT = (CGFloat)self.insetTopPt * k + 16.0 * k;
        CGFloat safeB = (CGFloat)MAX(self.insetBottomPt, self.keyboardBottomPt) * k + 16.0 * k;
        CGFloat cardW = MAX(64.0, (CGFloat)dstW - safeL - safeR);
        CGFloat cardH = MAX(64.0, (CGFloat)dstH - safeT - safeB);
        // CoreGraphics origin is bottom-left; flip y from top-down safe area
        CGRect cardRect = CGRectMake(safeL, safeB, cardW, cardH);
        CGContextSetRGBFillColor(ctx, 30.0 / 255.0, 30.0 / 255.0, 46.0 / 255.0, 1.0);
        CGContextFillRect(ctx, cardRect);
        // Top Studio Azure accent strip (#0A84FF)
        CGContextSetRGBFillColor(ctx, 10.0 / 255.0, 132.0 / 255.0, 255.0 / 255.0, 1.0);
        CGContextFillRect(ctx, CGRectMake(safeL, safeB + cardH - 6.0 * k, cardW, 6.0 * k));
    }

    // Composite subtle interactive touch ring when user touches the Metal view
    if (self.touchActive) {
        CGFloat k = (self.scaleFactor > 0) ? (CGFloat)self.scaleFactor : 1.0;
        CGFloat tx = (CGFloat)self.touchXPt * k;
        CGFloat ty = (CGFloat)dstH - (CGFloat)self.touchYPt * k;
        CGFloat r = 22.0 * k;
        CGContextSetRGBFillColor(ctx, 10.0 / 255.0, 132.0 / 255.0, 255.0 / 255.0, 0.28);
        CGContextFillEllipseInRect(ctx, CGRectMake(tx - r, ty - r, r * 2.0, r * 2.0));
        CGContextSetRGBStrokeColor(ctx, 137.0 / 255.0, 180.0 / 255.0, 250.0 / 255.0, 0.85);
        CGContextSetLineWidth(ctx, 2.0 * k);
        CGContextStrokeEllipseInRect(ctx, CGRectMake(tx - r, ty - r, r * 2.0, r * 2.0));
    }

    CGContextRelease(ctx);
    CGColorSpaceRelease(cs);
}

@end

static NSMutableDictionary<NSNumber *, SimpleIosSession *> *gSessions = nil;
static uint64_t gNextSessionId = 1;
static NSObject *gSessionLock = nil;

static void SimpleEnsureRegistry(void) {
    static dispatch_once_t onceToken;
    dispatch_once(&onceToken, ^{
        gSessionLock = [[NSObject alloc] init];
        gSessions = [[NSMutableDictionary alloc] init];
        (void)rt_metal_init();
    });
}

static SimpleIosSession *SimpleLookupSession(uint64_t sessionId) {
    SimpleEnsureRegistry();
    @synchronized(gSessionLock) {
        return gSessions[@(sessionId)];
    }
}

uint32_t simple_ios_embedded_abi_version(void) {
    return SIMPLE_EMBEDDED_RUNTIME_ABI_VERSION;
}

uint64_t simple_ios_embedded_init(const char *app_id, int32_t width_pt, int32_t height_pt, int32_t scale_factor) {
    SimpleEnsureRegistry();
    @autoreleasepool {
        SimpleIosSession *s = [[SimpleIosSession alloc] init];
        s.appId = app_id ? [NSString stringWithUTF8String:app_id] : @"com.simple.app";
        s.widthPt = width_pt > 0 ? width_pt : 390;
        s.heightPt = height_pt > 0 ? height_pt : 844;
        s.scaleFactor = scale_factor > 0 ? scale_factor : 2;
        s.widthPx = s.widthPt * s.scaleFactor;
        s.heightPx = s.heightPt * s.scaleFactor;
        s.suspended = NO;
        s.dirty = YES;
        s.imeText = @"";
        s.device = MTLCreateSystemDefaultDevice();
        if (s.device) {
            s.commandQueue = [s.device newCommandQueue];
        }
        s.phoneFrame = SimpleLoadBundledPpm(@"frame_phone");
        s.phoneLandscapeFrame = SimpleLoadBundledPpm(@"frame_phone_landscape");
        s.tabletFrame = SimpleLoadBundledPpm(@"frame_tablet");
        s.tabletLandscapeFrame = SimpleLoadBundledPpm(@"frame_tablet_landscape");

        uint64_t sid = 0;
        @synchronized(gSessionLock) {
            sid = gNextSessionId++;
            s.sessionId = sid;
            gSessions[@(sid)] = s;
        }
        NSLog(@"[simple_ios_bridge] init sid=%llu app=%@ %dx%dpt @%dx metal=%@ phonePpm=%dx%d tabletPpm=%dx%d splMetalAvail=%lld",
              (unsigned long long)sid, s.appId, s.widthPt, s.heightPt, s.scaleFactor,
              s.device ? s.device.name : @"none",
              s.phoneFrame.width, s.phoneFrame.height,
              s.tabletFrame.width, s.tabletFrame.height,
              (long long)rt_metal_is_available());
        return sid;
    }
}

void simple_ios_attach_metal_layer(uint64_t session_id, void *ca_metal_layer, int32_t width_px, int32_t height_px, int32_t scale_factor) {
    SimpleIosSession *s = SimpleLookupSession(session_id);
    if (!s || !ca_metal_layer) {
        return;
    }
    @autoreleasepool {
        CAMetalLayer *layer = (__bridge CAMetalLayer *)ca_metal_layer;
        if (!s.device) {
            s.device = layer.device ?: MTLCreateSystemDefaultDevice();
        }
        if (s.device && !s.commandQueue) {
            s.commandQueue = [s.device newCommandQueue];
        }
        if (s.device && layer.device != s.device) {
            layer.device = s.device;
        }
        layer.pixelFormat = MTLPixelFormatBGRA8Unorm;
        layer.framebufferOnly = NO;
        if (scale_factor > 0) {
            s.scaleFactor = scale_factor;
        }
        if (width_px > 0 && height_px > 0) {
            s.widthPx = width_px;
            s.heightPx = height_px;
            s.widthPt = MAX(1, width_px / MAX(1, s.scaleFactor));
            s.heightPt = MAX(1, height_px / MAX(1, s.scaleFactor));
            layer.drawableSize = CGSizeMake((CGFloat)width_px, (CGFloat)height_px);
        }
        s.metalLayer = layer;
        s.dirty = YES;
        NSLog(@"[simple_ios_bridge] attach_metal_layer sid=%llu %dx%dpx @%dx",
              (unsigned long long)session_id, s.widthPx, s.heightPx, s.scaleFactor);
    }
}

void simple_ios_resize_surface(uint64_t session_id, int32_t width_pt, int32_t height_pt, int32_t width_px, int32_t height_px, int32_t scale_factor) {
    SimpleIosSession *s = SimpleLookupSession(session_id);
    if (!s) {
        return;
    }
    if (scale_factor > 0) s.scaleFactor = scale_factor;
    if (width_pt > 0) s.widthPt = width_pt;
    if (height_pt > 0) s.heightPt = height_pt;
    if (width_px > 0) s.widthPx = width_px;
    if (height_px > 0) s.heightPx = height_px;
    CAMetalLayer *layer = s.metalLayer;
    if (layer && s.widthPx > 0 && s.heightPx > 0) {
        layer.drawableSize = CGSizeMake((CGFloat)s.widthPx, (CGFloat)s.heightPx);
    }
    s.dirty = YES;
}

void simple_ios_set_safe_area_insets(uint64_t session_id, int32_t top_pt, int32_t bottom_pt, int32_t left_pt, int32_t right_pt, int32_t keyboard_bottom_pt) {
    SimpleIosSession *s = SimpleLookupSession(session_id);
    if (!s) {
        return;
    }
    s.insetTopPt = top_pt;
    s.insetBottomPt = bottom_pt;
    s.insetLeftPt = left_pt;
    s.insetRightPt = right_pt;
    s.keyboardBottomPt = keyboard_bottom_pt;
    s.dirty = YES;
}

void simple_ios_dispatch_touch(uint64_t session_id, int64_t touch_id, int32_t phase, double x_pt, double y_pt, int64_t timestamp_ms) {
    (void)touch_id;
    (void)timestamp_ms;
    SimpleIosSession *s = SimpleLookupSession(session_id);
    if (!s) {
        return;
    }
    s.touchXPt = x_pt;
    s.touchYPt = y_pt;
    // phase: 0=Began, 1=Moved, 3=Ended, 4=Cancelled
    s.touchActive = (phase == 0 || phase == 1);
    if (phase == 0 && s.widthPt > 0 && s.heightPt > 0) {
        if (y_pt >= (double)(s.heightPt - s.insetBottomPt - 56)) {
            int32_t tab = (int32_t)((x_pt / (double)s.widthPt) * 3.0);
            if (tab < 0) tab = 0;
            if (tab > 2) tab = 2;
            s.activeTabIndex = tab;
        }
    }
    s.dirty = YES;
}

void simple_ios_dispatch_ime_text(uint64_t session_id, const char *utf8_text, bool is_marked) {
    (void)is_marked;
    SimpleIosSession *s = SimpleLookupSession(session_id);
    if (!s || !utf8_text) {
        return;
    }
    @autoreleasepool {
        NSString *txt = [NSString stringWithUTF8String:utf8_text];
        if (txt) {
            s.imeText = [s.imeText stringByAppendingString:txt];
            s.dirty = YES;
        }
    }
}

void simple_ios_render_tick(uint64_t session_id, int64_t frame_time_ns) {
    (void)frame_time_ns;
    SimpleIosSession *s = SimpleLookupSession(session_id);
    if (!s || s.suspended || !s.dirty) {
        return;
    }
    CAMetalLayer *layer = s.metalLayer;
    if (!layer || !s.device || !s.commandQueue) {
        return;
    }
    @autoreleasepool {
        id<CAMetalDrawable> drawable = [layer nextDrawable];
        if (!drawable || !drawable.texture) {
            return;
        }
        id<MTLTexture> dstTex = drawable.texture;
        NSUInteger dstW = dstTex.width;
        NSUInteger dstH = dstTex.height;
        if (dstW == 0 || dstH == 0) {
            return;
        }

        size_t needed = (size_t)dstW * (size_t)dstH * 4;
        if (s.scratchCapacity < needed) {
            uint8_t *buf = (uint8_t *)realloc(s.scratchBgra, needed);
            if (!buf) {
                return;
            }
            s.scratchBgra = buf;
            s.scratchCapacity = needed;
        }

        [s renderIntoBuffer:s.scratchBgra width:dstW height:dstH];

        if (!s.uploadTexture || s.uploadWidth != dstW || s.uploadHeight != dstH) {
            MTLTextureDescriptor *desc = [MTLTextureDescriptor
                texture2DDescriptorWithPixelFormat:MTLPixelFormatBGRA8Unorm
                                             width:dstW
                                            height:dstH
                                         mipmapped:NO];
            desc.usage = MTLTextureUsageShaderRead;
            desc.storageMode = MTLStorageModeShared;
            s.uploadTexture = [s.device newTextureWithDescriptor:desc];
            s.uploadWidth = dstW;
            s.uploadHeight = dstH;
        }
        if (!s.uploadTexture) {
            return;
        }

        [s.uploadTexture replaceRegion:MTLRegionMake2D(0, 0, dstW, dstH)
                           mipmapLevel:0
                             withBytes:s.scratchBgra
                           bytesPerRow:dstW * 4];

        id<MTLCommandBuffer> cmdBuf = [s.commandQueue commandBuffer];
        if (!cmdBuf) {
            return;
        }
        id<MTLBlitCommandEncoder> blit = [cmdBuf blitCommandEncoder];
        if (!blit) {
            return;
        }
        [blit copyFromTexture:s.uploadTexture
                  sourceSlice:0
                  sourceLevel:0
                 sourceOrigin:MTLOriginMake(0, 0, 0)
                   sourceSize:MTLSizeMake(dstW, dstH, 1)
                    toTexture:dstTex
             destinationSlice:0
             destinationLevel:0
            destinationOrigin:MTLOriginMake(0, 0, 0)];
        [blit endEncoding];
        [cmdBuf presentDrawable:drawable];
        [cmdBuf commit];

        s.framesPresented += 1;
        s.dirty = NO;
        if (s.framesPresented == 1) {
            NSLog(@"[simple_ios_bridge] presented first Metal frame sid=%llu %lux%lu device=%@",
                  (unsigned long long)session_id, (unsigned long)dstW, (unsigned long)dstH, s.device.name);
        }
    }
}

void simple_ios_suspend(uint64_t session_id) {
    SimpleIosSession *s = SimpleLookupSession(session_id);
    if (s) {
        s.suspended = YES;
    }
}

void simple_ios_resume(uint64_t session_id) {
    SimpleIosSession *s = SimpleLookupSession(session_id);
    if (s) {
        s.suspended = NO;
        s.dirty = YES;
    }
}

void simple_ios_memory_warning(uint64_t session_id, int32_t level) {
    (void)level;
    SimpleIosSession *s = SimpleLookupSession(session_id);
    if (!s) {
        return;
    }
    s.uploadTexture = nil;
    s.uploadWidth = 0;
    s.uploadHeight = 0;
    if (s.scratchBgra) {
        free(s.scratchBgra);
        s.scratchBgra = NULL;
        s.scratchCapacity = 0;
    }
    s.dirty = YES;
}

void simple_ios_shutdown(uint64_t session_id) {
    SimpleEnsureRegistry();
    @synchronized(gSessionLock) {
        [gSessions removeObjectForKey:@(session_id)];
    }
}

#endif /* TARGET_OS_IPHONE */
