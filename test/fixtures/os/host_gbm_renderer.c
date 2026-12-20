// One-shot Linux host prerequisite check. This does not exercise a guest.
#define _GNU_SOURCE
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/stat.h>
#include <gbm.h>
#include <EGL/egl.h>
#include <EGL/eglext.h>
#include <GL/gl.h>

static int blocked(const char *stage) {
    fprintf(stderr, "host_gbm_blocked=%s egl_error=0x%x\n", stage, eglGetError());
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    int fd = open(argv[1], O_RDWR | O_CLOEXEC);
    if (fd < 0) {
        perror(argv[1]);
        return 1;
    }
    struct stat requested, actual;
    if (fstat(fd, &requested) || !S_ISCHR(requested.st_mode)) return blocked("device");
    struct gbm_device *gbm = gbm_create_device(fd);
    if (!gbm) return blocked("gbm");
    printf("host_gbm_backend=%s\n", gbm_device_get_backend_name(gbm));
    EGLDisplay display = eglGetPlatformDisplay(EGL_PLATFORM_GBM_KHR, gbm, NULL);
    if (!display || !eglInitialize(display, NULL, NULL)) return blocked("initialize");
    if (!eglBindAPI(EGL_OPENGL_API)) return blocked("bind");
    EGLint attrs[] = {EGL_SURFACE_TYPE, EGL_WINDOW_BIT,
                      EGL_RENDERABLE_TYPE, EGL_OPENGL_BIT, EGL_NONE};
    EGLConfig config;
    EGLint count;
    if (!eglChooseConfig(display, attrs, &config, 1, &count) || !count)
        return blocked("config");
    EGLContext ctx = eglCreateContext(display, config, EGL_NO_CONTEXT, NULL);
    if (!ctx || !eglMakeCurrent(display, EGL_NO_SURFACE, EGL_NO_SURFACE, ctx))
        return blocked("context");
    const char *renderer = (const char *)glGetString(GL_RENDERER);
    if (!renderer || !*renderer) return blocked("renderer");
    printf("host_gl_renderer=%s\n", renderer);
    const char *software[] = {"llvmpipe", "softpipe", "swrast", "swiftshader",
                              "software", "lavapipe", NULL};
    for (int i = 0; software[i]; i++)
        if (strcasestr(renderer, software[i])) return blocked("software");

    // Require an EGL device tied to the requested DRM render node.
    PFNEGLQUERYDISPLAYATTRIBEXTPROC query =
        (PFNEGLQUERYDISPLAYATTRIBEXTPROC)eglGetProcAddress("eglQueryDisplayAttribEXT");
    PFNEGLQUERYDEVICESTRINGEXTPROC info =
        (PFNEGLQUERYDEVICESTRINGEXTPROC)eglGetProcAddress("eglQueryDeviceStringEXT");
    EGLAttrib device;
    if (!query || !info || !query(display, EGL_DEVICE_EXT, &device) || !device)
        return blocked("unverified-device");
    const char *ext = info((EGLDeviceEXT)device, EGL_EXTENSIONS);
    if (!ext || strstr(ext, "EGL_MESA_device_software") ||
        !strstr(ext, "EGL_EXT_device_drm_render_node"))
        return blocked("unverified-render-node");
    const char *node = info((EGLDeviceEXT)device, EGL_DRM_RENDER_NODE_FILE_EXT);
    if (!node || stat(node, &actual) || !S_ISCHR(actual.st_mode) ||
        actual.st_rdev != requested.st_rdev) return blocked("node-mismatch");
    printf("host_egl_render_node=%s\n", node);
    return 0;
}
