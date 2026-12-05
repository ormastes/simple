#ifndef SIMPLE_PAYLOAD_ROOT_READ_PRIVATE_V1_H
#define SIMPLE_PAYLOAD_ROOT_READ_PRIVATE_V1_H
/* Explicitly trusted root pathname; parents of that root are caller authority.
 * Every opened root/relative component is checked no-follow. The native regular
 * leaf is handed off, never reread by pathname; caller must close exactly once. */
int64_t rt_file_open_under_root_read_v1(const uint8_t* root_ptr, int64_t root_length,
        const uint8_t* rel_ptr, int64_t rel_length) {
    char root[RT_TEXT_PATH_MAX], rel[RT_TEXT_PATH_MAX], buffer[RT_TEXT_PATH_MAX];
    char* segments[RT_UR_MAX_DEPTH];
    int count = 0;
    if (root_length <= 0 || rel_length <= 0 ||
            !rt_text_arg_to_path(root_ptr, (uint64_t)root_length, root, sizeof(root)) ||
            !rt_text_arg_to_path(rel_ptr, (uint64_t)rel_length, rel, sizeof(rel)) ||
            !rt_ur_split(rel, buffer, sizeof(buffer), segments, &count)) return -1;
    /* A trailing separator must not turn a root symlink into an intermediate
     * component before O_NOFOLLOW/OPEN_REPARSE_POINT observes it. */
    size_t root_size = strlen(root);
#if defined(_WIN32)
    while (root_size > 1 && (root[root_size - 1] == '/' || root[root_size - 1] == '\\') &&
            !(root_size == 3 && root[1] == ':')) root[--root_size] = 0;
    RtUrChain* chain = (RtUrChain*)calloc(1, sizeof(*chain));
    if (!chain) return -1;
    HANDLE file = INVALID_HANDLE_VALUE;
    if (rt_ur_walk(root, segments, count - 1, 0, chain) == 0) {
        int error = 0;
        file = rt_ur_open_rel(chain->held[chain->count - 1], segments[count - 1],
            0x1u /* FILE_READ_DATA */ | RT_UR_READ_ATTR | RT_UR_SYNC,
            FILE_SHARE_READ, RT_UR_FILE_OPEN, RT_UR_NON_DIRECTORY_FILE, &error);
        if (file != INVALID_HANDLE_VALUE && (rt_ur_check(file, 0) != 0 || GetFileType(file) != FILE_TYPE_DISK)) {
            CloseHandle(file); file = INVALID_HANDLE_VALUE;
        }
    }
    rt_ur_close(chain); free(chain);
    return file == INVALID_HANDLE_VALUE ? -1 : (int64_t)(intptr_t)file;
#elif (defined(__linux__) || defined(__APPLE__)) && defined(O_NOFOLLOW)
    while (root_size > 1 && root[root_size - 1] == '/') root[--root_size] = 0;
    int parent = rt_ur_walk(root, segments, count - 1, 0);
    if (parent < 0) return -1;
    int file = openat(parent, segments[count - 1], O_RDONLY | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK);
    rt_crt_close(parent);
    if (file < 0) return -1;
    struct stat metadata;
    if (fstat(file, &metadata) != 0 || !S_ISREG(metadata.st_mode)) {
        rt_crt_close(file); return -1;
    }
    return file;
#else
    return -1;
#endif
}
#endif
