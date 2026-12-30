/* Include after baremetal_stubs.c. The kernel refuses every path when no
 * permission owner is linked; tests about other file behaviour allow them all. */
int64_t spl_shim_file_path_authorize(uint64_t operation, uint64_t user_path, uint64_t len, uint64_t flags,
    uint64_t out, uint64_t cap)
{
    (void)operation;
    (void)flags;
    return svc_copy_path(user_path, len, (char *)(uintptr_t)out, cap) < 0 ? -14 : (int64_t)len;
}
