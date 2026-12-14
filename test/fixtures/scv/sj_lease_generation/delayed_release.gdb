# x86-64 Linux core-c-bootstrap uses unlink(2) for a regular claim.
set pagination off
set confirm off
set debuginfod enabled off
catch syscall unlink
python
import gdb
import os

probe = os.environ["SJ_TEST_PROBE"]
root = os.environ["SJ_TEST_ROOT"]
token = os.environ["SJ_TEST_TOKEN"]
slot = os.environ["SJ_TEST_SLOT"]
claim = os.environ["SJ_TEST_CLAIM"]

def run_peer(mode, generation_slot):
    argv = [probe, root, token, mode, generation_slot]
    pid = os.posix_spawn(probe, argv, os.environ.copy())
    _, status = os.waitpid(pid, 0)
    if not os.WIFEXITED(status) or os.WEXITSTATUS(status) != 0:
        raise gdb.GdbError("fixture peer failed at " + mode)

# Pause on entry to the exact generation's claim unlink, after owns() succeeded.
# On x86-64 Linux the entry stop exposes -ENOSYS until the syscall executes.
gdb.execute("run", to_string=True)
for stop in range(64):
    if not gdb.selected_inferior().pid:
        raise gdb.GdbError("fixture exited before reaching its claim unlink")
    if int(gdb.parse_and_eval("(long)$rax")) == -38:
        path = gdb.parse_and_eval("(char *)$rdi").string(encoding="utf-8")
        if path == claim:
            break
    gdb.execute("continue", to_string=True)
else:
    raise gdb.GdbError("fixture did not reach the expected unlink within the stop bound")

run_peer("finish", slot)
run_peer("begin", "next")
run_peer("owns", "next")
gdb.breakpoints()[0].enabled = False
gdb.execute("continue", to_string=True)
if int(gdb.parse_and_eval("$_exitcode")) != 23:
    raise gdb.GdbError("delayed release failed to report the spent claim")
run_peer("owns", "next")
print("PASS delayed release stopped after ownership validation, successor acquired, stale claim refused")
end
