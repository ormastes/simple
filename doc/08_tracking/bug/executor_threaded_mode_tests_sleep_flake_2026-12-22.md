# Executor threaded-mode tests depend on timing

Status: verification_pending (P3), fixed in `e1e6f71dd0ae601e0a20102ed72646f7d436f00c`. Test code only.

`test_threaded_mode` slept 100 ms and then required the task to have run;
`test_threaded_mode_current_task_id` gave it 500 ms. On a loaded host the worker can
need longer. Review measured 4 failures in 800 runs at 16 threads (3 of 400 before
the input-lifetime change, 1 of 400 after it).

`test_worker_survives_panicking_task` had the same 100 ms wait. Once the other two
were fixed it failed in 2 of 300 runs, always because the panic was not recorded yet.

All three now wait on a channel a task sends to, with a 60 s limit that only a real
hang reaches. The first also checks that the task ran exactly once. The third sends
from a second task, which the only worker starts after recording the panic.

After: 0 failures in 400 runs of the executor and thread tests at 16 threads.
