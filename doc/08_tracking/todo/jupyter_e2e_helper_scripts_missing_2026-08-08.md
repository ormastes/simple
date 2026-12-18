# Jupyter E2E helper scripts referenced but never built

`doc/07_guide/app/tools/jupyter.md` documents two local E2E test helpers,
`test/03_system/tools/jupyter/helpers/run_server_check.py` (full server E2E
over HTTP + ZMQ) and `run_notebook_server_test.py` (notebook execution via
nbconvert). Neither exists; the only helper actually present is
`wrapper_transport_roundtrip.py`. Worse, this isn't just a doc-staleness
issue: the system spec `test/03_system/tools/jupyter/
jupyter_notebook_server_system_spec.spl` itself calls these two scripts by
name via `rt_process_run("python3", [helper, ...])`, but at the even-older
path `test/system/jupyter/helpers/...` (missing the `03_` and `tools/`
segments), so those spec scenarios can never have found the helper even if
it existed.

# TODO: [test][P2] Build (or restore) the Jupyter full-server and notebook-exec E2E helpers
Implement `run_server_check.py` (starts a real `jupyter notebook`/kernel
server and exercises it over HTTP + ZMQ) and `run_notebook_server_test.py`
(runs a `.ipynb` fixture through `nbconvert --execute` and checks outputs),
under `test/03_system/tools/jupyter/helpers/`, and fix the stale
`test/system/jupyter/helpers/...` path used in
`jupyter_notebook_server_system_spec.spl` to point at the real
`test/03_system/tools/jupyter/helpers/...` location. Until then, those spec
scenarios do not exercise real server/notebook-execution behavior.

# Outcome 2026-12-18 (TODO row 180)

History check: neither helper was ever committed to git — `git log --all
--oneline -- '*run_server_check.py' '*run_notebook_server_test.py'` finds no
version, so there was nothing to restore; commit b931eb5e244 (2026-11-11)
removed the spec *callers* because the scripts they referenced did not exist,
and it also removed the stale `test/system/jupyter/helpers/...` path issue
along with them (the current
`jupyter_notebook_server_system_spec.spl` no longer invokes either helper).

Built both helpers fresh under `test/03_system/tools/jupyter/helpers/`,
matching the interface the old spec used:

- `run_server_check.py` — no args. Starts a real `jupyter notebook` server
  (localhost, no token), checks HTTP `GET /api/status`, `GET
  /api/kernelspecs` (lists `simple`), `POST /api/sessions`, then attaches
  over ZMQ to the server-spawned kernel via its runtime-dir connection file
  and executes `print "Hello from Simple!"` and `val x = 42` + `print x`.
  Prints `ALL CHECKS PASSED`; exit 0/1.
- `run_notebook_server_test.py` — `--notebook <path>` (repeatable),
  `--skip-server`, `--timeout`. Runs the fixture through `nbconvert
  --execute` on the `simple` kernel and verifies per-cell (no error outputs,
  `print` cells produce output). Without `--skip-server` it first runs
  `run_server_check.py` as a subprocess. Prints `ALL CHECKS PASSED`; exit
  0/1.

Both follow the `wrapper_transport_roundtrip.py` style (PASS/FAIL report
lines, non-zero exit on failure) and reuse its JUPYTER_PATH throwaway-
kernelspec trick so they work from a fresh checkout without `install.shs`,
launching with `SIMPLE_REPO_ROOT` set so `kernel_wrapper.py` finds
`bin/simple`. `doc/07_guide/app/tools/jupyter.md` no longer claims the
helpers are "planned but not yet built" and documents how to run all three
helpers.

Verified on 2026-12-18 from worktree `.claude/worktrees/todo-180` (branch
`work/todo-180-jupyter-helpers`), on a Windows host with Python 3.14:

- `python -m py_compile` clean on both helpers;
  `run_notebook_server_test.py --help` smoke OK (deps import deferred until
  after arg parsing, so --help works on a bare host).
- Real end-to-end smoke in a throwaway venv (`notebook`,
  `jupyter_client`, `pyzmq`, `nbconvert`, `ipykernel`) with an ipykernel
  stand-in registered as the `simple` kernelspec (no Simple runtime on this
  host, per task constraints; no Simple code was run):
  - `run_server_check.py`: server readiness, `GET /api/status`,
    `GET /api/kernelspecs`, `POST /api/sessions`, runtime connection-file
    discovery, and the ZMQ kernel_info handshake all PASS; the two
    Simple-syntax cell checks correctly FAIL against the stand-in with the
    kernel error captured as detail; exit 1.
  - `run_server_check.py` with no registered `simple` kernelspec: the
    helper's throwaway-kernelspec fallback engaged (wrapper-based spec via
    `JUPYTER_PATH`); wrapper kernel could not answer without `bin/simple`
    and the check failed gracefully with the troubleshooting hint; exit 1.
  - `run_notebook_server_test.py --notebook <py smoke fixture>
    --skip-server`: per-cell output shown, `ALL CHECKS PASSED`, exit 0.
  - Same helper against the real `fixtures/hello.ipynb` (Simple syntax):
    cell SyntaxError surfaced from nbconvert, exit 1.
  - `run_notebook_server_test.py` without `--skip-server`: runs
    `run_server_check.py` as a subprocess first, then the notebook, and
    aggregates both results into the final exit code.
  - Bugs found and fixed during the smoke: jupyter_server 2.x XSRF check
    rejected scripted POSTs (server now launched with
    `--ServerApp.disable_check_xsrf=True`); `KernelClient.wait_for_ready`
    misreports "Kernel died" for manager-less clients on hosts with a
    flaky heartbeat channel (replaced with a direct kernel_info
    request/reply handshake); `execute_and_collect` spun until its deadline
    on error-status replies (now stops at the idle status message).

Open scope remaining for row 180:
- `jupyter_notebook_server_system_spec.spl` callers were NOT re-added
  (b931eb5e deliberately removed them; re-adding is a separate spec-evidence
  decision for the spec owner, now trivial since the helpers exist at the
  documented path with the documented CLI).
- Real-kernel runs (Simple runtime present) of both helpers remain to be
  exercised in CI/Docker; this host cannot build Simple.
