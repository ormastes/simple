#!/usr/bin/env python3
"""Full-server E2E check for the Simple Jupyter integration.

Starts a REAL `jupyter notebook` server on localhost, then exercises it
end to end exactly the way the documented Docker E2E flow does:

  1. HTTP GET  /api/status       -> server alive
  2. HTTP GET  /api/kernelspecs  -> "simple" kernel listed
  3. HTTP POST /api/sessions     -> server spawns a Simple kernel session
  4. ZMQ execute_request `print "Hello from Simple!"` -> output verified
  5. ZMQ execute_request `val x = 42\nprint x`         -> "42" verified

Step 5 goes over real ZMQ channels against the kernel the SERVER started:
the session response gives the kernel id, and the server's runtime dir
holds the kernel-<id>.json connection file the wrapper was launched with,
which is all jupyter_client needs to attach.

This is a manual verification helper, not an sspec -- it is meant to be run
directly (`python3 run_server_check.py`) on a host with the Simple runtime
built (`bin/simple`), the notebook server installed (`pip install notebook
jupyter_client pyzmq`), and the repo checkout present. It prints PASS/FAIL
per check, "ALL CHECKS PASSED" on success, and exits non-zero on any
failure.

If the "simple" kernelspec is not registered (tools/jupyter/install.shs not
run), a throwaway kernelspec pointing at THIS checkout's kernel_wrapper.py
is exposed via JUPYTER_PATH for the duration of the run -- the same trick
wrapper_transport_roundtrip.py uses -- so the helper is self-contained. The
server is launched with SIMPLE_REPO_ROOT set to the checkout root, which is
how kernel_wrapper.py locates bin/simple.
"""

import json
import os
import shutil
import socket
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request

REPO_ROOT = os.path.abspath(
    os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "..", "..")
)
WRAPPER = os.path.join(REPO_ROOT, "tools", "jupyter", "kernel_wrapper.py")
HELPERS_DIR = os.path.dirname(os.path.abspath(__file__))
KERNEL_NAME = "simple"

try:
    from jupyter_client import BlockingKernelClient
    from jupyter_client.kernelspec import KernelSpecManager
except ImportError:
    sys.stderr.write(
        "run_server_check.py: jupyter_client is required "
        "(pip install jupyter_client pyzmq)\n"
    )
    sys.exit(1)

FAILURES = []


def report(label, condition, detail=""):
    if condition:
        print(f"PASS - {label}")
    else:
        print(f"FAIL - {label} {detail}")
        FAILURES.append(label)


def ensure_simple_kernelspec():
    """Expose a 'simple' kernelspec if none is registered.

    Returns a temp dir to clean up (or None). If a real 'simple' kernelspec
    already exists in the environment we use it as-is; otherwise we drop a
    kernels/simple/kernel.json under a temp dir on JUPYTER_PATH pointing at
    this checkout's wrapper. Nothing touches the user's real kernel registry.
    """
    ksm = KernelSpecManager()
    if KERNEL_NAME in ksm.find_kernel_specs():
        return None
    tmp_dir = tempfile.mkdtemp(prefix="simple_server_check_")
    kdir = os.path.join(tmp_dir, "kernels", KERNEL_NAME)
    os.makedirs(kdir)
    with open(os.path.join(kdir, "kernel.json"), "w", encoding="utf-8") as f:
        json.dump(
            {
                "argv": [sys.executable, WRAPPER, "-f", "{connection_file}"],
                "display_name": "Simple",
                "language": "simple",
            },
            f,
        )
    existing = os.environ.get("JUPYTER_PATH", "")
    os.environ["JUPYTER_PATH"] = tmp_dir if not existing else tmp_dir + os.pathsep + existing
    return tmp_dir


def free_port():
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


def http_json(method, port, path, payload=None, timeout=10):
    url = f"http://127.0.0.1:{port}{path}"
    data = json.dumps(payload).encode() if payload is not None else None
    req = urllib.request.Request(
        url, data=data, method=method, headers={"Content-Type": "application/json"}
    )
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return resp.status, json.loads(resp.read().decode() or "{}")
    except urllib.error.HTTPError as exc:
        try:
            body = json.loads(exc.read().decode() or "{}")
        except Exception:
            body = {"error": str(exc)}
        return exc.code, body


def wait_for_server(port, timeout=60):
    deadline = time.time() + timeout
    while time.time() < deadline:
        try:
            status, _ = http_json("GET", port, "/api/status", timeout=2)
            if status == 200:
                return True
        except (urllib.error.URLError, ConnectionError, OSError):
            pass
        time.sleep(0.5)
    return False


def runtime_connection_file(kernel_id, timeout=30):
    """Locate kernel-<id>.json in the runtime dir of the server we started."""
    from jupyter_core.paths import jupyter_runtime_dir

    patterns = [
        lambda d: os.path.join(d, f"kernel-{kernel_id}.json"),
        lambda d: os.path.join(d, f"{kernel_id}.json"),
    ]
    deadline = time.time() + timeout
    while time.time() < deadline:
        for base in {jupyter_runtime_dir(), os.path.join(REPO_ROOT, ".simple")}:
            for make in patterns:
                candidate = make(base)
                if os.path.exists(candidate):
                    return candidate
        time.sleep(0.5)
    return None


def execute_and_collect(kc, code, idle_timeout=120):
    """Send execute_request, wait for execute_reply, collect iopub stream text."""
    msg_id = kc.execute(code)
    stream_text = []
    reply = None
    deadline = time.time() + idle_timeout
    while time.time() < deadline:
        try:
            msg = kc.get_iopub_msg(timeout=1)
        except Exception:
            msg = None
        if msg and msg.get("parent_header", {}).get("msg_id") == msg_id:
            mt = msg["header"]["msg_type"]
            if mt == "stream":
                stream_text.append(msg["content"].get("text", ""))
            elif mt == "error":
                stream_text.append("\n".join(msg["content"].get("traceback", [])))
            elif mt == "status" and msg["content"].get("execution_state") == "idle":
                # kernel finished this request; give late-arriving shell reply
                # a brief window then stop either way
                if reply is None:
                    try:
                        reply = kc.get_shell_msg(timeout=2)
                    except Exception:
                        pass
                break
        try:
            shell = kc.get_shell_msg(timeout=1)
        except Exception:
            shell = None
        if shell and shell.get("parent_header", {}).get("msg_id") == msg_id:
            if shell["header"]["msg_type"] == "execute_reply":
                reply = shell
    return reply, "".join(stream_text)


def main():
    if not os.path.exists(WRAPPER):
        sys.stderr.write(f"kernel wrapper not found at {WRAPPER}\n")
        return 1
    jupyter = shutil.which("jupyter")
    if jupyter is None:
        sys.stderr.write("run_server_check.py: jupyter executable is required (pip install notebook)\n")
        return 1

    os.environ.setdefault("SIMPLE_REPO_ROOT", REPO_ROOT)
    kernelspec_tmp = ensure_simple_kernelspec()
    server = None
    session_id = None
    port = free_port()
    try:
        server = subprocess.Popen(
            [
                jupyter,
                "notebook",
                "--no-browser",
                "--ip=127.0.0.1",
                f"--port={port}",
                "--ServerApp.token=",
                "--ServerApp.password=",
                # local ephemeral no-token server: don't demand the XSRF
                # cookie/header dance from this scripted client
                "--ServerApp.disable_check_xsrf=True",
            ],
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            env=dict(os.environ, SIMPLE_REPO_ROOT=REPO_ROOT),
        )

        report("server becomes ready (GET /api/status)", wait_for_server(port))

        status, body = http_json("GET", port, "/api/status")
        report(
            "GET /api/status returns 200",
            status == 200 and "connections" in body,
            detail=str(body)[:200],
        )

        status, body = http_json("GET", port, "/api/kernelspecs")
        specs = (body.get("kernelspecs") or {}) if isinstance(body, dict) else {}
        report(
            "GET /api/kernelspecs lists the 'simple' kernel",
            status == 200 and KERNEL_NAME in specs,
            detail=str(sorted(specs))[:200],
        )

        status, session = http_json(
            "POST",
            port,
            "/api/sessions",
            payload={
                "path": "simple-e2e-check.ipynb",
                "type": "notebook",
                "name": "simple-e2e-check",
                "kernel": {"name": KERNEL_NAME},
            },
        )
        kernel_id = (session.get("kernel") or {}).get("id") if isinstance(session, dict) else None
        session_id = session.get("id") if isinstance(session, dict) else None
        report(
            "POST /api/sessions starts a Simple kernel session",
            status in (200, 201) and kernel_id,
            detail=str(session)[:200],
        )

        if kernel_id:
            conn_file = runtime_connection_file(kernel_id)
            report(
                "kernel connection file appears in the server runtime dir",
                conn_file is not None,
                detail=f"kernel id {kernel_id}",
            )
            if conn_file:
                kc = BlockingKernelClient()
                kc.load_connection_file(conn_file)
                kc.start_channels()
                try:
                    # Handshake via a real kernel_info_request/reply round trip
                    # on the shell channel -- deliberately NOT wait_for_ready(),
                    # which for a client without a KernelManager decides
                    # liveness from the heartbeat channel and can report
                    # "Kernel died before replying to kernel_info" on hosts
                    # where the hb channel is flaky (seen on Windows).
                    msg_id = kc.kernel_info()
                    deadline = time.time() + 60
                    reply = None
                    while time.time() < deadline:
                        try:
                            msg = kc.get_shell_msg(timeout=1)
                        except Exception:
                            continue
                        if (
                            msg.get("parent_header", {}).get("msg_id") == msg_id
                            and msg["header"]["msg_type"] == "kernel_info_reply"
                        ):
                            reply = msg
                            break
                    report(
                        "ZMQ kernel_info handshake with the server-spawned kernel",
                        reply is not None,
                        detail=(
                            "kernel did not answer -- is the Simple runtime built? "
                            "see doc/07_guide/app/tools/jupyter.md#troubleshooting"
                        ),
                    )
                    if reply is not None:
                        reply, out = execute_and_collect(kc, 'print "Hello from Simple!"')
                        report(
                            "execute `print \"Hello from Simple!\"` -> output echoed",
                            reply is not None
                            and reply["content"].get("status") == "ok"
                            and "Hello from Simple!" in out,
                            detail=out[-200:],
                        )
                        reply, out = execute_and_collect(kc, "val x = 42\nprint x")
                        report(
                            "execute `val x = 42` + `print x` -> cross-cell state yields 42",
                            reply is not None
                            and reply["content"].get("status") == "ok"
                            and "42" in out,
                            detail=out[-200:],
                        )
                finally:
                    kc.stop_channels()
    finally:
        if session_id is not None:
            try:
                http_json("DELETE", port, f"/api/sessions/{session_id}")
            except Exception:
                pass
        if server is not None:
            server.terminate()
            try:
                server.wait(timeout=10)
            except subprocess.TimeoutExpired:
                server.kill()
                server.wait(timeout=10)
        if kernelspec_tmp:
            shutil.rmtree(kernelspec_tmp, ignore_errors=True)

    if FAILURES:
        print(f"\n{len(FAILURES)} check(s) failed: {FAILURES}")
        return 1
    print("\nALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
