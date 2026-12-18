#!/usr/bin/env python3
"""Notebook-execution E2E check for the Simple Jupyter integration.

Runs a .ipynb fixture through `nbconvert --execute` on the "simple" kernel
(the real kernel_wrapper.py + Simple runtime, not a mock) and verifies:

  1. every code cell executed without an error output
  2. every `print` cell produced non-empty stream output (the kernel's
     stdout is what a Jupyter user would see in the notebook)

Cell output text is printed per cell so a failing run shows exactly what the
kernel returned.

By default the helper ALSO runs the full-server check
(`run_server_check.py` in this directory) first -- pass `--skip-server` to
execute only the notebook part (the mode the system spec uses).

This is a manual verification helper, not an sspec -- it is meant to be run
directly, e.g.:

    python3 run_notebook_server_test.py \
        --notebook test/03_system/tools/jupyter/fixtures/hello.ipynb

It prints PASS/FAIL per check, "ALL CHECKS PASSED" on success, and exits
non-zero on any failure. It needs nbconvert + jupyter_client + pyzmq, and a
built Simple runtime (`bin/simple`) reachable from the checkout -- the
wrapper locates it via the SIMPLE_REPO_ROOT env var this helper sets.

If the "simple" kernelspec is not registered (tools/jupyter/install.shs not
run), a throwaway kernelspec pointing at THIS checkout's kernel_wrapper.py
is exposed via JUPYTER_PATH for the duration of the run -- the same trick
wrapper_transport_roundtrip.py uses -- so the helper is self-contained.
"""

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile

REPO_ROOT = os.path.abspath(
    os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "..", "..")
)
WRAPPER = os.path.join(REPO_ROOT, "tools", "jupyter", "kernel_wrapper.py")
HELPERS_DIR = os.path.dirname(os.path.abspath(__file__))
SERVER_CHECK = os.path.join(HELPERS_DIR, "run_server_check.py")
KERNEL_NAME = "simple"

try:
    import nbformat
    from nbconvert.preprocessors import ExecutePreprocessor
    HAVE_NBCONVERT = True
except ImportError:
    HAVE_NBCONVERT = False

FAILURES = []


def report(label, condition, detail=""):
    if condition:
        print(f"PASS - {label}")
    else:
        print(f"FAIL - {label} {detail}")
        FAILURES.append(label)


def ensure_simple_kernelspec():
    """Expose a 'simple' kernelspec if none is registered. Returns temp dir or None."""
    from jupyter_client.kernelspec import KernelSpecManager

    ksm = KernelSpecManager()
    if KERNEL_NAME in ksm.find_kernel_specs():
        return None
    tmp_dir = tempfile.mkdtemp(prefix="simple_notebook_check_")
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


def check_server():
    """Run the full-server E2E helper as a subprocess; its PASS/FAIL is our check."""
    print(f"== full-server check: {SERVER_CHECK} ==")
    proc = subprocess.run(
        [sys.executable, SERVER_CHECK],
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        timeout=600,
    )
    print(proc.stdout.decode(errors="replace"))
    report("run_server_check.py (full-server E2E)", proc.returncode == 0)


def check_notebook(path, timeout):
    """Execute one notebook through nbconvert and verify per-cell results."""
    label = os.path.relpath(path, REPO_ROOT) if path.startswith(REPO_ROOT) else path
    if not os.path.exists(path):
        report(f"notebook exists: {label}", False, detail=path)
        return
    nb = nbformat.read(path, as_version=4)
    kernel_name = nb.metadata.get("kernelspec", {}).get("name", KERNEL_NAME)

    preprocessor = ExecutePreprocessor(timeout=timeout, kernel_name=kernel_name)
    try:
        preprocessor.preprocess(nb, {"metadata": {"path": os.path.dirname(os.path.abspath(path))}})
    except Exception as exc:
        report(f"nbconvert --execute: {label}", False, detail=str(exc)[:300])
        return

    code_cells = [c for c in nb.cells if c.cell_type == "code"]
    failed = False
    for i, cell in enumerate(code_cells):
        source = "".join(cell.source if isinstance(cell.source, list) else [cell.source])
        errors = [o for o in cell.outputs if o.output_type == "error"]
        streams = [
            o.get("text", "")
            for o in cell.outputs
            if o.output_type == "stream" and o.get("name") == "stdout"
        ]
        out_text = "".join(streams).strip()
        print(f"  cell {i}: {source.strip()!r} -> {out_text!r}")
        if errors:
            failed = True
            print(f"  cell {i} error output: {'; '.join(e.get('ename', '?') for e in errors)}")
        if "print" in source and not out_text:
            failed = True
    report(
        f"nbconvert --execute: {label}",
        not failed,
        detail=f"{len(code_cells)} code cell(s)",
    )


def main():
    parser = argparse.ArgumentParser(
        description="E2E notebook-execution check for the Simple Jupyter kernel."
    )
    parser.add_argument(
        "--notebook",
        action="append",
        required=True,
        help="path to a .ipynb fixture (repeatable); resolved against the repo root "
        "if not found relative to cwd",
    )
    parser.add_argument(
        "--skip-server",
        action="store_true",
        help="only execute the notebook(s); skip the full-server E2E check",
    )
    parser.add_argument(
        "--timeout",
        type=int,
        default=300,
        help="per-cell execution timeout in seconds (default: 300)",
    )
    args = parser.parse_args()

    if not HAVE_NBCONVERT:
        sys.stderr.write(
            "run_notebook_server_test.py: nbconvert + nbformat are required "
            "(pip install nbconvert nbformat jupyter_client pyzmq)\n"
        )
        return 1

    if not os.path.exists(WRAPPER):
        sys.stderr.write(f"kernel wrapper not found at {WRAPPER}\n")
        return 1

    os.environ.setdefault("SIMPLE_REPO_ROOT", REPO_ROOT)
    kernelspec_tmp = ensure_simple_kernelspec()
    try:
        if not args.skip_server:
            check_server()
        for path in args.notebook:
            if not os.path.exists(path) and os.path.exists(os.path.join(REPO_ROOT, path)):
                path = os.path.join(REPO_ROOT, path)
            check_notebook(path, args.timeout)
    finally:
        if kernelspec_tmp:
            shutil.rmtree(kernelspec_tmp, ignore_errors=True)

    if FAILURES:
        print(f"\n{len(FAILURES)} check(s) failed: {FAILURES}")
        return 1
    print("\nALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
