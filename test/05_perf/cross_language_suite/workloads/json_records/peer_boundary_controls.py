"""Optional peer contract checks; invoke with `node PATH/bench.js` or a Unix Rust binary."""
import json
import os
import subprocess
import sys
import time


def main():
    mode, *command = sys.argv[1:]
    if not command:
        raise ValueError("expected a peer command")
    if mode == "large-pipe":
        source = [{"id": i, "name": "a" * 1024, "val": 0, "ok": True} for i in range(20)]
        payload = json.dumps(source, separators=(",", ":"))
        cells = [len(source)]
        for row in source:
            cells.extend([row["id"], 0, 1, len(row["name"]), *row["name"].encode("ascii")])
        expected = ("json_values=" + ",".join(map(str, cells)) + "\n").encode("ascii")
        with subprocess.Popen(command + ["--json", payload], stdout=subprocess.PIPE, stderr=subprocess.PIPE) as child:
            time.sleep(0.1)  # Give the asynchronous writer a chance to fill the pipe.
            stdout, stderr = child.communicate(timeout=30)
            if (child.returncode, stdout, stderr) != (0, expected, b""):
                raise RuntimeError(f"large raw pipe mismatch: status={child.returncode}, bytes={len(stdout)}/{len(expected)}, stderr={stderr!r}")
    elif mode == "invalid-unix-argv":
        if os.name != "posix":
            raise ValueError("Unix byte argv required")
        for arguments in [[b"\xff"], [b"--json", b"[\xff]"]]:
            child = subprocess.run([*map(os.fsencode, command), *arguments], capture_output=True, timeout=30)
            if (child.returncode, child.stdout, child.stderr) != (2, b"", b""):
                raise RuntimeError(f"invalid Unix argv refusal mismatch: {child.returncode}, {child.stdout!r}, {child.stderr!r}")
    else:
        raise ValueError(f"unknown mode {mode!r}")
    print(mode + " PASS")


if __name__ == "__main__":
    main()
