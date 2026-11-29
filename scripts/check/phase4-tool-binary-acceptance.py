#!/usr/bin/env python3
"""Exercise an actual tool executable over held-open stdio; retain SDN evidence."""
import argparse
import hashlib
import json
import pathlib
import queue
import subprocess
import threading
import time


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def read_messages(stream, messages, require_framing):
    try:
        while True:
            line = stream.readline(1024 * 1024 + 1)
            if not line:
                raise EOFError("server closed stdout")
            require(len(line) <= 1024 * 1024, "oversized protocol line")
            if line.lower().startswith(b"content-length:"):
                size = int(line.split(b":", 1)[1])
                require(0 < size <= 16 * 1024 * 1024, "invalid frame size")
                while True:
                    header = stream.readline()
                    require(bool(header), "EOF in frame headers")
                    if header in (b"\r\n", b"\n"):
                        break
                body = stream.read(size)
                require(len(body) == size, "truncated protocol frame")
            else:
                require(not require_framing, "LSP response must be framed with Content-Length")
                body = line
            messages.put(json.loads(body))
    except Exception as error:
        messages.put(error)


def protocol(binary, kind, timeout):
    args = [str(binary)] + (["--lsp"] if kind == "lsp" else [])
    messages = queue.Queue()
    # A temporary file prevents a verbose stderr writer from blocking the server.
    import tempfile
    with tempfile.TemporaryFile() as diagnostics:
        process = subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                   stderr=diagnostics)
        threading.Thread(target=read_messages, args=(process.stdout, messages, kind == "lsp"),
                         daemon=True).start()

        def send(method, params=None, request_id=None):
            message = {"jsonrpc": "2.0", "method": method}
            if params is not None:
                message["params"] = params
            if request_id is not None:
                message["id"] = request_id
            body = json.dumps(message).encode()
            payload = (b"Content-Length: " + str(len(body)).encode() + b"\r\n\r\n" + body
                       if kind == "lsp" else body + b"\n")
            process.stdin.write(payload)
            process.stdin.flush()

        def receive(request_id):
            deadline = time.monotonic() + timeout
            while True:
                remaining = deadline - time.monotonic()
                require(remaining > 0, "request deadline exceeded")
                message = messages.get(timeout=remaining)
                if isinstance(message, Exception):
                    raise message
                require(isinstance(message, dict), "response must be an object")
                if message.get("id") == request_id:
                    require(message.get("jsonrpc") == "2.0", "invalid JSON-RPC version")
                    return message

        try:
            params = ({"processId": None, "rootUri": None, "capabilities": {}}
                      if kind == "lsp" else
                      {"protocolVersion": "2025-06-18", "capabilities": {},
                       "clientInfo": {"name": "phase4-acceptance", "version": "1"}})
            send("initialize", params, 1)
            initialized = receive(1)
            require("error" not in initialized, "initialize returned error")
            result = initialized.get("result")
            require(isinstance(result, dict) and isinstance(result.get("capabilities"), dict),
                    "initialize missing capabilities")
            if kind == "lsp":
                send("initialized", {})
                send("shutdown", request_id=2)
                reply = receive(2)
                require("error" not in reply and "result" in reply, "shutdown failed")
                send("exit")
                process.stdin.close()
                require(process.wait(timeout=timeout) == 0, "LSP exit failed")
                return 3
            require(isinstance(result.get("serverInfo"), dict), "missing server identity")
            require(isinstance(result.get("protocolVersion"), str), "missing MCP protocol version")
            send("notifications/initialized", {})
            send("tools/list", {}, 2)
            listed = receive(2)
            require("error" not in listed, "tools/list returned error")
            tools = listed.get("result", {}).get("tools")
            require(isinstance(tools, list) and len(tools) > 0, "empty/missing tools inventory")
            names = []
            for tool in tools:
                require(isinstance(tool.get("name"), str) and tool["name"], "tool missing name")
                require(isinstance(tool.get("inputSchema"), dict), "tool missing input schema")
                names.append(tool["name"])
            require(len(names) == len(set(names)), "duplicate tool names")
            send("phase4/unknown-method", {}, 3)
            negative = receive(3)
            require(negative.get("error", {}).get("code") == -32601,
                    "unknown method must return -32601")
            require(process.poll() is None, "server died while client stdin remained open")
            return 4
        finally:
            if process.poll() is None:
                process.terminate()
                try:
                    process.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait(timeout=5)
            process.stdout.close()
            if not process.stdin.closed:
                process.stdin.close()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=pathlib.Path)
    parser.add_argument("--kind", required=True, choices=("mcp", "lsp", "cli"))
    parser.add_argument("--evidence", required=True, type=pathlib.Path)
    parser.add_argument("--timeout", type=float, default=30)
    args = parser.parse_args()
    started = time.monotonic()
    passed, checks, error, digest = False, 0, "", ""
    try:
        require(args.timeout > 0, "timeout must be positive")
        binary = args.binary.resolve(strict=True)
        contents = binary.read_bytes()
        digest = hashlib.sha256(contents).hexdigest()
        require(contents.startswith((b"MZ", b"\x7fELF", b"\xcf\xfa\xed\xfe",
                                     b"\xfe\xed\xfa\xcf")),
                "expected a native executable, not a source wrapper")
        if args.kind == "cli":
            result = subprocess.run([str(binary), "--help"], capture_output=True,
                                    timeout=args.timeout)
            output = (result.stdout + result.stderr).decode(errors="replace").lower()
            require(result.returncode == 0, "--help failed")
            require("usage" in output and ("t32" in output or "trace32" in output),
                    "--help missing TRACE32 usage")
            checks = 1
        else:
            checks = protocol(binary, args.kind, args.timeout)
        passed = True
    except Exception as failure:
        error = f"{type(failure).__name__}: {failure}"
    args.evidence.parent.mkdir(parents=True, exist_ok=True)
    args.evidence.write_text(
        'schema: "phase4-tool-binary-acceptance/1"\n'
        f'binary: {json.dumps(str(args.binary))}\nsha256: "{digest}"\n'
        f'kind: "{args.kind}"\nstatus: "{"PASS" if passed else "FAIL"}"\n'
        f'checks: {checks}\nelapsed_ms: {int((time.monotonic() - started) * 1000)}\n'
        f'error: {json.dumps(error)}\n', encoding="utf-8")
    print(f'{"PASS" if passed else "FAIL"}: {args.binary.name} ({checks} checks) {error}')
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
