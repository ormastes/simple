"""Real native HTTPS install regression; requires an explicitly pretrusted test TLS certificate.

This driver never changes OS trust or disables certificate validation. --self-check
checks the independent signed fixture through Python's isolated CA input only.
"""
import argparse
import gzip
import hashlib
from io import BytesIO
import json
import os
from pathlib import Path
import ssl
import subprocess
import tarfile
import tempfile
import threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

import signed_registry as fixture


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--target", required=True)
    parser.add_argument("--tls-cert", type=Path, required=True, help="Owned cert with IP SAN 127.0.0.1, already trusted by native provider")
    parser.add_argument("--tls-key", type=Path, required=True)
    parser.add_argument("--temp-parent", type=Path)
    parser.add_argument("--content-addressed-snapshot", action="store_true")
    parser.add_argument("--self-check", action="store_true", help="Fixture TLS oracle only; does not claim native execution")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    cert, key = args.tls_cert.resolve(strict=True), args.tls_key.resolve(strict=True)
    repo = Path(__file__).resolve().parents[3]
    root = Path(tempfile.mkdtemp(prefix="pkg-https-stream-", dir=args.temp_parent)).resolve()
    # Counter-derived bytes avoid both external randomness and a tiny compressed fixture.
    payload = b"".join(hashlib.sha256(index.to_bytes(8, "little")).digest() for index in range(131073))
    path = "lib/greeting/large.bin"
    descriptor = dict(package=dict(schema="simple-package/1", registry=fixture.REGISTRY,
        name=fixture.PACKAGE, version=fixture.VERSION, kind="library"),
        archive=dict(format="simple-spk-archive/1", container="tar", compression="gzip"),
        artifact=dict(role="distribution"), platform=dict(host=args.target, profile="release"),
        compatibility=dict(package_epoch=3), dependencies=[])
    metadata = [("metadata/package.sdn", fixture.sdn(descriptor).encode("ascii")),
        ("metadata/integrity.sdn", fixture.sdn(dict(schema="simple-package-integrity/1",
            files={path: fixture.digest(payload)})).encode("ascii")), (path, payload)]
    tar = BytesIO()
    with tarfile.open(fileobj=tar, mode="w", format=tarfile.USTAR_FORMAT) as output:
        for name, data in metadata:
            member = tarfile.TarInfo(name)
            member.size, member.mode = len(data), 0o644
            output.addfile(member, BytesIO(data))
    archive = gzip.compress(tar.getvalue(), compresslevel=0, mtime=0)
    assert 3 * 1024 * 1024 < len(archive) < 16 * 1024 * 1024
    (root / "greeting.spk").write_bytes(archive)
    requests = []
    mode = "exact"
    routes = {}
    addressed_signature = None

    class Handler(BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def log_message(self, *unused):
            pass

        def do_GET(self):
            self.close_connection = True
            requests.append(self.path)
            if self.path not in routes:
                self.send_error(404)
                return
            media, body = routes[self.path]
            declared = len(body)
            if self.path == addressed_signature and mode == "bad-snapshot-signature":
                body = bytes([body[0] ^ 1]) + body[1:]
            if self.path == "/greeting.spk":
                if mode == "short": body = body[:-1]
                elif mode == "oversized": body, declared = body + b"x", declared + 1
                elif mode == "wrong": body = body[:-1] + bytes([body[-1] ^ 1])
            self.send_response(200)
            self.send_header("Content-Type", media)
            self.send_header("Content-Length", str(declared))
            self.send_header("Connection", "close")
            self.end_headers()
            try:
                self.wfile.write(body)
            except (BrokenPipeError, ConnectionResetError, ssl.SSLError):
                pass

    with tempfile.TemporaryDirectory(prefix="keys-", dir=root) as signing:
        with ThreadingHTTPServer(("127.0.0.1", 0), Handler) as server:
            origin = f"https://127.0.0.1:{server.server_port}"
            routes, snapshot_key, shard_key = fixture.make_index(Path(signing), origin, archive, args.target)
            signature_route = None
            if args.content_addressed_snapshot:
                snapshot_digest = fixture.digest(routes["/snapshot.sdn"][1])
                addressed_signature = f"/objects/sha256/{snapshot_digest}.ed25519"
                routes[addressed_signature] = routes.pop("/snapshot.ed25519")
                signature_route = "content-addressed"
            binding = root / "binding.sdn"
            fixture.write_binding(binding, origin, "127.0.0.1", snapshot_key, shard_key,
                                  snapshot_signature_route=signature_route)
            security = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
            security.load_cert_chain(cert, key)
            server.socket = security.wrap_socket(server.socket, server_side=True)
            if args.self_check:
                fixture.check_tls(server, cert, routes)
                print(f"FIXTURE ONLY: {len(archive)} archive bytes; sha256={fixture.digest(archive)}; {root}")
                return
            thread = threading.Thread(target=server.serve_forever, daemon=True)
            thread.start()
            try:
                def install(case, success):
                    project = root / case
                    project.mkdir(exist_ok=True)
                    store = project / "store"
                    env = dict(os.environ, SIMPLE_USER_STORAGE_ROOT=str(store),
                        SIMPLE_WORKTREE_STORAGE_ROOT=str(project / "worktree-store"))
                    command = [str(binary), "pkg", "install", fixture.PACKAGE + "@" + fixture.VERSION,
                        "--kind=library", "--registry=" + fixture.REGISTRY, "--registry-binding=" + str(binding),
                        "--toolchain-version=" + str(repo / "release/version.sdn"), "--json"]
                    child = subprocess.run(command, cwd=project, env=env, capture_output=True, timeout=180)
                    (project / f"client-{len(list(project.glob('client-*.log')))}.log").write_bytes(child.stdout + child.stderr)
                    assert (child.returncode == 0) == success, f"{case}: exit {child.returncode}; see {project}"
                    return store, child.stdout

                store, stdout = install("exact", True)
                assert json.loads(stdout) == {"status": "activated", "archive_sha256": fixture.digest(archive)}
                if addressed_signature is not None:
                    assert requests[:2] == ["/snapshot.sdn", addressed_signature]
                    assert "/snapshot.ed25519" not in requests
                assert requests.count("/greeting.spk") == 1
                installed = list(store.rglob("large.bin"))
                assert installed and all(item.read_bytes() == payload for item in installed)
                pointer, = list(store.rglob("active.sdn"))
                before = pointer.read_bytes(), pointer.stat().st_mtime_ns
                body_requests = requests.count("/greeting.spk")
                _, repeat = install("exact", True)
                assert json.loads(repeat) == {"status": "already_active", "archive_sha256": fixture.digest(archive)}
                assert (pointer.read_bytes(), pointer.stat().st_mtime_ns) == before
                assert requests.count("/greeting.spk") == body_requests
                for mode in ("short", "oversized", "wrong"):
                    body_requests = requests.count("/greeting.spk")
                    failed_store, _ = install(mode, False)
                    assert requests.count("/greeting.spk") == body_requests + 1, mode
                    assert not list(failed_store.rglob("active.sdn")), mode
                    assert (pointer.read_bytes(), pointer.stat().st_mtime_ns) == before
                if addressed_signature is not None:
                    mode = "bad-snapshot-signature"
                    offset = len(requests)
                    failed_store, _ = install(mode, False)
                    assert requests[offset:] == ["/snapshot.sdn", addressed_signature]
                    assert not list(failed_store.rglob("active.sdn"))
                print(f"PASS native signed HTTPS >3MiB install, exact payload, warm no-op and three body refusals; {root}")
            finally:
                server.shutdown()
                thread.join(timeout=10)


if __name__ == "__main__":
    main()
