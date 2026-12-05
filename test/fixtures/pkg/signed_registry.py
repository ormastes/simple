"""Independent signed registry fixture for the Simple CLI over TLS or local files."""

import argparse
import hashlib
import http.client
import json
import ssl
import subprocess
import tempfile
import threading
import time
from http.server import BaseHTTPRequestHandler, HTTPServer
from pathlib import Path

REGISTRY = "simple.fixture"
PACKAGE = "@ormastes/greeting"
VERSION = "1.0.0"
PUBLISHER = "fixture-greeting-publisher"


def sdn(value):
    if isinstance(value, str):
        return json.dumps(value, ensure_ascii=True)
    if isinstance(value, int):
        return str(value)
    if isinstance(value, list):
        return "[" + ", ".join(map(sdn, value)) + "]"
    return "{" + ", ".join(f"{sdn(key)}: {sdn(item)}" for key, item in sorted(value.items())) + "}"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def openssl(*args):
    return subprocess.run(["openssl", *map(str, args)], check=True, capture_output=True, timeout=20).stdout


def signature(root, role, message):
    key = root / (role + ".pem")
    source = root / (role + ".sdn")
    public = root / (role + ".pub")
    signed = root / (role + ".sig")
    source.write_bytes(message)
    openssl("genpkey", "-algorithm", "ED25519", "-out", key)
    openssl("pkey", "-in", key, "-pubout", "-out", public)
    der = openssl("pkey", "-pubin", "-in", public, "-outform", "DER")
    openssl("pkeyutl", "-sign", "-rawin", "-inkey", key, "-in", source, "-out", signed)
    openssl("pkeyutl", "-verify", "-rawin", "-pubin", "-inkey", public, "-in", source, "-sigfile", signed)
    prefix = bytes.fromhex("302a300506032b6570032100")
    if not der.startswith(prefix) or len(der) != len(prefix) + 32 or signed.stat().st_size != 64:
        raise ValueError("Unexpected OpenSSL Ed25519 key or signature format")
    return der[len(prefix):].hex(), signed.read_bytes()


def make_index(root, origin, archive, triple, *, deny_package=False, package_name=PACKAGE,
               package_version=VERSION, package_kind="library", release_sidecar=None):
    routes = {}
    archive_digest = digest(archive)
    package = dict(registry=REGISTRY, name=package_name, version=package_version, kind=package_kind)
    now = int(time.time())
    expires = now + 900

    def object_document(value):
        data = (sdn(value) + "\n").encode("ascii")
        return object_bytes(data)

    def object_bytes(data):
        key = digest(data)
        routes[f"/objects/sha256/{key}.sdn"] = ("application/sdn", data)
        return key, len(data), data

    if release_sidecar is None:
        entry = dict(sha256=archive_digest, length=len(archive), artifact={"role": "distribution"},
                     platform={"host": triple, "profile": "release"}, compatibility={"package_epoch": 3})
        sidecar, sidecar_size, _ = object_document(dict(schema="simple-registry-release/1", package=package,
                                                        dependencies=[], artifacts=[entry]))
    else:
        sidecar, sidecar_size, _ = object_bytes(release_sidecar)
    denials = [{"kind": "package", "subject": package_name, "reason": "fixture-quarantine"}] if deny_package else []
    policy, policy_size, _ = object_document(dict(schema="simple-registry-policy/1", registry=REGISTRY,
                                                   revision=1, expires_unix_seconds=expires, install_denials=denials))
    shard_id = digest(package_name.encode("ascii"))[:2]
    location = {"length": len(archive), "https": origin + "/greeting.spk"}
    release = dict(publisher_id=PUBLISHER, package=package, sha256=sidecar, length=sidecar_size,
                   locations={archive_digest: location})
    common = dict(registry=REGISTRY, generation=1, policy_revision=1,
                  issued_unix_seconds=now, expires_unix_seconds=expires)
    shard, _, shard_bytes = object_document(dict(common, schema="simple-registry-release-shard/1",
                                                  shard=shard_id, releases=[release]))
    shard_key, shard_signature = signature(root, "release-shard", shard_bytes)
    routes[f"/objects/sha256/{shard}.ed25519"] = ("application/octet-stream", shard_signature)
    snapshot = dict(common, schema="simple-registry-snapshot/1", shards={shard_id: shard},
                    policy={"sha256": policy, "length": policy_size})
    snapshot_bytes = (sdn(snapshot) + "\n").encode("ascii")
    snapshot_key, snapshot_signature = signature(root, "snapshot", snapshot_bytes)
    routes["/snapshot.sdn"] = ("application/sdn", snapshot_bytes)
    routes["/snapshot.ed25519"] = ("application/octet-stream", snapshot_signature)
    routes["/greeting.spk"] = ("application/octet-stream", archive)
    return routes, snapshot_key, shard_key


def write_binding(path, origin, host, snapshot_key, shard_key, *, snapshot_signature_route=None):
    binding = dict(schema="simple-registry-client-binding/1", protocol=1, registry=REGISTRY,
                   metadata={"endpoint": origin + "/", "connection_ipv4": host},
                   trust={"snapshot_ed25519": snapshot_key, "release_shard_ed25519": shard_key})
    if snapshot_signature_route is not None:
        binding["metadata"]["snapshot_signature_route"] = snapshot_signature_route
    path.write_bytes((sdn(binding) + "\n").encode("ascii"))


def export_offline(signing_root, output, archive, triple, *, deny_package=False, package_name=PACKAGE,
                   package_version=VERSION, package_kind="library", release_sidecar=None):
    origin = "https://registry.example.invalid"
    routes, snapshot_key, shard_key = make_index(
        signing_root, origin, archive, triple, deny_package=deny_package, package_name=package_name,
        package_version=package_version, package_kind=package_kind, release_sidecar=release_sidecar)
    output = output.resolve()
    output.mkdir()
    for route, (_, content) in routes.items():
        relative = route.removeprefix("/")
        if relative == "greeting.spk":
            relative = f"objects/sha256/{digest(content)}.spk"
        path = output / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(content)
    binding = output / "binding.sdn"
    write_binding(binding, origin, "127.0.0.1", snapshot_key, shard_key)
    print(json.dumps({"binding": str(binding), "snapshot_directory": str(output),
                      "archive_sha256": digest(archive)}))


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("archive", type=Path)
    args.add_argument("--target", required=True)
    mode = args.add_mutually_exclusive_group()
    mode.add_argument("--self-check", action="store_true")
    mode.add_argument("--offline-dir", type=Path, help="Export signed objects into a new local directory")
    args.add_argument("--deny-package", action="store_true", help="Sign fixture policy that denies the greeting package")
    options = args.parse_args()
    archive_limit = (16 if options.offline_dir is not None else 3) * 1024 * 1024
    with options.archive.open("rb") as source:
        archive = source.read(archive_limit + 1)
    if not 18 <= len(archive) <= archive_limit or archive[:2] != b"\x1f\x8b":
        raise SystemExit("Expected a bounded gzip distribution archive")

    with tempfile.TemporaryDirectory(prefix="simple-registry-fixture-") as directory:
        root = Path(directory)
        if options.offline_dir is not None:
            export_offline(root, options.offline_dir, archive, options.target, deny_package=options.deny_package)
            return

        class Handler(BaseHTTPRequestHandler):
            protocol_version = "HTTP/1.1"

            def do_GET(self):
                self.close_connection = True
                if self.path not in routes:
                    self.send_error(404)
                    return
                media, content = routes[self.path]
                self.send_response(200)
                self.send_header("Content-Type", media)
                self.send_header("Content-Length", str(len(content)))
                self.send_header("Connection", "close")
                self.end_headers()
                self.wfile.write(content)

        with HTTPServer(("127.0.0.1", 0), Handler) as server:
            host, port = server.server_address
            origin = f"https://{host}:{port}"
            routes, snapshot_key, shard_key = make_index(root, origin, archive, options.target, deny_package=options.deny_package)
            key, cert = root / "tls-key.pem", root / "tls-cert.pem"
            openssl("req", "-x509", "-newkey", "rsa:2048", "-nodes", "-days", "1", "-subj",
                    "/CN=127.0.0.1", "-addext", "subjectAltName=IP:127.0.0.1", "-keyout", key, "-out", cert)
            security = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
            security.load_cert_chain(cert, key)
            server.socket = security.wrap_socket(server.socket, server_side=True)
            binding_path = root / "binding.sdn"
            write_binding(binding_path, origin, host, snapshot_key, shard_key)
            print(json.dumps({"binding": str(binding_path), "tls_ca": str(cert), "origin": origin}), flush=True)
            if options.self_check:
                check_tls(server, cert, routes)
            else:
                try:
                    server.serve_forever()
                except KeyboardInterrupt:
                    pass


def check_tls(server, cert, routes):
    thread = threading.Thread(target=server.serve_forever)
    thread.start()
    try:
        host, port = server.server_address
        security = ssl.create_default_context(cafile=str(cert))
        for path, (media, content) in routes.items():
            connection = http.client.HTTPSConnection(host, port, context=security, timeout=4)
            try:
                connection.request("GET", path, headers={"Connection": "close"})
                response = connection.getresponse()
                if (response.status, response.getheader("Content-Type"), response.read()) != (200, media, content):
                    raise ValueError("Loopback HTTPS returned bytes different from the signed fixture")
            finally:
                connection.close()
    finally:
        server.shutdown()
        thread.join()
    print(f"PASS verified exact bytes and media for {len(routes)} signed fixture routes")


if __name__ == "__main__":
    main()
