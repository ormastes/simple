"""Native read-only release observation regression with exact GET-only mock.

Responses come from an owned fixture directory, not live GitHub. No API calls.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--request", type=Path, required=True)
    parser.add_argument("--namespace", dest="namespace_path", type=Path, required=True)
    parser.add_argument("--observations-dir", type=Path, required=True,
        help="repository.json, release.json, reference.json and optional tag-<SHA>.json")
    parser.add_argument("--approved-source-commit", required=True)
    parser.add_argument("--self-check", action="store_true", help="Mock GET routing only; no native client")
    parser.add_argument("--mock-launcher", type=Path, help="Windows test-only native executable built from review_mock_launcher_windows.c")
    args = parser.parse_args()
    if os.name == "nt" and not args.self_check and args.mock_launcher is None:
        parser.error("Windows native run requires --mock-launcher; no real GH or shell fallback")
    binary = args.binary.resolve(strict=True)
    request, namespace = args.request.resolve(strict=True), args.namespace_path.resolve(strict=True)
    source = args.observations_dir.resolve(strict=True)
    root = Path(tempfile.mkdtemp(prefix="pkg-remote-review-mock-")).resolve()
    repository = json.loads((source / "repository.json").read_bytes())
    release = json.loads((source / "release.json").read_bytes())
    resource = "repos/" + repository["html_url"].removeprefix("https://github.com/")
    routes = {resource: repository, resource + "/releases/tags/" + release["tag_name"]: release,
        resource + "/git/ref/tags/" + release["tag_name"]: json.loads((source / "reference.json").read_bytes())}
    for path in source.glob("tag-*.json"):
        sha = path.stem.removeprefix("tag-")
        assert len(sha) in (40, 64) and set(sha) <= set("0123456789abcdef")
        routes[resource + "/git/tags/" + sha] = json.loads(path.read_bytes())
    route_file, log = root / "routes.json", root / "calls.jsonl"
    route_file.write_text(json.dumps(routes), encoding="utf-8")
    mock = root / "gh-mock"
    mock.write_text("#!" + sys.executable + "\n" + '''import json, os, sys
from pathlib import Path
if len(sys.argv)!=7 or sys.argv[1:6]!=["api","--hostname","github.com","--method","GET"]: sys.exit(9)
routes=json.loads(Path(os.environ["REVIEW_ROUTES"]).read_text())
resource=sys.argv[6]
if resource not in routes: sys.exit(10)
with open(os.environ["REVIEW_CALL_LOG"],"a") as out: out.write(json.dumps(sys.argv[1:])+"\\n")
value=routes[resource]
mode=os.environ.get("REVIEW_REMOTE_FAILURE","")
if "/releases/tags/" in resource:
    if mode=="mutable": value["immutable"]=False
    if mode=="draft": value["draft"]=True
    if mode=="digest":
        for asset in value["assets"]: asset["digest"]="sha256:"+"0"*64
if "/git/ref/tags/" in resource and mode=="moved":
    value["object"]={"type":"commit","sha":"f"*40,"url":"https://api.github.com/"+resource.split("/git/")[0]+"/git/commits/"+"f"*40}
print(json.dumps(value))
''', encoding="utf-8")
    mock.chmod(0o700)
    provider = args.mock_launcher.resolve(strict=True) if args.mock_launcher else mock
    if args.mock_launcher is not None and os.name != "nt":
        parser.error("--mock-launcher selects the Windows-only test bridge")
    env = dict(os.environ, REVIEW_ROUTES=str(route_file), REVIEW_CALL_LOG=str(log),
        REVIEW_MOCK_PYTHON=str(Path(sys.executable).resolve()), REVIEW_MOCK_SCRIPT=str(mock))
    if args.self_check:
        prefix = [provider] if args.mock_launcher else [sys.executable, mock]
        got = subprocess.run([*prefix, "api", "--hostname", "github.com", "--method", "GET", resource],
            env=env, capture_output=True, check=True, timeout=5)
        assert json.loads(got.stdout) == repository
        refused = subprocess.run([*prefix, "api", "--hostname", "github.com", "--method", "POST", resource],
            env=env, capture_output=True, timeout=5)
        assert refused.returncode != 0
        print(f"FIXTURE ONLY: exact GET and mutation refusal passed; {root}")
        return
    before = request.read_bytes(), namespace.read_bytes()
    command = [binary, "pkg", "review-submission", "--request=" + str(request), "--namespace=" + str(namespace),
        "--github-cli=" + str(provider), "--approved-source-commit=" + args.approved_source_commit, "--json"]
    for mode in ("", "mutable", "draft", "digest", "moved"):
        previous_calls = len(log.read_text(encoding="utf-8").splitlines()) if log.exists() else 0
        child_env = dict(env, REVIEW_REMOTE_FAILURE=mode)
        child = subprocess.run(command, cwd=root, env=child_env, capture_output=True, timeout=180)
        (root / (mode or "accepted")).with_suffix(".log").write_bytes(child.stdout + child.stderr)
        assert (child.returncode == 0) == (mode == ""), (mode, child.returncode, child.stdout, child.stderr)
        report = json.loads(child.stdout)
        if mode == "":
            assert report["status"] == "review_inputs_valid" and report["remote_metadata_matched"] is True
            assert report["github_owner_id"] == repository["owner"]["id"]
            assert report["github_repository_id"] == repository["id"]
            assert report["release_id"] == release["id"] and report["asset_id"] > 0
            assert report["publisher_authorship_verified"] is False
            assert "downloaded_archive_and_sidecar_exact_bytes" in report["evidence_needed"]
            calls = [json.loads(line)[-1] for line in log.read_text(encoding="utf-8").splitlines()[previous_calls:]]
            assert calls[:3] == [resource, resource + "/releases/tags/" + release["tag_name"],
                                resource + "/git/ref/tags/" + release["tag_name"]]
            assert calls.count(resource) == 1
    assert (request.read_bytes(), namespace.read_bytes()) == before
    print(f"PASS mocked release metadata matching and mutable/draft/digest/moved-tag refusal; {root}")


if __name__ == "__main__":
    main()
