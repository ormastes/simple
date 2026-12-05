"""Read-only native review CLI regression using a POSIX executable GH mock only.

Supply a prepared official greeting request and separately reviewed namespace.
Windows runs require an equivalent native mock provider; this driver refuses
unsupported script execution instead of calling the real GitHub CLI.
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
    args = parser.parse_args()
    if os.name == "nt":
        parser.error("POSIX executable mock required; no real GH or Windows shell fallback is permitted")
    binary = args.binary.resolve(strict=True)
    request, namespace = args.request.resolve(strict=True), args.namespace_path.resolve(strict=True)
    root = Path(tempfile.mkdtemp(prefix="pkg-review-mock-")).resolve()
    log = root / "calls.jsonl"
    mock = root / "gh-mock"
    mock.write_text("#!" + sys.executable + "\n" + '''import json, os, sys
from pathlib import Path
expected=["api","--hostname","github.com","--method","GET","repos/ormastes/simple-package-greeting"]
if sys.argv[1:] != expected: sys.exit(9)
with open(os.environ["REVIEW_MOCK_LOG"],"a") as out: out.write(json.dumps(sys.argv[1:])+"\\n")
print(json.dumps({"id":1477678732,"owner":{"id":9 if os.environ.get("REVIEW_MOCK_TRANSFER") else 2378857},"html_url":"https://github.com/ormastes/simple-package-greeting","visibility":"public"}))
''', encoding="utf-8")
    mock.chmod(0o700)
    before = request.read_bytes(), namespace.read_bytes()

    def run(source, success, transferred=False):
        env = dict(os.environ, REVIEW_MOCK_LOG=str(log))
        if transferred:
            env["REVIEW_MOCK_TRANSFER"] = "1"
        else:
            env.pop("REVIEW_MOCK_TRANSFER", None)
        child = subprocess.run([binary, "pkg", "review-submission", "--request=" + str(source),
            "--namespace=" + str(namespace), "--github-cli=" + str(mock), "--json"],
            cwd=root, env=env, capture_output=True, timeout=45)
        assert (child.returncode == 0) == success, (child.returncode, child.stdout, child.stderr)
        report = json.loads(child.stdout)
        if success:
            assert report["status"] == "review_inputs_valid"
            assert report["github_owner_id"] == 2378857
            assert report["github_repository_id"] == 1477678732
            assert report["publisher_authorship_verified"] is False
            assert report["evidence_needed"]
        else:
            assert report["status"] == "rejected"
        return report

    malformed = root / "bad.sdn"
    malformed.write_text("{schema: bad}", encoding="ascii")
    run(malformed, False)
    assert not log.exists(), "Unvalidated request must not reach provider"
    accepted = run(request, True)
    assert len(log.read_text().splitlines()) == 1
    run(request, False, transferred=True)
    assert len(log.read_text().splitlines()) == 2
    assert (request.read_bytes(), namespace.read_bytes()) == before
    print(f"PASS mocked read-only provider, before-GET refusal, owner-transfer refusal and no input mutation; request={accepted['request_id']}; {root}")


if __name__ == "__main__":
    main()
