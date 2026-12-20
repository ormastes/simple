#!/usr/bin/env python3
"""Retrieve the immutable Actions envelope for an approved Phase Ladder package."""

import argparse
import hashlib
import json
import re
import shutil
import stat
import subprocess
import sys
import tempfile
from pathlib import Path
from zipfile import BadZipFile, ZipFile

WORKFLOW_PATH = ".github/workflows/phase-ladder.yml"
JOB_NAME = "Retain private Linux x86_64 producer handoff"
TRUSTED_REFS = ("main", "release%2F1.0.0")
MANIFEST = "phase-ladder-handoff.sdn"
COMMIT = re.compile(r"[a-f0-9]{40}")
DIGEST = re.compile(r"sha256:[a-f0-9]{64}")


class Refused(ValueError):
    """The Actions handoff cannot be used as a producer."""


def require(condition, message):
    if not condition:
        raise Refused(message)


def gh_api(endpoint, *, paginated=False):
    command = ["gh", "api", endpoint]
    if paginated:
        command.extend(["--paginate", "--slurp"])
    return json.loads(subprocess.check_output(command))


def protected_workflow_revision(api, prefix, workflow_sha):
    for ref in TRUSTED_REFS:
        branch = api(f"{prefix}/branches/{ref}")
        if branch["protected"] is not True:
            continue
        tip = branch["commit"]["sha"]
        require(COMMIT.fullmatch(tip), "protected branch has no exact revision")
        comparison = api(f"{prefix}/compare/{workflow_sha}...{tip}")
        if comparison["status"] in ("identical", "ahead"):
            return
    raise Refused("producer workflow revision is outside the protected branches")


def discover(api, repository, run_id, attempt, workflow_sha):
    require(attempt == 1, "private producer bundles require the first ladder attempt")
    prefix = f"repos/{repository}"
    repository_info = api(prefix)
    repo_id = repository_info["id"]
    require(repository_info["full_name"].lower() == repository.lower(),
            "Actions repository identity mismatch")
    workflow = api(f"{prefix}/actions/workflows/phase-ladder.yml")
    require(workflow["path"] == WORKFLOW_PATH, "unexpected producer workflow path")
    run_path = f"{prefix}/actions/runs/{run_id}"
    attempt_path = f"{run_path}/attempts/{attempt}"
    run = api(attempt_path)
    require(
        run["id"] == run_id
        and run["run_attempt"] == attempt
        and run["workflow_id"] == workflow["id"]
        and run["path"] == WORKFLOW_PATH
        and run["event"] == "workflow_dispatch"
        and run["repository"]["id"] == repo_id
        and run["head_repository"]["id"] == repo_id
        and run["head_sha"] == workflow_sha
        and run["status"] == "completed"
        and run["conclusion"] in ("success", "failure"),
        "unexpected producer workflow run, revision, attempt or result",
    )
    protected_workflow_revision(api, prefix, workflow_sha)
    pages = api(f"{attempt_path}/jobs?per_page=100", paginated=True)
    jobs = [job for page in pages for job in page["jobs"] if job["name"] == JOB_NAME]
    require(
        len(jobs) == 1
        and jobs[0]["status"] == "completed"
        and jobs[0]["conclusion"] == "success"
        and jobs[0]["run_id"] == run_id
        and jobs[0]["run_attempt"] == attempt
        and jobs[0]["head_sha"] == workflow_sha,
        "producer handoff job did not succeed on the selected attempt",
    )
    run_number = run["run_number"]
    require(type(run_number) is int and run_number > 0, "malformed producer run number")
    artifact_name = f"phase-ladder-handoff-linux-x86_64-{run_id}-{run_number}-attempt-{attempt}"
    pages = api(f"{run_path}/artifacts?per_page=100", paginated=True)
    artifacts = [
        artifact for page in pages for artifact in page["artifacts"]
        if artifact["name"] == artifact_name
    ]
    require(len(artifacts) == 1, "missing or duplicate producer handoff artifact")
    artifact_id = artifacts[0]["id"]
    require(type(artifact_id) is int and artifact_id > 0, "invalid artifact id")
    artifact_path = f"{prefix}/actions/artifacts/{artifact_id}"
    artifact = api(artifact_path)
    owner = artifact["workflow_run"]
    require(
        artifact["id"] == artifact_id
        and artifact["name"] == artifact_name
        and artifact["expired"] is False
        and DIGEST.fullmatch(artifact["digest"])
        and owner["id"] == run_id
        and owner["repository_id"] == repo_id
        and owner["head_repository_id"] == repo_id
        and owner["head_sha"] == workflow_sha,
        "producer artifact metadata does not bind the selected run",
    )
    return artifact_path, artifact["digest"].removeprefix("sha256:"), run_number


def sha256(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def unpack(archive, expected_digest, package, destination):
    require(sha256(archive) == expected_digest, "Actions artifact SHA-256 mismatch")
    expected = {MANIFEST, package, f"{package}.sha256"}
    with ZipFile(archive) as zipped:
        members = zipped.infolist()
        require(
            len(members) == len(expected)
            and {member.filename for member in members} == expected,
            "producer archive contains missing, unknown or duplicate members",
        )
        for member in members:
            mode = (member.external_attr >> 16) & 0xFFFF
            require(
                not member.is_dir()
                and stat.S_IFMT(mode) in (0, stat.S_IFREG)
                and member.file_size > 0,
                "producer archive member is not a nonempty regular file",
            )
        for member in members:
            with zipped.open(member) as source, (destination / member.filename).open("xb") as output:
                shutil.copyfileobj(source, output)


def positive(value):
    number = int(value)
    if number <= 0:
        raise argparse.ArgumentTypeError("expected a positive integer")
    return number


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", required=True)
    parser.add_argument("--run", type=positive, required=True)
    parser.add_argument("--attempt", type=positive, required=True)
    parser.add_argument("--workflow-sha", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    try:
        require(re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", args.repository),
                "expected a repository in owner/name form")
        require(COMMIT.fullmatch(args.workflow_sha), "expected an exact workflow revision")
        require(not args.output.exists() and not args.output.is_symlink(),
                "producer output path already exists")
        artifact_path, digest, run_number = discover(
            gh_api, args.repository, args.run, args.attempt, args.workflow_sha
        )
        package = f"simple-bootstrap-0.0.0-actions.{args.run}.{args.attempt}-linux-x86_64.spk"
        with tempfile.TemporaryDirectory(prefix=".actions-producer-", dir=args.output.parent) as temp:
            directory = Path(temp)
            archive = directory / "producer.zip"
            payload = directory / "payload"
            payload.mkdir()
            with archive.open("xb") as output:
                subprocess.run(["gh", "api", f"{artifact_path}/zip"], stdout=output, check=True)
            unpack(archive, digest, package, payload)
            payload.rename(args.output)
        print(f"run_number={run_number}")
        print(f"artifact_sha256={digest}")
    except (Refused, KeyError, TypeError, json.JSONDecodeError, BadZipFile,
            OSError, subprocess.SubprocessError) as error:
        parser.exit(2, f"Actions producer handoff refused: {error}\n")


if __name__ == "__main__":
    main()
