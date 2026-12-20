#!/usr/bin/env python3
"""Verify the retained Caret SSpec before a qualified interpreter run."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess


SPEC = "caret_rv32_wave_spec.spl"


def regular_file(path):
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"expected a regular retained file: {path}")
    return path.read_bytes()


def verify(checkout, output, receipt_sha256):
    if not re.fullmatch(r"[0-9a-f]{64}", receipt_sha256):
        raise ValueError("expected the independently retained receipt SHA-256")
    receipt = regular_file(output / "receipt.sdn")
    if hashlib.sha256(receipt).hexdigest() != receipt_sha256:
        raise ValueError("waveform receipt SHA-256 mismatch")
    lines = receipt.decode("utf-8").splitlines()
    if lines[:1] != ['schema: "simple.language-reference-j08-wave-evidence/v2"']:
        raise ValueError("unsupported waveform receipt schema")
    revisions = [line for line in lines if line.startswith("checkout_head:")]
    if len(revisions) != 1 or not (match := re.fullmatch(r'checkout_head: "([0-9a-f]{40})"', revisions[0])):
        raise ValueError("expected one exact source revision in the waveform receipt")
    revision = match[1]
    env = {key: value for key, value in os.environ.items() if not key.upper().startswith("GIT_")}
    git = ["git", "--no-replace-objects", "-C", checkout]
    root = subprocess.check_output([*git, "rev-parse", "--show-toplevel"], text=True, env=env).strip()
    if Path(root).resolve() != checkout.resolve():
        raise ValueError("expected a checkout root")
    head = subprocess.check_output([*git, "rev-parse", "--verify", "HEAD"], text=True, env=env).strip()
    if head != revision:
        raise ValueError(f"checkout HEAD {head} differs from waveform source {revision}")
    if subprocess.check_output([*git, "status", "--porcelain=v1", "--untracked-files=no"], env=env):
        raise ValueError("tracked files in the candidate checkout are dirty")
    records = [line for line in lines if line.startswith(f'  {{ name: "{SPEC}"')]
    digest_pattern = rf'  {{ name: "{re.escape(SPEC)}", sha256: "([0-9a-f]{{64}})" }},?'
    if len(records) != 1 or not (match := re.fullmatch(digest_pattern, records[0])):
        raise ValueError("expected one Caret SSpec digest in the waveform receipt")
    actual = hashlib.sha256(regular_file(output / SPEC)).hexdigest()
    if actual != match[1]:
        raise ValueError("generated Caret SSpec SHA-256 mismatch")
    return revision, actual


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkout", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--receipt-sha256", required=True)
    args = parser.parse_args()
    try:
        revision, fixture = verify(args.checkout, args.output, args.receipt_sha256)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"FAIL Caret waveform SSpec preflight: {error}\n")
    print(f"PASS Caret waveform SSpec preflight source={revision} fixture_sha256={fixture}")


if __name__ == "__main__":
    main()
