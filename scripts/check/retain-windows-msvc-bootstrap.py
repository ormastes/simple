#!/usr/bin/env python3
"""Retain declared bootstrap diagnostics as ordinary workspace bytes, never admission."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys

REPARSE = getattr(stat, "FILE_ATTRIBUTE_REPARSE_POINT", 0x400)
TARGET = "x86_64-pc-windows-msvc"


def under(path, root):
    return path == root or root in path.parents


def ordinary(path):
    info = path.lstat()
    if stat.S_ISLNK(info.st_mode) or getattr(info, "st_file_attributes", 0) & REPARSE:
        raise ValueError("reparse output: " + str(path))
    return info


def output_parent(path, workspace):
    """Check every existing output ancestor again before each publication."""
    path = path.absolute()
    if not under(path, workspace):
        raise ValueError("output outside workspace")
    ordinary(workspace)
    current = workspace
    for part in path.relative_to(workspace).parts:
        current /= part
        ordinary(current)
    if not under(path.resolve(strict=True), workspace):
        raise ValueError("output physical escape")


def write_sdn(path, fields, workspace):
    output_parent(path.parent, workspace)
    with path.open("x", encoding="utf-8", newline="\n") as stream:
        for key, value in fields.items():
            stream.write(key + ": " + json.dumps(value, ensure_ascii=True) + "\n")
    ordinary(path)
    output_parent(path.parent, workspace)


def read_sdn(path):
    result = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        key, value = line.split(": ", 1)
        if key in result:
            raise ValueError("duplicate descriptor key")
        result[key] = json.loads(value)
    return result


def describe(args):
    workspace = Path(args.workspace).absolute()
    output_parent(workspace, workspace)
    projection = {}
    for line in Path(args.projection).read_text().splitlines():
        key, value = line.split("=", 1)
        if key in projection or not value:
            raise ValueError("invalid canonical projection")
        projection[key] = value
    # Native Python needs native paths; controller supplies cygpath-normalized fields.
    fields = {"schema": "msvc-retention-roots-v1", "source": args.source,
              "target": TARGET, "scope": args.scope, **projection}
    if args.scope == "workspace-cargo-only":
        fields["cargo_target_root"] = fields.pop("CARGO_TARGET_DIR")
        fields.pop("CARGO_HOME")
    else:
        fields["matrix_root"] = str(Path(fields["build_root"]) / "stage2-compiler-tests" / TARGET)
        fields["matrix_log"] = str(Path(fields["build_root"]) / "logs" / TARGET / "stage2-compiler-tests.log")
    write_sdn(Path(args.out), fields, workspace)


class Collector:
    def __init__(self, workspace, descriptor, mode, max_files=200000, max_bytes=32 * 1024**3,
                 max_entries=200000, max_depth=64):
        self.workspace = workspace.absolute()
        output_parent(self.workspace, self.workspace)
        self.owner = self.workspace / ".msvc-retention"
        if not self.owner.exists():
            self.owner.mkdir()
        output_parent(self.owner, self.workspace)
        self.destination = self.owner / mode
        self.destination.mkdir()  # Exclusive: never replace an earlier evidence run.
        output_parent(self.destination, self.workspace)
        self.fields = {"schema": "msvc-bootstrap-retention-v1", "role": "diagnostic-not-admission",
                       "mode": mode, "status": "PARTIAL", "source": descriptor["source"]}
        self.counts = dict(files=0, attempts=0, visited=0, bytes=0, links=0, cas=0, missing=0, errors=0, omissions=0)
        self.rows = 0
        self.max_files, self.max_bytes = max_files, max_bytes
        self.max_entries, self.max_depth = max_entries, max_depth
        self.max_records = 3 * max_entries + max_depth + 32
        self.fields.update({"limit.visited_entries": max_entries, "limit.depth": max_depth, "limit.manifest_rows": self.max_records})
        self.allowed = [Path(descriptor[key]).resolve() for key in
                        ("build_root", "evidence_root", "bootstrap_cache_root", "native_cache_root", "cargo_target_root") if key in descriptor]
        if "pinned_root" in descriptor:
            self.allowed += [(Path(descriptor["pinned_root"]) / "build" / "phase_snapshots").resolve()]
        for name in ("msvc-producer-controller", "msvc-producer", "msvc-producer-hello-cache"):
            self.allowed.append((self.workspace / "build" / name).resolve())
        for root in self.allowed:
            if under(self.owner.resolve(), root) or under(root, self.owner.resolve()):
                raise ValueError("retention/source self enumeration")

    def record(self, **values):
        if self.rows >= self.max_records:
            self.counts["omissions"] += 1
            self.fields["manifest_rows_omitted"] = True
            return
        prefix = "entry.%06d." % self.rows
        self.rows += 1
        self.fields.update({prefix + key: value for key, value in values.items()})

    def copy(self, source, relative, ancestry=(), file_limit=None, *, skip_paths=(), file_only=False, tail=False):
        written = 0
        digest = None
        dest = None
        try:
            if self.counts["visited"] >= self.max_entries or len(ancestry) > self.max_depth:
                self.counts["omissions"] += 1
                self.record(state="BOUND_OMISSION", logical=str(source), reason="visited-entry budget" if self.counts["visited"] >= self.max_entries else "depth budget")
                return
            self.counts["visited"] += 1
            before = source.lstat()
            resolved = source.resolve(strict=True)
            if not any(under(resolved, root) for root in self.allowed):
                raise ValueError("source outside declared roots")
            if under(resolved, self.owner.resolve()):
                raise ValueError("self enumeration")
            linked = stat.S_ISLNK(before.st_mode) or bool(getattr(before, "st_file_attributes", 0) & REPARSE)
            if linked:
                self.counts["links"] += 1
                self.record(state="LINK", logical=str(source), resolved=str(resolved), path=str(relative))
            resolved_info = resolved.stat()
            identity = (resolved_info.st_dev, resolved_info.st_ino)
            if resolved.is_dir():
                if file_only:
                    raise ValueError("expected a diagnostic file")
                if identity in ancestry:
                    raise ValueError("directory cycle")
                # Do not materialize/sort an entire directory: empty directories
                # and failed entries consume the same finite traversal budget.
                with os.scandir(resolved) as children:
                    if len(ancestry) >= self.max_depth:
                        # One lookahead distinguishes empty from omitted; never
                        # enumerate the breadth beyond the depth boundary.
                        if next(children, None) is not None:
                            self.counts["omissions"] += 1
                            self.record(state="BOUND_OMISSION", logical=str(source), reason="depth budget")
                    else:
                        for child in children:
                            child_relative = relative / child.name
                            if child_relative in skip_paths:
                                continue
                            if self.counts["visited"] >= self.max_entries:
                                self.counts["omissions"] += 1
                                self.record(state="BOUND_OMISSION", logical=str(source), reason="visited-entry budget; remaining directory entries unvisited")
                                break
                            self.copy(source / child.name, child_relative, (*ancestry, identity), file_limit,
                                      skip_paths=skip_paths)
                after_directory = source.resolve(strict=True).stat()
                if source.resolve(strict=True) != resolved or resolved_info.st_mtime_ns != after_directory.st_mtime_ns or (identity != (after_directory.st_dev, after_directory.st_ino)):
                    raise ValueError("directory changed during enumeration")
                return
            info = resolved.stat()
            if not stat.S_ISREG(info.st_mode):
                raise ValueError("special source")
            if file_limit is not None and source.suffix.lower() in (".sdn", ".env", ".state"):
                file_limit = min(file_limit, 8 * 1024**2)
            limit = min(info.st_size, file_limit) if file_limit is not None else info.st_size
            if self.counts["attempts"] >= self.max_files or self.counts["bytes"] + limit > self.max_bytes:
                self.counts["omissions"] += 1
                self.record(state="BOUND_OMISSION", logical=str(source), bytes=info.st_size)
                return
            dest = self.destination / relative
            parent = self.destination
            for component in relative.parent.parts:
                parent /= component
                if not parent.exists():
                    parent.mkdir()
                output_parent(parent, self.workspace)
            output_parent(dest.parent, self.workspace)
            digest = hashlib.sha256()
            with resolved.open("rb") as src, dest.open("xb") as out:
                opened = os.fstat(src.fileno())
                if not stat.S_ISREG(opened.st_mode) or (opened.st_dev, opened.st_ino, opened.st_size, opened.st_mtime_ns) != (info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns):
                    raise ValueError("opened source identity changed")
                self.counts["attempts"] += 1
                remaining = limit
                if tail and limit < info.st_size:
                    # A failing task's cause is at the end of a log: keep the tail.
                    src.seek(info.st_size - limit)
                while remaining:
                    data = src.read(min(1024 * 1024, remaining))
                    if not data:
                        raise ValueError("short source read")
                    count = out.write(data)
                    written += count
                    self.counts["bytes"] += count
                    digest.update(data[:count])
                    if count != len(data):
                        raise ValueError("short destination write")
                    remaining -= len(data)
            output_parent(dest.parent, self.workspace)
            ordinary(dest)
            after = source.resolve(strict=True).stat()
            if source.resolve(strict=True) != resolved or (info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns) != (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns):
                raise ValueError("source changed during copy")
            sha = digest.hexdigest()
            cas = len(resolved.name) == 62 and len(resolved.parent.name) == 2 and resolved.parent.parent.name == "sha256"
            if cas and limit == info.st_size:
                if sha != resolved.parent.name + resolved.name:
                    raise ValueError("CAS digest mismatch")
                self.counts["cas"] += 1
            self.counts["files"] += 1
            if limit != info.st_size:
                self.counts["omissions"] += 1
            self.record(state="RETAINED" if limit == info.st_size else "TRUNCATED", logical=str(source), resolved=str(resolved), path=relative.as_posix(), bytes=limit, source_bytes=info.st_size, window="tail" if tail and limit != info.st_size else "head", sha256=sha, hardlinks=info.st_nlink)
            return limit == info.st_size
        except FileNotFoundError:
            self.counts["missing"] += 1
            self.record(state="MISSING", logical=str(source), staged_path=str(relative) if dest else "", staged_bytes=written, staged_sha256=digest.hexdigest() if digest else "")
        except (OSError, ValueError) as error:
            self.counts["errors"] += 1
            self.record(state="ERROR", logical=str(source), error=str(error), staged_path=str(relative) if dest else "", staged_bytes=written, staged_sha256=digest.hexdigest() if digest else "")

    def finish(self):
        self.fields.update({"count." + key: value for key, value in self.counts.items()})
        self.fields["status"] = "PARTIAL" if any(self.counts[key] for key in ("missing", "errors", "omissions")) else "COMPLETE"
        write_sdn(self.destination / "retention.sdn", self.fields, self.workspace)
        # Upload-artifact must never be allowed to traverse an output link, even
        # when a copy error has left useful partial evidence elsewhere.
        # os.walk otherwise skips unreadable subtrees, allowing collect() to
        # signal safe=true without checking every staged directory.
        def fail_scan(error):
            raise error

        for directory, children, files in os.walk(self.destination, followlinks=False, onerror=fail_scan):
            output_parent(Path(directory), self.workspace)
            for name in children + files:
                path = Path(directory) / name
                info = ordinary(path)
                if not under(path.resolve(strict=True), self.destination.resolve(strict=True)):
                    raise ValueError("staged payload escape")
                if stat.S_ISDIR(info.st_mode):
                    continue
                if not stat.S_ISREG(info.st_mode):
                    raise ValueError("non-regular staged file: " + str(path))
                # A readable directory can contain files denied by a Windows ACL.
                # Probe access before authorizing upload without rehashing the tree.
                with path.open("rb") as staged:
                    staged.read(1)

    def selected_cargo(self, target):
        """Stream selection too: unmatched Cargo entries also consume budget."""
        matched = False
        try:
            resolved = target.resolve(strict=True)
            if not any(under(resolved, root) for root in self.allowed):
                raise ValueError("Cargo selection outside declared roots")
            with os.scandir(resolved) as entries:
                for entry in entries:
                    if self.counts["visited"] >= self.max_entries:
                        self.counts["omissions"] += 1
                        self.record(state="BOUND_OMISSION", logical=str(target), reason="visited-entry budget during Cargo selection")
                        break
                    self.counts["visited"] += 1
                    if Path(entry.name).suffix.lower() in (".exe", ".lib", ".sha256"):
                        matched = True
                        self.copy(target / entry.name, Path("cargo") / entry.name)
        except FileNotFoundError:
            pass  # Emit the same explicit selected-output absence below.
        except (OSError, ValueError) as error:
            self.counts["errors"] += 1
            self.record(state="ERROR", logical=str(target), error=str(error))
        if not matched:
            self.counts["missing"] += 1
            self.record(state="MISSING", logical=str(target), reason="no selected Cargo exe/lib/sha256 outputs")


def collect(args):
    descriptor = Path(args.descriptor)
    if not descriptor.exists() and args.fallback_descriptor:
        descriptor = Path(args.fallback_descriptor)
    desc = read_sdn(descriptor)
    if desc.get("schema") != "msvc-retention-roots-v1" or desc.get("source") != args.source or desc.get("target") != TARGET:
        raise ValueError("descriptor identity mismatch")
    early = desc.get("scope") == "workspace-cargo-only"
    pinned = Path(desc["pinned_root"]) if not early else None
    if pinned and (pinned / ".bootstrap-pinned-sha").read_text().strip() != args.source:
        raise ValueError("pin marker mismatch")
    head = subprocess.check_output(["git", "-C", str(pinned or args.workspace), "rev-parse", "HEAD"], text=True).strip()
    if head != args.source:
        raise ValueError("pin HEAD mismatch")
    critical = args.mode == "critical"
    collector = Collector(Path(args.workspace), desc, args.mode,
                          max_bytes=256 * 1024**2 if critical else 32 * 1024**3)
    controller = Path(args.workspace) / "build" / "msvc-producer-controller"
    priority = []
    stage2_fallback = None
    if not early:
        priority = [(controller / name, Path("controller") / name)
                    for name in ("retention-roots.sdn", "projection.env")]
    file_limit = 64 * 1024**2 if critical else None
    if critical and not early:
        # Copy bounded individual diagnostics before a recursive matrix walk
        # can consume the entire entry or byte budget.
        diagnostics = [(Path(desc["matrix_log"]), Path("stage2-compiler-tests.log")),
                 (Path(desc["build_root"]) / "bootstrap-progress.state", Path("bootstrap-progress.state")),
                 (Path(desc["build_root"]) / "bootstrap-build-progress.events", Path("bootstrap-build-progress.events"))]
        for source, relative in diagnostics:
            collector.copy(source, relative, file_limit=file_limit, file_only=True, tail=True)
        matrix = Path(desc["matrix_root"])
        summary = Path("verification") / "summary.env"
        priority.append((matrix / summary, Path("matrix") / summary))
        # Successful runs have no rejection receipt.
        rejection = matrix / "rejection.env"
        if os.path.lexists(rejection):
            priority.append((rejection, Path("matrix") / rejection.name))
        roots = [(matrix, Path("matrix"))]
    elif not critical and not early:
        build = Path(desc["build_root"])
        admitted = Path("stage3") / TARGET / "stage2-admitted"
        candidate = admitted / "simple.exe"
        raw = Path("stage2") / TARGET / "simple.exe"
        if os.path.lexists(build / candidate):
            stage2_fallback = (build / raw, Path("build_root") / raw)
        else:
            candidate = raw
        priority.append((build / candidate, Path("build_root") / candidate))
        # The producer passes the planner receipt to the Stage 3 resume.
        # Both receipts are optional when the build stopped before admission.
        for receipt in (admitted / "admission.env", Path("windows-stage3-planner-admission-v2.env")):
            if os.path.lexists(build / receipt):
                priority.append((build / receipt, Path("build_root") / receipt))
        roots = [(build, Path("build_root")), (Path(desc["evidence_root"]), Path("evidence_root"))]
        roots += [(pinned / "build" / "phase_snapshots", Path("phase_snapshots"))]
    else:
        roots = []
        collector.counts["missing"] += 1
        collector.record(state="UNAVAILABLE", reason="canonical pin/storage prepare descriptor was not published; workspace Cargo scope only")
    # Reserve the shared budget for explicit evidence before walking trees.
    # Exclude only those staged paths from recursion, including nested files.
    priority_paths = {relative for _, relative in priority}
    for source, relative in priority:
        retained = collector.copy(source, relative, file_limit=file_limit, file_only=True)
        if stage2_fallback is not None and relative == Path("build_root") / admitted / "simple.exe" and not retained:
            fallback_source, fallback_relative = stage2_fallback
            collector.copy(fallback_source, fallback_relative, file_limit=file_limit, file_only=True)
            priority_paths.add(fallback_relative)
    roots += [(controller, Path("controller"))]
    if not critical:
        if not early:
            roots += [(Path(args.workspace) / "build" / name, Path(name)) for name in ("msvc-producer", "msvc-producer-hello-cache")]
    for source, relative in roots:
        collector.copy(source, relative, file_limit=file_limit,
                       skip_paths=priority_paths)
    if not critical:
        collector.selected_cargo(Path(desc["cargo_target_root"]) / TARGET / "bootstrap")
    collector.finish()
    if args.github_output:
        with Path(args.github_output).open("a", encoding="utf-8") as stream:
            stream.write("safe=true\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    descriptor = sub.add_parser("describe")
    descriptor.add_argument("--projection", required=True)
    descriptor.add_argument("--out", required=True)
    descriptor.add_argument("--scope", choices=("canonical-pin", "workspace-cargo-only"), default="canonical-pin")
    for child in (descriptor,):
        child.add_argument("--workspace", required=True)
        child.add_argument("--source", required=True)
    capture = sub.add_parser("collect")
    capture.add_argument("--descriptor", required=True)
    capture.add_argument("--fallback-descriptor")
    capture.add_argument("--workspace", required=True)
    capture.add_argument("--source", required=True)
    capture.add_argument("--mode", choices=("critical", "payload"), required=True)
    capture.add_argument("--github-output")
    args = parser.parse_args()
    try:
        describe(args) if args.command == "describe" else collect(args)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        print("retention error: " + str(error), file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
