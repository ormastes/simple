#!/usr/bin/env python3
"""Fixture-only acceptance for the actual compiled Simple COFF capsule writer.

No production dispatcher/admission, Rust archive surrogate, or seed execution.
Every positive path compiles real objects, runs the supplied Simple probe,
inspects its output, links a PE consumer and executes that consumer.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import os
from pathlib import Path
import re
import signal
import struct
import subprocess
import sys
import time


class CheckFailure(RuntimeError):
    pass


def require(condition: bool, reason: str) -> None:
    if not condition:
        raise CheckFailure(reason)


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def quote(value: str) -> str:
    return '"' + value.replace("\\", "\\\\").replace('"', '\\"').replace("\r", "\\r").replace("\n", "\\n").replace("\t", "\\t") + '"'


def scalar(value: object) -> str:
    if value is None:
        return "null"
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, (int, float)):
        return str(value)
    return quote(str(value))


def sdn(value: object, indent: int = 0) -> str:
    pad = " " * indent
    lines: list[str] = []
    if isinstance(value, dict):
        for key, item in value.items():
            require(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", key) is not None, "invalid evidence key")
            if isinstance(item, (dict, list)) and item:
                lines.append(f"{pad}{key}:")
                lines.append(sdn(item, indent + 2))
            else:
                atom = "[]" if isinstance(item, list) else "{}" if isinstance(item, dict) else scalar(item)
                lines.append(f"{pad}{key}: {atom}")
    elif isinstance(value, list):
        for item in value:
            if isinstance(item, (dict, list)):
                lines.append(pad + "-")
                lines.append(sdn(item, indent + 2))
            else:
                lines.append(pad + "- " + scalar(item))
    return "\n".join(lines)


def stop_owned_child(process: subprocess.Popen, record: dict) -> None:
    errors = []
    try:
        if os.name == "nt":
            argv = ["taskkill", "/PID", str(process.pid), "/T", "/F"]
            record["tree_cleanup_argv"] = argv
            result = subprocess.run(argv, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=10, check=False)
            record["tree_cleanup_exit_code"] = result.returncode
            if result.returncode != 0:
                errors.append(f"taskkill exited {result.returncode}")
        else:
            os.killpg(process.pid, signal.SIGKILL)
    except (OSError, subprocess.TimeoutExpired) as error:
        errors.append("tree cleanup: " + str(error))
    finally:
        # A failed/timed-out tree operation must never skip direct-child reap.
        try:
            try:
                if process.poll() is None:
                    process.kill()
            finally:
                process.wait(timeout=10)
        except (OSError, subprocess.TimeoutExpired) as error:
            errors.append("direct child cleanup: " + str(error))
        record["exit_code"] = process.poll()
        record["cleanup_failed"] = bool(errors)
        record["cleanup_errors"] = errors
    require(not errors, "owned process cleanup failed: " + "; ".join(errors))


def controlled_rejection(result: dict, output: Path, cause: str) -> None:
    require(result["exit_code"] == 1, "negative fixture did not return documented controlled-rejection exit 1")
    require(not result.get("timed_out") and not result.get("output_limit") and not result.get("cleanup_failed"), "negative fixture terminated abnormally")
    stdout = Path(result["stdout"]).read_text(encoding="utf-8", errors="replace")
    stderr = Path(result["stderr"]).read_text(encoding="utf-8", errors="replace")
    require(any(line.startswith("error: ") and cause in line for line in stdout.splitlines()), "negative fixture lacks cause-specific writer diagnostic")
    abnormal = ("access violation", "0xc0000005", "segmentation fault", "stack overflow", "unhandled exception", "panicked at")
    require(not any(marker in (stdout + stderr).lower() for marker in abnormal), "negative fixture contains crash diagnostic")
    require(not output.exists(), "controlled rejection published an output object")


class Runner:
    def __init__(self, root: Path, timeout: int):
        self.root = root
        self.timeout = timeout
        self.records: list[dict] = []

    def run(self, label: str, argv: list[str], *, allow_failure: bool = False) -> dict:
        index = len(self.records)
        stem = f"{index:03d}-{label}"
        stdout = self.root / (stem + ".stdout.txt")
        stderr = self.root / (stem + ".stderr.txt")
        started = time.monotonic()
        timed_out = False
        output_limit = False
        record = {"label": label, "argv": argv, "cwd": str(self.root),
                  "stdout": str(stdout), "stderr": str(stderr), "exit_code": None}
        self.records.append(record)
        options = {"creationflags": subprocess.CREATE_NEW_PROCESS_GROUP} if os.name == "nt" else {"start_new_session": True}
        with stdout.open("xb") as out, stderr.open("xb") as err:
            try:
                process = subprocess.Popen(argv, cwd=self.root, stdin=subprocess.DEVNULL, stdout=out, stderr=err, **options)
            except OSError as error:
                record["spawn_error"] = str(error)
                record["elapsed_ms"] = round((time.monotonic() - started) * 1000)
                raise
            while process.poll() is None:
                timed_out = time.monotonic() - started > self.timeout
                output_limit = stdout.stat().st_size + stderr.stat().st_size > 8 * 1024 * 1024
                if timed_out or output_limit:
                    record.update({"timed_out": timed_out, "output_limit": output_limit})
                    try:
                        stop_owned_child(process, record)
                    finally:
                        record["elapsed_ms"] = round((time.monotonic() - started) * 1000)
                    break
                time.sleep(0.05)
            code = process.wait(timeout=10)
        record.update({
            "label": label, "argv": argv, "cwd": str(self.root), "exit_code": code,
            "elapsed_ms": round((time.monotonic() - started) * 1000),
            "timed_out": timed_out, "output_limit": output_limit,
            "stdout": str(stdout), "stdout_sha256": sha256(stdout),
            "stderr": str(stderr), "stderr_sha256": sha256(stderr),
        })
        require(not timed_out and not output_limit, f"{label}: timeout/output limit")
        require(allow_failure or code == 0, f"{label}: command failed with exit {code}; see {stderr}")
        return record


def coff(path: Path) -> dict:
    data = path.read_bytes()
    require(len(data) >= 20 and data[:2] == b"\x64\x86", f"{path.name}: not classic AMD64 COFF")
    machine, count, timestamp, sym_at, sym_count, optional, characteristics = struct.unpack_from("<HHIIIHH", data)
    require(optional == 0 and 20 + count * 40 <= len(data), "COFF optional header/section bounds")
    end = sym_at + sym_count * 18
    require(sym_count > 0 and sym_at >= 20 + count * 40 and end + 4 <= len(data), "COFF symbol bounds")
    string_size = struct.unpack_from("<I", data, end)[0]
    require(string_size >= 4 and end + string_size <= len(data), "COFF string bounds")
    strings = data[end:end + string_size]

    def string(offset: int) -> str:
        require(4 <= offset < len(strings), "COFF long name bounds")
        stop = strings.find(b"\0", offset)
        require(stop >= 0, "COFF unterminated string")
        return strings[offset:stop].decode("utf-8", "strict")

    def name(raw: bytes, section: bool = False) -> str:
        if section and raw.startswith(b"/"):
            number = raw[1:].split(b"\0", 1)[0]
            require(number.isdigit(), "COFF invalid decimal section name")
            return string(int(number))
        if not section and raw[:4] == b"\0" * 4:
            return string(struct.unpack_from("<I", raw, 4)[0])
        return raw.split(b"\0", 1)[0].decode("utf-8", "strict")

    symbols = []
    primary = {}
    slot = 0
    while slot < sym_count:
        offset = sym_at + slot * 18
        raw = data[offset:offset + 18]
        value, section, symbol_type, storage, auxiliary = struct.unpack_from("<IhHBB", raw, 8)
        require(slot + auxiliary < sym_count, "COFF auxiliary bounds")
        symbol = {"name": name(raw[:8]), "slot": slot, "offset": offset, "value": value,
                  "section": section, "type": symbol_type, "storage": storage, "auxiliary": auxiliary}
        primary[slot] = symbol
        symbols.append(symbol)
        slot += 1 + auxiliary
    sections = []
    for index in range(count):
        offset = 20 + index * 40
        raw = data[offset:offset + 40]
        size, pointer, reloc_at, line_at, reloc_count, line_count, flags = struct.unpack_from("<IIIIHHI", raw, 16)
        require(not (flags & 0x1000000), "fixture unexpectedly requires relocation overflow")
        require(pointer == 0 or pointer + size <= len(data), "COFF section data bounds")
        require(not reloc_count or (reloc_at > 0 and reloc_at + reloc_count * 10 <= len(data)), "COFF relocation bounds")
        payload = data[pointer:pointer + size] if pointer else b""
        relocations = []
        for ri in range(reloc_count):
            at = reloc_at + ri * 10
            address, target, kind = struct.unpack_from("<IIH", data, at)
            require(target in primary, "COFF relocation targets an auxiliary/missing slot")
            width = 0 if kind == 0 else 8 if kind == 1 else 2 if kind == 10 else 1 if kind == 12 else 4
            require(address + width <= size, "COFF relocation outside section")
            addend = int.from_bytes(payload[address:address + width], "little") if payload else 0
            relocations.append({"address": address, "target": target, "kind": kind, "offset": at,
                                "name": primary[target]["name"], "addend": addend})
        sections.append({"name": name(raw[:8], True), "index": index + 1, "offset": offset,
                         "flags": flags, "size": size, "pointer": pointer, "data": payload,
                         "relocations": relocations})
    selection = {}
    for symbol in symbols:
        if symbol["storage"] == 3 and symbol["section"] > 0 and symbol["auxiliary"]:
            selection[symbol["section"]] = data[symbol["offset"] + 18 + 14]
    return {"data": data, "machine": machine, "symbols": symbols, "primary": primary,
            "sections": sections, "selection": selection, "symbol_count": sym_count}


def addrsig_names(object: dict) -> list[str]:
    result = []
    for section in object["sections"]:
        if section["name"] != ".llvm_addrsig":
            continue
        value = shift = 0
        for byte in section["data"]:
            require(shift < 35 and not (shift == 28 and byte & 0x70), "addrsig ULEB overflow")
            value |= (byte & 127) << shift
            if byte & 128:
                shift += 7
            else:
                require(value in object["primary"], "addrsig references auxiliary/missing symbol")
                result.append(object["primary"][value]["name"])
                value = shift = 0
        require(shift == 0, "addrsig truncated ULEB")
    return result


def summary(path: Path, object: dict) -> dict:
    return {"path": str(path), "sha256": sha256(path), "bytes": path.stat().st_size,
            "section_count": len(object["sections"]), "symbol_slots": object["symbol_count"],
            "addrsig_sections": sum(s["name"] == ".llvm_addrsig" for s in object["sections"]),
            "addrsig_entries": len(addrsig_names(object)),
            "embedded_bitcode_sections": sum(s["name"] == ".llvmbc" for s in object["sections"]),
            "comdat_sections": sum(bool(s["flags"] & 0x1000) for s in object["sections"]),
            "associative_children": sum(v == 5 for v in object["selection"].values()),
            "weak_symbols": sum(s["storage"] == 105 for s in object["symbols"])}


def inspect_capsule(inputs: list[dict], output: dict, public: set[str], *, base: bool, weak: bool) -> dict:
    defined = [s for s in output["symbols"] if s["section"] > 0 or s["section"] == -1]
    actual_public = {s["name"] for s in defined if s["storage"] == 2}
    require(actual_public == public, f"public definitions mismatch: actual {sorted(actual_public)} expected {sorted(public)}")
    require(sum(s["storage"] == 2 for s in defined) == len(public), "public definition has duplicate external records")
    private = {s["name"] for obj in inputs for s in obj["symbols"] if s["storage"] == 2 and (s["section"] > 0 or s["section"] == -1)} - public
    for name in private:
        matches = [s for s in defined if s["name"] == name]
        require(matches and all(s["storage"] == 3 for s in matches), f"private definition is not STATIC: {name}")
    require(not any(s["storage"] == 2 and s["section"] == 0 and s["name"] in private for s in output["symbols"]), "private name leaked as unresolved external")
    require(not any(s["name"] in (".llvmbc", ".llvmcmd", ".drectve") for s in output["sections"]), "embedded IR/directive privacy bypass retained")
    require(not any(s["flags"] & 0x1000 for s in output["sections"]), "completed COMDAT selection remains deferred")
    input_addends = [r for obj in inputs for s in obj["sections"] for r in s["relocations"] if r["kind"] == 1 and r["name"] == "capsule_private_data_with_long_name" and r["addend"] == 4]
    output_addends = [r for s in output["sections"] for r in s["relocations"] if r["kind"] == 1 and r["name"] == "capsule_private_data_with_long_name" and r["addend"] == 4]
    if base:
        require(bool(input_addends) and bool(output_addends), "actual ADDR64 data relocation addend 4 not preserved")
        locals = [s for s in defined if s["name"] == "duplicate_local"]
        require(len(locals) == 2 and all(s["storage"] == 3 for s in locals) and len({s["section"] for s in locals}) == 2, "duplicate object-local data symbols did not remain independent")
    if weak:
        require(any(s["storage"] == 105 for obj in inputs for s in obj["symbols"]), "weak fixture emitted no actual weak record")
        require(not any(s["storage"] == 105 for s in output["symbols"]), "resolved weak record remains unresolved")
        callers = [obj for obj in inputs if any(s["name"] == "capsule_public_weak_entry" and s["section"] > 0 for s in obj["symbols"])]
        references = [r for obj in callers for section in obj["sections"] for r in section["relocations"] if r["name"] == "capsule_weak_alias"]
        require(len(references) == 1, "weak fixture lacks actual cross-object weak-name relocation")
        strong = any(s["name"] == "capsule_weak_alias" and s["storage"] == 2 and s["section"] > 0 for obj in inputs for s in obj["symbols"])
        expected_target = "capsule_weak_alias" if strong else "capsule_weak_target"
        entry = next(s for s in defined if s["name"] == "capsule_public_weak_entry")
        rewritten = [r for r in output["sections"][entry["section"] - 1]["relocations"] if r["address"] == references[0]["address"] and r["kind"] == references[0]["kind"]]
        require(len(rewritten) == 1 and rewritten[0]["name"] == expected_target and rewritten[0]["addend"] == references[0]["addend"], "weak caller relocation did not select the strong/fallback definition")
    output_names = {s["name"] for s in output["symbols"]}
    expected_significant = Counter(name for obj in inputs for name in addrsig_names(obj) if name in output_names)
    actual_significant = Counter(addrsig_names(output))
    require(actual_significant == expected_significant, "address-significance identities changed during index remapping")
    return {"public_definitions": sorted(actual_public), "private_definition_count": len(private),
            "private_static_verified": True, "relocation_addend_four_verified": bool(output_addends),
            "addrsig_identities_verified": True, "addrsig_entry_count": sum(actual_significant.values())}


def gnu_unwind_group(object: dict, key: str, *, completed: bool) -> dict:
    def section(prefix):
        matches = [s for s in object["sections"] if s["name"] == prefix + "$" + key]
        require(len(matches) == 1, f"GNU unwind group {key}: expected exactly one {prefix} contribution")
        value = matches[0]
        if completed:
            require(not value["flags"] & 0x1000, "GNU unwind COMDAT selection remains incomplete")
        else:
            require(value["flags"] & 0x1000 and object["selection"].get(value["index"]) == 2, "GNU unwind key does not own an ANY COMDAT")
        return value

    text, pdata, xdata = section(".text"), section(".pdata"), section(".xdata")
    owners = [s for s in object["symbols"] if s["name"] == key and s["section"] == text["index"] and s["storage"] == (3 if completed else 2)]
    require(len(owners) == 1 and owners[0]["value"] == 0, "GNU unwind key is not the selected function definition")
    require(pdata["size"] == 12 and len(pdata["relocations"]) == 3 and xdata["size"] >= 4, "GNU unwind record layout mismatch")
    for ri, relocation in enumerate(pdata["relocations"]):
        target = object["primary"][relocation["target"]]
        expected = xdata if ri == 2 else text
        require(relocation["address"] == ri * 4 and relocation["kind"] == 3, "GNU unwind relocation layout mismatch")
        require(target["section"] == expected["index"] and target["name"] == expected["name"] and target["storage"] == 3 and target["value"] == 0, "GNU unwind relocation references a different function/group")
    begin, end, unwind = struct.unpack("<III", pdata["data"])
    require(begin == 0 and unwind == 0 and 0 < end <= text["size"], "GNU unwind begin/end addends mismatch")
    return {"key": key, "function_section": text["index"], "pdata_section": pdata["index"],
            "xdata_section": xdata["index"], "function_sha256": hashlib.sha256(text["data"]).hexdigest(),
            "pdata_sha256": hashlib.sha256(pdata["data"]).hexdigest(), "xdata_sha256": hashlib.sha256(xdata["data"]).hexdigest()}


def gnu_unwind_inventory(inputs: list[dict], output: dict | None = None) -> dict:
    groups = []
    for object in inputs:
        for symbol in object["symbols"]:
            if symbol["storage"] != 2 or symbol["section"] <= 0:
                continue
            section = object["sections"][symbol["section"] - 1]
            key = symbol["name"]
            if section["name"] == ".text$" + key and any(s["name"] == ".pdata$" + key for s in object["sections"]):
                groups.append(gnu_unwind_group(object, key, completed=False))
    counts = Counter(group["key"] for group in groups)
    require(counts and all(count >= 2 for count in counts.values()), "GNU fixture lacks duplicate relocation-linked unwind COMDAT groups")
    result = {"input_group_count": len(groups), "keys": sorted(counts)}
    if output is not None:
        selected = [gnu_unwind_group(output, key, completed=True) for key in sorted(counts)]
        for group in selected:
            hashes = (group["function_sha256"], group["pdata_sha256"], group["xdata_sha256"])
            require(any(old["key"] == group["key"] and (old["function_sha256"], old["pdata_sha256"], old["xdata_sha256"]) == hashes for old in groups), "GNU selected unwind bytes do not belong to the selected function group")
        result["selected_groups"] = selected
    return result


def source_identity(repo: Path) -> list[dict]:
    paths = list((repo / "src/compiler/70.backend/linker/coff").glob("relocatable_capsule*.spl"))
    paths += list((repo / "scripts/check/fixtures").glob("coff_capsule_*"))
    paths += [repo / "scripts/check/phase4-coff-capsule-native-acceptance.py",
              repo / "src/compiler/70.backend/linker/coff/coff_object.spl",
              repo / "src/compiler/70.backend/linker/name_text.spl",
              repo / "test/01_unit/compiler/backend/linker/coff_relocatable_capsule_spec.spl",
              repo / "doc/05_design/coff_relocatable_capsule_provisional.md"]
    return [{"path": str(p.relative_to(repo)), "sha256": sha256(p)} for p in sorted(paths)]


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("binary", "cc", "nm", "readobj", "evidence"):
        parser.add_argument("--" + arg, required=True, type=Path)
    parser.add_argument("--target", required=True, choices=("x86_64-pc-windows-gnu", "x86_64-pc-windows-msvc"))
    parser.add_argument("--timeout", type=int, default=90)
    args = parser.parse_args()
    require(1 <= args.timeout <= 300, "timeout must be between 1 and 300 seconds")
    repo = Path(__file__).resolve().parents[2]
    evidence = args.evidence.resolve()
    require(not evidence.exists(), "evidence path must be fresh")
    root = evidence.parent / (evidence.stem + ".artifacts")
    require(not root.exists(), "artifact directory must be fresh")
    root.mkdir(parents=True)
    report = {"schema": "phase4-coff-capsule-native-fixture-acceptance-v1", "target": args.target,
              "scope": "fixture-only", "full_backfill_capsule_admitted": False,
              "sspec_execution": "UNRUN", "probe_build_provenance": "supplied binary; separate qualified build evidence required",
              "status": "FAIL", "cases": [], "commands": []}
    runner = Runner(root, args.timeout)
    before = source_identity(repo)
    report["source_identity_before"] = before
    tools = {key: getattr(args, key).resolve() for key in ("binary", "cc", "nm", "readobj")}
    linker_name = "ld.lld" if args.target.endswith("-gnu") else "lld-link"
    tools["linker"] = tools["cc"].parent / (linker_name + (".exe" if os.name == "nt" else ""))
    try:
        head = runner.run("source-head", ["git", "-C", str(repo), "rev-parse", "HEAD"])
        report["source_commit"] = Path(head["stdout"]).read_text().strip()
        for key, path in tools.items():
            require(path.is_file(), f"missing {key}: {path}")
        report["tools"] = [{"role": key, "path": str(path), "sha256": sha256(path)} for key, path in tools.items()]
        for key in ("cc", "nm", "readobj", "linker"):
            version = runner.run(key + "-version", [str(tools[key]), "--version"])
            if key == "linker":
                require(b"LLD" in Path(version["stdout"]).read_bytes(), "canonical LLVM sibling linker did not identify as LLD")
        fixture = repo / "scripts/check/fixtures"
        compiled = {}

        def compile_object(name: str, flags: tuple[str, ...] = ()) -> Path:
            key = (name, flags)
            if key not in compiled:
                suffix = hashlib.sha256(repr(key).encode()).hexdigest()[:10]
                obj = root / f"input-{Path(name).stem}-{suffix}.obj"
                argv = [str(tools["cc"]), "--target=" + args.target, "-O1", *flags, "-c", str(fixture / name), "-o", str(obj)]
                runner.run("compile-" + Path(name).stem, argv)
                require(obj.is_file(), "compiler succeeded without an object")
                compiled[key] = obj
            return compiled[key]

        def positive(name: str, names: list[str], public: set[str], consumer: str, *, flags: tuple[str, ...] = (), expected: int | None = None, base: bool = False, weak: bool = False, bitcode: bool = False, comdat: bool = False) -> None:
            record = {"name": name, "status": "FAIL"}
            report["cases"].append(record)
            try:
                inputs = [compile_object(source, flags) for source in names]
                objects = [coff(path) for path in inputs]
                record["inputs"] = [summary(path, obj) for path, obj in zip(inputs, objects)]
                if bitcode:
                    require(any(s["name"] == ".llvmbc" for obj in objects for s in obj["sections"]), "embed-bitcode compiler emitted no actual bitcode sidecar")
                if comdat:
                    if args.target.endswith("-gnu"):
                        record["gnu_unwind_input"] = gnu_unwind_inventory(objects)
                    else:
                        require(sum(v == 5 for obj in objects for v in obj["selection"].values()) > 0, "MSVC COMDAT fixture emitted no actual associative child")
                case_root = root / name
                case_root.mkdir()
                merged = case_root / "capsule.obj"
                argv = [str(tools["binary"]), "--output", str(merged)]
                for path in inputs:
                    argv += ["--input", str(path)]
                for symbol in sorted(public):
                    argv += ["--public", symbol]
                runner.run(name + "-merge", argv)
                require(merged.is_file(), "probe succeeded without output")
                output = coff(merged)
                record["output"] = summary(merged, output)
                record["inventory"] = inspect_capsule(objects, output, public, base=base, weak=weak)
                if comdat and args.target.endswith("-gnu"):
                    record["gnu_unwind_selected"] = gnu_unwind_inventory(objects, output)
                runner.run(name + "-nm", [str(tools["nm"]), "--format=posix", "--defined-only", str(merged)])
                runner.run(name + "-readobj", [str(tools["readobj"]), "--file-headers", "--sections", "--symbols", "--relocations", str(merged)])
                exe = case_root / "consumer.exe"
                argv = [str(tools["cc"]), "--target=" + args.target, "-fuse-ld=lld", "--ld-path=" + str(tools["linker"]), "-v", "-O1"]
                if expected is not None:
                    argv += ["-DEXPECTED=" + str(expected)]
                argv += [str(fixture / consumer), str(merged), "-o", str(exe)]
                runner.run(name + "-final-link", argv)
                require(exe.is_file() and exe.read_bytes()[:2] == b"MZ", "consumer is not a real PE image")
                record["consumer"] = {"path": str(exe), "sha256": sha256(exe)}
                runner.run(name + "-execute", [str(exe)])
                record["status"] = "PASS"
            except (CheckFailure, OSError, ValueError, struct.error) as error:
                record["error"] = str(error)[:1200]

        base_names = ["coff_capsule_caller.c", "coff_capsule_definition.c"]
        positive("base", base_names, {"capsule_public_entry"}, "coff_capsule_consumer.c", base=True)
        positive("embedded-bitcode", base_names, {"capsule_public_entry"}, "coff_capsule_consumer.c", flags=("-fembed-bitcode=all",), base=True, bitcode=True)
        positive("comdat", ["coff_capsule_comdat_a.cpp", "coff_capsule_comdat_b.cpp"], {"capsule_comdat_a", "capsule_comdat_b"}, "coff_capsule_comdat_consumer.c", flags=("-fno-exceptions", "-fno-rtti"), comdat=True)
        positive("weak", ["coff_capsule_weak_caller.c", "coff_capsule_weak.s"], {"capsule_public_weak_entry"}, "coff_capsule_weak_consumer.c", weak=True)
        positive("weak-override", ["coff_capsule_weak_caller.c", "coff_capsule_weak.s", "coff_capsule_weak_override.c"], {"capsule_public_weak_entry"}, "coff_capsule_weak_consumer.c", expected=29, weak=True)
        normal_addrsig = sum(item.get("addrsig_entries", 0) for case in report["cases"] if case["name"] != "embedded-bitcode" for item in case.get("inputs", []))
        report["normal_metadata_addrsig_entries"] = normal_addrsig
        require(normal_addrsig > 0, "normal Clang fixtures supplied no address-significance identity coverage")

        # Negatives mutate actual emitted bytes, never synthesize an admitted
        # object or substitute a Python implementation for the Simple writer.
        original = compile_object("coff_capsule_caller.c")
        original_object = coff(original)
        negatives = []
        raw = bytearray(original_object["data"])
        raw[original_object["symbols"][0]["offset"] + 16] = 106
        negatives.append(("unsupported-storage", bytes(raw), "capsule unsupported symbol storage class"))
        raw = bytearray(original_object["data"])
        raw[20:28] = b".gfids$y"
        negatives.append(("unsupported-index-metadata", bytes(raw), "capsule index-bearing metadata section"))
        negatives.append(("truncated-header", original_object["data"][:16], "COFF object is shorter than its 20-byte header"))
        for name, data, cause in negatives:
            record = {"name": name, "status": "FAIL", "scope": "actual-emitted-object-mutation"}
            report["cases"].append(record)
            try:
                mutated = root / (name + ".obj")
                mutated.write_bytes(data)
                output = root / (name + "-must-not-exist.obj")
                record["input"] = {"path": str(mutated), "sha256": sha256(mutated), "derived_from_sha256": sha256(original)}
                result = runner.run(name + "-reject", [str(tools["binary"]), "--input", str(mutated), "--output", str(output)], allow_failure=True)
                controlled_rejection(result, output, cause)
                record["controlled_rejection_exit"] = 1
                record["expected_writer_diagnostic"] = cause
                record["status"] = "PASS"
            except (CheckFailure, OSError, ValueError) as error:
                record["error"] = str(error)[:1200]
        report["status"] = "PASS" if all(case["status"] == "PASS" for case in report["cases"]) else "FAIL"
    except (CheckFailure, OSError, ValueError, struct.error) as error:
        report["error"] = str(error)[:1200]
    finally:
        try:
            after_head = runner.run("source-head-after", ["git", "-C", str(repo), "rev-parse", "HEAD"])
            report["source_commit_after"] = Path(after_head["stdout"]).read_text().strip()
        except (CheckFailure, OSError) as error:
            report["source_commit_after_error"] = str(error)[:1200]
            report["status"] = "FAIL"
        for command in runner.records:
            for channel in ("stdout", "stderr"):
                path = Path(command[channel])
                if path.is_file():
                    command[channel + "_sha256"] = sha256(path)
        report["commands"] = runner.records
        report["source_identity_after"] = source_identity(repo)
        report["source_unchanged"] = before == report["source_identity_after"] and report.get("source_commit") == report.get("source_commit_after")
        if not report["source_unchanged"]:
            report["status"] = "FAIL"
        if "tools" in report:
            report["tools_unchanged"] = all(path.is_file() and sha256(path) == next(t["sha256"] for t in report["tools"] if t["role"] == key) for key, path in tools.items())
            if not report["tools_unchanged"]:
                report["status"] = "FAIL"
        with evidence.open("x", encoding="utf-8", newline="\n") as stream:
            stream.write(sdn(report) + "\n")
    print(f"STATUS: {report['status']} (fixture-only; full backfill capsule unadmitted)")
    print(str(evidence))
    return 0 if report["status"] == "PASS" else 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except CheckFailure as error:
        print("error: " + str(error), file=sys.stderr)
        sys.exit(2)
