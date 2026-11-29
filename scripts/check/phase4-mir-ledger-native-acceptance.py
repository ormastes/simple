#!/usr/bin/env python3
"""Observe real long-path ledger claims; failures stay failures, not admission."""
import argparse
import concurrent.futures
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import secrets
import subprocess
import time

SPEC = importlib.util.spec_from_file_location(
    "phase4_additional_acceptance", Path(__file__).with_name("phase4-additional-binary-acceptance.py"))
tools = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(tools)
WORKSPACE = tools.WORKSPACE
require = tools.require
OBSERVED_RELATIVE_ROOT = "build/phase4-tools/cache/t32_lsp_mcp/default/hir/mir-queue-7648-0"
OWNER_SOURCE = WORKSPACE / "src/compiler/80.driver/driver_hir_recovery.spl"
PROBE_SOURCE = WORKSPACE / "scripts/check/fixtures/mir_ledger_long_path_native.spl"


def text_hash(value):
    return hashlib.sha256(value.encode()).hexdigest()


def parse_observation(output):
    result = {}
    for line in output.splitlines():
        key, separator, value = line.partition(": ")
        require(bool(separator) and key not in result, "malformed or duplicate native observation field")
        if value.startswith('"') or value in ("true", "false") or value.lstrip("-").isdigit():
            result[key] = json.loads(value)
        else:
            result[key] = value
    require(result.get("schema") == "mir-ledger-native-observation-v1", "native observation schema missing")
    require(type(result.get("claim_code")) is int, "native observation lacks an actual claim code")
    require(type(result.get("pid")) is int and result["pid"] > 0, "native observation lacks a process identity")
    return result


def marker_paths(root, owner, module):
    """Expected immutable index names, not a claim implementation."""
    module_digest, owner_digest = text_hash(module), text_hash(owner)
    result = {"claim": root / (module_digest + ".claim"),
              "owner": root / "owners" / owner_digest / (module_digest + ".claim")}
    if "+fork" in owner:
        parent = owner.split("+fork", 1)[0]
        result["tree"] = root / "trees" / text_hash(parent) / (module_digest + "-" + owner_digest + ".claim")
    return result


def inspect_markers(root, owner, module):
    results = {}
    for name, path in marker_paths(root, owner, module).items():
        exists = path.is_file()
        results[name] = {"path": path.as_posix(), "absolute_chars": len(path.as_posix()),
                         "relative_chars": len(os.path.relpath(path, WORKSPACE)),
                         "exists": exists, "record": path.read_text(encoding="utf-8") if exists else ""}
    return results


def verify_winner(markers, owner, module, key):
    require(markers["claim"]["record"] == owner + "\n" + module + "\n" + key + "\n",
            "winning immutable claim does not match its owner/module/key")
    for name in ("owner", "tree"):
        if name in markers:
            require(markers[name]["record"] == owner + "\n" + module + "\n",
                    "winning " + name + " marker missing or inconsistent")


def verify_cas(cases, root, module, key):
    require(sorted(case["observation"]["claim_code"] for case in cases) == [0, 1],
            "CAS did not produce exactly one claim winner and one loser")
    require(len({case["observation"]["pid"] for case in cases}) == 2,
            "CAS must cross two actual process identities")
    for case in cases:
        owner = case["observation"]["owner"]
        markers = inspect_markers(root, owner, module)
        case["markers"] = markers
        require(case["exit_status"] == 0, "CAS process failed")
        if case["observation"]["claim_code"] == 1:
            verify_winner(markers, owner, module, key)
        else:
            require(not markers["owner"]["exists"] and not markers["tree"]["exists"],
                    "losing owner left claimed ownership markers")
            require(case["observation"]["claim_state"] == "held_by_other",
                    "CAS loser was misreported as a source pass")


def hypothesis(cases):
    singles = {case["name"]: case.get("observation", {}).get("claim_code") for case in cases if case["name"] != "cas"}
    relative = [singles.get(name) for name in ("relplain", "relfork0")]
    absolute = [singles.get(name) for name in ("absplain", "absfork0")]
    if absolute == [1, 1] and any(type(code) is int and code < 0 for code in relative):
        return "confirmed-relative-publication-failure-with-absolute-success"
    if relative == [1, 1] and absolute == [1, 1]:
        return "disproved-at-tested-path-depth"
    return "inconclusive"


def sdn_lines(value, indent=0):
    """Emit diagnostic mappings/lists as SDN, keeping wire text quoted."""
    prefix = " " * indent
    if isinstance(value, dict):
        lines = []
        for key, item in value.items():
            if isinstance(item, (dict, list)) and item:
                lines.append(prefix + key + ":")
                lines.extend(sdn_lines(item, indent + 2))
            else:
                scalar = ("{}" if isinstance(item, dict) else "[]") if isinstance(item, (dict, list)) else json.dumps(item)
                lines.append(prefix + key + ": " + scalar)
        return lines
    lines = []
    for item in value:
        if isinstance(item, dict) and item:
            nested = sdn_lines(item, indent + 2)
            lines.append(prefix + "- " + nested[0].lstrip())
            lines.extend(nested[1:])
        else:
            lines.append(prefix + "- " + json.dumps(item))
    return lines


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=Path)
    parser.add_argument("--evidence", required=True, type=Path)
    parser.add_argument("--timeout", type=float, default=30)
    args = parser.parse_args(argv)
    require(not args.evidence.exists(), "preserve existing evidence; choose a fresh receipt")
    started = time.monotonic()
    cases, failures, identities = [], [], {}
    evidence = None
    private = None
    try:
        require(math.isfinite(args.timeout) and args.timeout > 0, "timeout must be finite and positive")
        binary, binary_hash = tools.native_identity(args.binary)
        identities = {"binary": (binary, binary_hash), "owner_source": (OWNER_SOURCE, tools.digest(OWNER_SOURCE)),
                      "probe_source": (PROBE_SOURCE, tools.digest(PROBE_SOURCE))}
        evidence = tools.Evidence(args.evidence.resolve().with_suffix(".artifacts"), args.timeout)
        private = WORKSPACE / "build" / ("lp-" + secrets.token_hex(8))
        private.mkdir(parents=True, exist_ok=False)

        def queue_root(name):
            root = private / "cache-bound" / "t32_lsp_mcp" / "default" / "hir" / ("mir-q-" + name)
            relative = root.relative_to(WORKSPACE).as_posix()
            require(len(relative) >= len(OBSERVED_RELATIVE_ROOT), "probe root is shorter than the failing ledger root")
            return root, relative

        def observe(name, mode, root, spelling, owner, module, key, extra=()):
            case = {"name": name, "mode": mode, "root": root.as_posix(), "root_argument": spelling,
                    "owner": owner, "module": module, "key": key}
            try:
                rc, output = evidence.run(name, [binary, "--case", mode, "--root", spelling,
                    "--owner", owner, "--module", module, "--key", key, *extra])
                observation = parse_observation(output)
                for field, expected in (("case", mode), ("root", spelling), ("owner", owner), ("module", module), ("key", key)):
                    require(observation.get(field) == expected, "native response identity mismatch: " + field)
                require(os.path.normcase(os.path.abspath(observation["cwd"])) == os.path.normcase(str(WORKSPACE)),
                        "child cwd differs from the explicit parent workspace")
                require((rc == 0) == (observation["claim_code"] >= 0), "native claim code and process exit disagree")
                case.update(exit_status=rc, observation=observation)
            except Exception as failure:
                case["error"] = type(failure).__name__ + ": " + str(failure)
            return case

        for name, mode, owner in (("relplain", "relative", "0/2@0"),
                                  ("relfork0", "relative", "0/2@0+fork-m0"),
                                  ("absplain", "absolute", "0/2@0"),
                                  ("absfork0", "absolute", "0/2@0+fork-m0")):
            root, relative = queue_root(name)
            spelling = relative if mode == "relative" else root.as_posix()
            module = "lib.common.encoding.external_text." + name
            key = text_hash(binary_hash + identities["owner_source"][1] + name)
            case = observe(name, mode, root, spelling, owner, module, key)
            try:
                case["markers"] = inspect_markers(root, owner, module)
                case["remaining_files"] = sorted(path.as_posix() for path in root.rglob("*") if path.is_file())[:32]
                require(not case.get("error"), case.get("error", "native observation failed"))
                require(case["observation"]["claim_code"] == 1, name + " publication did not claim its fresh module")
                verify_winner(case["markers"], owner, module, key)
            except Exception as failure:
                case["failure"] = str(failure)
                failures.append(name + ": " + str(failure))
            cases.append(case)

        # Parent-authoritative start gate: both native owners publish readiness
        # before either receives permission to attempt the same immutable claim.
        root, _ = queue_root("casowner")
        gate = private / "cas-start"
        owners = ("cas-parent+fork-a", "cas-parent+fork-b")
        ready = [private / ("ready-" + str(index)) for index in range(2)]
        module = "lib.common.encoding.external_text.cas"
        key = text_hash(binary_hash + identities["owner_source"][1] + "cas")
        cas = {"name": "cas", "owners": [], "status": "pending"}
        with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
            futures = [pool.submit(observe, "cas-" + str(index), "cas", root, root.as_posix(), owner,
                module, key, ("--gate", gate.as_posix(), "--ready", ready[index].as_posix()))
                for index, owner in enumerate(owners)]
            try:
                deadline = time.monotonic() + min(args.timeout, 20)
                while not all(path.is_file() for path in ready):
                    require(time.monotonic() < deadline and not any(future.done() for future in futures),
                            "CAS native owners did not both reach the start barrier")
                    time.sleep(0.02)
                require([path.read_text() for path in ready] == [owner + "\n" for owner in owners],
                        "CAS readiness identity mismatch")
                gate.write_text(key + "\n")
            except Exception as failure:
                cas["barrier_error"] = str(failure)
            finally:
                # Release a surviving waiter even after its sibling fails;
                # bounded process cleanup remains owned by Evidence.run.
                if not gate.exists():
                    gate.write_text(key + "\n")
                cas["owners"] = [future.result() for future in futures]
        try:
            require(not cas.get("barrier_error"), cas.get("barrier_error", "barrier failed"))
            require(all(not case.get("error") for case in cas["owners"]), "CAS child observation failed")
            verify_cas(cas["owners"], root, module, key)
            cas["status"] = "verified-one-winner-one-loser"
        except Exception as failure:
            cas["status"] = "failed"
            cas["failure"] = str(failure)
            failures.append("cas: " + str(failure))
        cases.append(cas)
    except Exception as failure:
        failures.append(type(failure).__name__ + ": " + str(failure))
    finally:
        for name, (path, expected) in identities.items():
            try:
                require(tools.digest(path) == expected, name + " bytes changed during the native probe")
            except Exception as failure:
                failures.append(str(failure))
    classification = hypothesis(cases)
    rows = ['schema: "phase4-mir-ledger-native-acceptance/1"',
            'scope: "current-source claim owner in a compiled native probe; no compiler/release admission"',
            'embedded_rc68_owner_executed: false',
            'status: "' + ("FAIL" if failures else "PASS") + '"',
            "hypothesis: " + json.dumps(classification),
            "private_root: " + json.dumps(str(private)),
            "elapsed_ms: " + str(round((time.monotonic() - started) * 1000)),
            "identities:"]
    for name, (path, value) in identities.items():
        rows.extend(["  - name: " + name, "    path: " + json.dumps(str(path)), '    sha256: "' + value + '"'])
    rows.append("observations:")
    rows.extend(sdn_lines(cases, 2))
    rows.append("failures:")
    rows.extend("  - " + json.dumps(failure) for failure in failures)
    args.evidence.parent.mkdir(parents=True, exist_ok=True)
    args.evidence.write_text("\n".join(rows) + "\n", encoding="utf-8")
    print(("FAIL" if failures else "PASS") + ": " + classification + "; " + "; ".join(failures))
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
