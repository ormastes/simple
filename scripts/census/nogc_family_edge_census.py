#!/usr/bin/env python3
"""nogc_family_edge_census.py — Phase 0 baseline for the no-GC async backend migration.

Implements the static half of Phase 0 from the migration proposal
"One no-GC async backend for Simple's four mutable library profiles"
(doc/04_architecture/nogc_async_unified_backend.md):

  * enumerate exports and actual implementation owners for the four mutable
    families (nogc_async_mut, nogc_sync_mut, gc_async_mut, gc_sync_mut);
  * resolve the five tool-host import closures (compiler, interpreter,
    loader, BuildRunner, TestRunner) under two library-mode scenarios:
      - "current":   mode ""  — generic std.*/lib.* imports resolve literally;
      - "host-mode": mode nogc-async-mut — generic imports probe the literal
        facade first, then the effective family (importer's retained family,
        else nogc_async_mut), then common, mirroring
        src/compiler/80.driver/driver_library_mode_resolution_v1.spl;
  * report cross-family reverse edges with shortest paths from each host;
  * list the sync-only operations the tool hosts require, prioritized by
    usage count, with an async-equivalent availability flag.

Native link maps, dynamic provider receipts and performance capture are out
of scope for this static pass; they are recorded as tracked unknowns in the
closure report.

Usage:
  python3 scripts/census/nogc_family_edge_census.py [--repo-root DIR] [--out DIR]

Outputs (SDN, deterministic ordering):
  family_inventory.sdn        per-family module/symbol owner inventory
  cross_family_edges.sdn      every resolved family->family edge
  tool_host_closures.sdn      per-host closure summary + reverse-edge paths
  sync_only_operations.sdn    prioritized sync-only symbols required by tools
"""
import argparse
import os
import re
import subprocess
import sys
from collections import defaultdict, deque

FAMILY_RE = re.compile(r"^(?:gc|nogc)_(?:sync|async)_(?:mut|immut)$")
EXTRA_FAMILIES = {"nogc_async_mut_noalloc"}
MUTABLE_FAMILIES = ["nogc_async_mut", "nogc_sync_mut", "gc_async_mut", "gc_sync_mut"]
ALLOWED_HOST_FAMILIES = {"nogc_async_mut", "common"}
HOST_MODE_FAMILY = "nogc_async_mut"

HOST_ROOTS = {
    "compiler": "src/app/cli/_CliMain/main_and_help.spl",
    "interpreter": "src/app/interpreter/main.spl",
    "loader": "src/compiler/99.loader/__init__.spl",
    "buildrunner": "src/app/buildrunner/main.spl",
    "testrunner": "src/app/test_runner_new/main.spl",
}

SCAN_ROOTS = ["src/lib", "src/app", "src/compiler", "src/os", "src/variants", "src/hardware"]

USE_LIST_RE = re.compile(r"^\s*(export\s+|pub\s+)?use\s+([A-Za-z0-9_.]+?)\s*\.\s*\{(.*)$")
USE_PLAIN_RE = re.compile(r"^\s*(export\s+|pub\s+)?use\s+([A-Za-z0-9_.]+?)\s*(?:#.*)?$")
PUB_RE = re.compile(
    r"^pub\s+(?:fn|struct|enum|class|val|const|type|trait|actor|macro|extern)\s+([A-Za-z0-9_]+)"
)
NUM_PREFIX_RE = re.compile(r"^\d+[._](.+)$")


def is_family(name):
    return bool(FAMILY_RE.match(name)) or name in EXTRA_FAMILIES


def strip_comment(line):
    return line.split("#", 1)[0]


def parse_file(path):
    """Return (imports, pub_defs). imports: list of dicts."""
    imports = []
    pubs = []
    try:
        with open(path, "r", encoding="utf-8", errors="replace") as fh:
            lines = fh.readlines()
    except OSError:
        return imports, pubs
    in_doc = False
    i = 0
    n = len(lines)
    while i < n:
        raw = lines[i]
        stripped = raw.strip()
        if stripped.startswith('"""'):
            if stripped.count('"""') % 2 == 1:
                in_doc = not in_doc
            i += 1
            continue
        if in_doc:
            i += 1
            continue
        m = PUB_RE.match(stripped)
        if m:
            pubs.append(m.group(1))
        um = USE_LIST_RE.match(raw)
        if um:
            export = bool(um.group(1))
            path_text = um.group(2).rstrip(".")
            start_line = i + 1
            sym_parts = []
            buf = um.group(3)
            j = i
            while True:
                seg = strip_comment(buf)
                close = seg.find("}")
                if close >= 0:
                    sym_parts.append(seg[:close])
                    break
                sym_parts.append(seg)
                j += 1
                if j >= n:
                    break
                buf = lines[j]
            symbols = [s.strip() for s in ",".join(sym_parts).split(",") if s.strip()]
            imports.append(
                {"path": path_text, "symbols": symbols, "export": export, "line": start_line}
            )
            i = j + 1
            continue
        um = USE_PLAIN_RE.match(raw)
        if um:
            imports.append(
                {
                    "path": um.group(2).rstrip("."),
                    "symbols": [],
                    "export": bool(um.group(1)),
                    "line": i + 1,
                }
            )
        i += 1
    return imports, pubs


class ModuleIndex:
    """Maps normalized segment tuples to physical files.

    Numbered directory segments (80.driver, 00_common) are also registered
    under their stripped alias (driver, common). __init__.spl / mod.spl
    register their parent directory tuple.
    """

    def __init__(self, repo_root):
        self.repo_root = repo_root
        self.by_key = {}
        self.package_keys = set()
        self.files = set()
        self.collisions = []
        for root in SCAN_ROOTS:
            abs_root = os.path.join(repo_root, root)
            if not os.path.isdir(abs_root):
                continue
            for dirpath, dirnames, filenames in os.walk(abs_root):
                dirnames.sort()
                for name in sorted(filenames):
                    if not name.endswith(".spl"):
                        continue
                    full = os.path.join(dirpath, name)
                    rel = os.path.relpath(full, repo_root).replace(os.sep, "/")
                    self.files.add(rel)
                    parts = rel[: -len(".spl")].split("/")
                    self._register(parts, rel)
                    if name in ("__init__.spl", "mod.spl"):
                        self._register(parts[:-1], rel, package=True)

    def _register(self, parts, rel, package=False):
        variants = [[]]
        for seg in parts:
            alias = NUM_PREFIX_RE.match(seg)
            nxt = []
            for v in variants:
                nxt.append(v + [seg])
                if alias:
                    nxt.append(v + [alias.group(1)])
            variants = nxt
        for v in variants:
            key = tuple(v)
            if key in self.by_key and self.by_key[key] != rel:
                self.collisions.append((key, self.by_key[key], rel))
                continue
            self.by_key.setdefault(key, rel)
            if package:
                self.package_keys.add(key)

    def lookup_level(self, base_parts, segs, allow_package):
        """Single-level lookup (no segment stripping)."""
        key = tuple(base_parts + segs)
        hit = self.by_key.get(key)
        if hit and (allow_package or key not in self.package_keys):
            return hit
        return None

    def lookup(self, base_parts, rest):
        """Resolve rest segments under base_parts. Returns (file, symbol|None).

        Exact module path first; only then strip trailing segments (the
        stripped names are symbols). A stripped probe never binds a package
        __init__/mod.spl, matching _library_mode_hit_v1 in the driver.
        """
        hit = self.lookup_level(base_parts, rest, allow_package=True)
        if hit:
            return hit, None
        for drop in range(1, len(rest)):
            segs = rest[: len(rest) - drop]
            if not segs:
                break
            hit = self.lookup_level(base_parts, segs, allow_package=False)
            if hit:
                return hit, rest[len(rest) - drop]
        return None, None


def importer_family(rel_path):
    parts = rel_path.split("/")
    if len(parts) >= 3 and parts[0] == "src" and parts[1] == "lib" and is_family(parts[2]):
        return parts[2]
    return ""


def resolve_import(imp_path, importer_rel, scenario, index, host_family=HOST_MODE_FAMILY):
    """Resolve one import path. Returns dict(category, family, file, via, symbol)."""
    segs = [s for s in imp_path.split(".") if s != ""]
    if not segs:
        return {"category": "unresolved", "family": "", "file": None, "via": "", "symbol": None}
    imp_fam = importer_family(importer_rel)
    prefix = segs[0]
    rest = segs[1:]

    def fam_result(fam, base, r, via):
        f, sym = index.lookup(base, r)
        if f:
            return {"category": "family", "family": fam, "file": f, "via": via, "symbol": sym}
        return None

    def neutral_result(base, r, via, category):
        f, sym = index.lookup(base, r)
        if f:
            return {"category": category, "family": "", "file": f, "via": via, "symbol": sym}
        return None

    def unresolved(family, via):
        return {"category": "unresolved", "family": family, "file": None, "via": via, "symbol": None}

    if prefix in ("std", "lib") and rest:
        head = rest[0]
        tail = rest[1:]
        if head == "common":
            r = neutral_result(["src", "lib", "common"], tail, "common", "common")
            return r if r else unresolved("", "common")
        if is_family(head):
            r = fam_result(head, ["src", "lib", head], tail, "explicit")
            return r if r else unresolved(head, "explicit")
        # generic std.X / lib.X
        if scenario == "host-mode":
            eff = imp_fam if imp_fam else host_family
            # Driver probe order (driver_library_mode_resolution_v1.spl): for
            # each probe level (full path, then stripped) try the literal
            # facade, then the effective family, then common; a stripped probe
            # never binds a package __init__/mod.spl.
            for drop in range(0, len(rest)):
                segs = rest[: len(rest) - drop] if drop else rest
                if not segs:
                    break
                allow_pkg = drop == 0
                sym = rest[len(rest) - drop] if drop else None
                for base, via, cat, fam in (
                    (["src", "lib"], "literal", "neutral", ""),
                    (["src", "lib", eff], "family", "family", eff),
                    (["src", "lib", "common"], "common", "common", ""),
                ):
                    hit = index.lookup_level(base, segs, allow_pkg)
                    if hit:
                        return {"category": cat, "family": fam, "file": hit, "via": via, "symbol": sym}
            return unresolved(eff, "family")
        r = neutral_result(["src", "lib"], rest, "literal", "neutral")
        return r if r else unresolved("", "literal")
    if is_family(prefix):
        r = fam_result(prefix, ["src", "lib", prefix], rest, "explicit")
        return r if r else unresolved(prefix, "explicit")
    if prefix == "common":
        r = neutral_result(["src", "lib", "common"], rest, "common", "common")
        return r if r else unresolved("", "common")
    if prefix in ("app", "compiler", "os", "variants", "hardware", "generated"):
        r = neutral_result(["src"], segs, "tree", prefix)
        return r if r else unresolved("", "tree")
    r = neutral_result(["src", "lib"], segs, "literal", "neutral")
    if r:
        return r
    r = neutral_result(["src"], segs, "tree", "src")
    return r if r else unresolved("", "")


def sdn_escape(text):
    return text.replace(",", "%2C").replace("\n", " ")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo-root", default=os.getcwd())
    ap.add_argument("--out", default="build/nogc_async_baseline")
    args = ap.parse_args()
    root = args.repo_root
    out_dir = os.path.join(root, args.out)
    os.makedirs(out_dir, exist_ok=True)

    rev = subprocess.run(
        ["git", "rev-parse", "HEAD"], cwd=root, capture_output=True, text=True
    ).stdout.strip()

    index = ModuleIndex(root)
    sys.stderr.write(f"index: {len(index.by_key)} keys, {len(index.files)} files, {len(index.collisions)} collisions\n")

    parsed = {}
    for rel in sorted(index.files):
        parsed[rel] = parse_file(os.path.join(root, rel))
    sys.stderr.write(f"parsed: {len(parsed)} files\n")

    scenarios = ["current", "host-mode"]
    edges = {s: [] for s in scenarios}
    for rel, (imports, _pubs) in sorted(parsed.items()):
        for imp in imports:
            for scenario in scenarios:
                res = resolve_import(imp["path"], rel, scenario, index)
                edges[scenario].append(
                    {
                        "src": rel,
                        "line": imp["line"],
                        "path": imp["path"],
                        "export": imp["export"],
                        "symbols": imp["symbols"],
                        **res,
                    }
                )

    # ---------------- family inventory ----------------
    module_exports = {}  # rel -> {exported_symbol: entry tuple}
    for rel, (imports, pubs) in parsed.items():
        exp = {}
        for p in pubs:
            exp[p] = ("self", None, None, None)
        for imp in imports:
            if not imp["export"]:
                continue
            res = resolve_import(imp["path"], rel, "current", index)
            if imp["symbols"]:
                for s in imp["symbols"]:
                    src_sym = s.split(" as ")[0].strip()
                    exp[s] = ("reexport", imp["path"], src_sym, res.get("file"))
            else:
                exp["*"] = ("reexport-all", imp["path"], None, res.get("file"))
        module_exports[rel] = exp

    def owner_of(rel, symbol, seen):
        """Resolve the actual implementation owner module for an exported symbol."""
        if rel in seen or rel not in module_exports:
            return rel, "unknown"
        seen = seen | {rel}
        exp = module_exports[rel]
        entry = exp.get(symbol) or exp.get("*")
        if entry is None:
            return rel, "not-exported"
        if entry[0] == "self":
            return rel, "self"
        target_file = entry[3]
        if not target_file:
            return rel, "unresolved-target"
        src_sym = entry[2] if entry[2] else symbol
        return owner_of(target_file, src_sym, seen)

    inv_lines = [
        "# Family export/owner inventory — Phase 0 baseline (nogc async backend migration)",
        "schema: nogc-family-inventory-v1",
        f"git_rev: {rev}",
    ]
    owner_counts = defaultdict(lambda: defaultdict(int))
    for fam in MUTABLE_FAMILIES:
        fam_dir = f"src/lib/{fam}"
        mods = sorted(r for r in parsed if r.startswith(fam_dir + "/"))
        n_self = n_facade = n_mixed = 0
        sym_rows = []
        for rel in mods:
            _imports, pubs = parsed[rel]
            exp = module_exports[rel]
            has_re = any(v[0].startswith("reexport") for v in exp.values())
            has_self = bool(pubs)
            kind = "mixed" if (has_re and has_self) else ("facade" if has_re else "impl")
            if kind == "facade":
                n_facade += 1
            elif kind == "mixed":
                n_mixed += 1
            else:
                n_self += 1
            for symbol, entry in sorted(exp.items()):
                if symbol == "*":
                    continue
                owner, how = owner_of(rel, symbol, set())
                owner_fam = importer_family(owner) if owner else ""
                owner_counts[fam][owner_fam or ("-" if how != "self" else fam)] += 1
                sym_rows.append((rel, symbol, kind, how, owner or "", owner_fam))
        inv_lines.append(
            f"family |{fam}| modules: {len(mods)} impl: {n_self} facade: {n_facade} mixed: {n_mixed} exported_symbols: {len(sym_rows)}"
        )
        for owner_fam, count in sorted(owner_counts[fam].items(), key=lambda kv: -kv[1]):
            inv_lines.append(f"owner_family |{fam}| {owner_fam}: {count}")
        for rel, symbol, kind, how, owner, owner_fam in sym_rows:
            inv_lines.append(
                "export |" + ", ".join([fam, sdn_escape(rel), sdn_escape(symbol), kind, how, sdn_escape(owner), owner_fam or "-"]) + "|"
            )
    with open(os.path.join(out_dir, "family_inventory.sdn"), "w") as fh:
        fh.write("\n".join(inv_lines) + "\n")

    # ---------------- cross-family edges (host-mode scenario) ----------------
    cf = edges["host-mode"]
    cross = [
        e
        for e in cf
        if e["category"] == "family" and importer_family(e["src"]) and importer_family(e["src"]) != e["family"]
    ]
    pair_counts = defaultdict(int)
    for e in cross:
        pair_counts[(importer_family(e["src"]), e["family"])] += 1
    cf_lines = [
        "# Cross-family resolved import edges (host-mode scenario: nogc-async-mut)",
        "schema: nogc-cross-family-edges-v1",
        f"git_rev: {rev}",
        f"total_cross_family_edges: {len(cross)}",
    ]
    for (sf, df), count in sorted(pair_counts.items(), key=lambda kv: -kv[1]):
        cf_lines.append(f"pair |{sf}| {df}: {count}")
    cf_lines.append("edge |src_family, dst_family, src, line, import_path, kind, symbols|")
    for e in sorted(cross, key=lambda e: (importer_family(e["src"]), e["family"], e["src"], e["line"])):
        cf_lines.append(
            "    "
            + ", ".join(
                [
                    importer_family(e["src"]),
                    e["family"],
                    sdn_escape(e["src"]),
                    str(e["line"]),
                    sdn_escape(e["path"]),
                    "export" if e["export"] else "use",
                    sdn_escape(" ".join(e["symbols"])[:200]),
                ]
            )
        )
    with open(os.path.join(out_dir, "cross_family_edges.sdn"), "w") as fh:
        fh.write("\n".join(cf_lines) + "\n")

    # ---------------- tool host closures ----------------
    graphs = {}
    for scenario in scenarios:
        g = defaultdict(list)
        for e in edges[scenario]:
            if e["file"]:
                g[e["src"]].append(e)
        graphs[scenario] = g

    def closure(root_rel, scenario):
        graph = graphs[scenario]
        seen = {root_rel}
        parent = {root_rel: None}
        parent_edge = {}
        q = deque([root_rel])
        while q:
            cur = q.popleft()
            for e in graph.get(cur, []):
                tgt = e["file"]
                if tgt and tgt not in seen:
                    seen.add(tgt)
                    parent[tgt] = cur
                    parent_edge[tgt] = e
                    q.append(tgt)
        return seen, parent, parent_edge

    def path_to(node, parent, parent_edge):
        chain = []
        cur = node
        while cur is not None:
            chain.append((cur, parent_edge.get(cur)))
            cur = parent.get(cur)
        chain.reverse()
        return chain

    cl_lines = [
        "# Tool-host closure capture — Phase 0 baseline",
        "schema: nogc-tool-host-closures-v1",
        f"git_rev: {rev}",
        "note: static import closures from real CLI entries; native link maps, dynamic",
        "note: provider receipts and performance capture remain tracked unknowns (no",
        "note: self-hosted binary present in this worktree at capture time).",
    ]
    sync_ops = defaultdict(lambda: {"count": 0, "symbols": defaultdict(int), "importers": set()})
    for host, root_rel in sorted(HOST_ROOTS.items()):
        if root_rel not in parsed:
            cl_lines.append(f"host |{host}| root_missing: {root_rel}")
            continue
        for scenario in scenarios:
            seen, parent, parent_edge = closure(root_rel, scenario)
            by_bucket = defaultdict(int)
            neutral_hits = defaultdict(int)
            for node in sorted(seen):
                fam = importer_family(node)
                if node.startswith("src/lib/"):
                    by_bucket[fam or "neutral"] += 1
                else:
                    by_bucket["tool"] += 1
            for e in edges[scenario]:
                if e["src"] in seen and e["category"] == "neutral" and e["file"]:
                    neutral_hits[e["file"]] += 1
            reverse_edges = [
                e
                for e in edges[scenario]
                if e["src"] in seen and e["category"] == "family" and e["family"] not in ALLOWED_HOST_FAMILIES
            ]
            cl_lines.append(
                f"host |{host}| scenario: {scenario} root: {root_rel} modules: {len(seen)} "
                + " ".join(f"{k}={v}" for k, v in sorted(by_bucket.items()))
                + f" reverse_family_edges: {len(reverse_edges)}"
            )
            if scenario != "host-mode":
                continue
            for node, count in sorted(neutral_hits.items(), key=lambda kv: -kv[1])[:10]:
                cl_lines.append(f"neutral_top |{host}| {node}: {count}")
            fam_best = {}
            for e in reverse_edges:
                tgt = e["file"]
                chain = path_to(tgt, parent, parent_edge)
                fam = e["family"]
                if fam not in fam_best or len(chain) < fam_best[fam][0]:
                    fam_best[fam] = (len(chain), chain, e)
            for fam in sorted(fam_best):
                length, chain, e = fam_best[fam]
                hops = " -> ".join(c for c, _pe in chain)
                cl_lines.append(
                    f"shortest |{host}| family: {fam} hops: {length} via: {sdn_escape(e['path'])} at: {sdn_escape(e['src'])}:{e['line']} path: {sdn_escape(hops)}"
                )
            for e in sorted(reverse_edges, key=lambda e: (e["family"], e["src"], e["line"])):
                cl_lines.append(
                    "reverse |"
                    + ", ".join(
                        [
                            host,
                            e["family"],
                            sdn_escape(e["src"]),
                            str(e["line"]),
                            sdn_escape(e["path"]),
                            "export" if e["export"] else "use",
                            sdn_escape(" ".join(e["symbols"])[:200]),
                        ]
                    )
                    + "|"
                )
                if not e["src"].startswith("src/lib/"):
                    bucket = sync_ops[(host, e["family"], e["path"])]
                    bucket["count"] += 1
                    for s in e["symbols"]:
                        bucket["symbols"][s.split(" as ")[0].strip()] += 1
                    bucket["importers"].add(e["src"])
    with open(os.path.join(out_dir, "tool_host_closures.sdn"), "w") as fh:
        fh.write("\n".join(cl_lines) + "\n")

    # ---------------- sync-only operations required by tools ----------------
    async_exports = set()
    for rel, exp in module_exports.items():
        if importer_family(rel) == "nogc_async_mut":
            for symbol in exp:
                if symbol != "*":
                    async_exports.add(symbol)
    op_lines = [
        "# Sync-only operations required by tool hosts (direct tool-tree imports of forbidden families, host-mode scenario)",
        "schema: nogc-sync-only-ops-v1",
        f"git_rev: {rev}",
        "op |host, family, import_path, use_sites, symbols, async_equivalent|",
    ]
    for (host, fam, path), data in sorted(sync_ops.items(), key=lambda kv: (-kv[1]["count"], kv[0])):
        syms = sorted(data["symbols"])
        missing = [s for s in syms if s not in async_exports]
        op_lines.append(
            "    "
            + ", ".join(
                [
                    host,
                    fam,
                    sdn_escape(path),
                    str(data["count"]),
                    sdn_escape(" ".join(syms)[:220]),
                    ("missing:" + " ".join(missing)[:120]) if missing else "available",
                ]
            )
        )
    with open(os.path.join(out_dir, "sync_only_operations.sdn"), "w") as fh:
        fh.write("\n".join(op_lines) + "\n")

    sys.stderr.write(f"done: cross={len(cross)} hosts={len(HOST_ROOTS)} sync_ops={len(sync_ops)}\n")


if __name__ == "__main__":
    main()
