"""Independent Python oracle for the Plan A (#784) registry resolver slice.

Mirrors src/lib/nogc_sync_mut/package/resolver.spl semantics (SemVer 2.0.0
ordering, caret/tilde/range constraints, prerelease policy, preferred-lock
candidate promotion, version-desc/digest-asc deterministic ordering,
backtracking search with conflict collection, frozen replay validation) and
asserts the acceptance-matrix expectations that
test/01_unit/lib/nogc_sync_mut/package/resolver_graph_spec.spl encodes.

This oracle computes expected resolutions externally so host lanes without an
admitted runtime can still diff resolver behavior. Stdlib only; no network.

Usage: python test/fixtures/pkg/oracle_registry_resolver_plan_a.py
"""

import re
import sys

HASH_A = "sha256:" + "11" * 32
HASH_B = "sha256:" + "22" * 32
HASH_C = "sha256:" + "33" * 32


# ---------------------------------------------------------------------------
# SemVer 2.0.0 (mirrors semver.spl)
# ---------------------------------------------------------------------------

class Version:
    def __init__(self, major, minor, patch, prerelease=None):
        self.major = major
        self.minor = minor
        self.patch = patch
        self.prerelease = prerelease

    def core(self):
        return (self.major, self.minor, self.patch)

    def __str__(self):
        base = "%d.%d.%d" % self.core()
        if self.prerelease is not None:
            base += "-" + self.prerelease
        return base


def parse_version(text):
    if not text:
        return None
    version_part = text
    if "+" in version_part:
        version_part = version_part.split("+", 1)[0]
    prerelease = None
    if "-" in version_part:
        version_part, prerelease = version_part.split("-", 1)
        if not prerelease or any(seg == "" for seg in prerelease.split(".")):
            return None
    parts = version_part.split(".")
    if len(parts) != 3:
        return None
    nums = []
    for part in parts:
        if not part or not part.isdigit() or (len(part) > 1 and part[0] == "0"):
            return None
        nums.append(int(part))
    return Version(nums[0], nums[1], nums[2], prerelease)


def _is_digits(s):
    return s.isdigit() and s != ""


def _compare_prerelease(a, b):
    a_ids = a.split(".")
    b_ids = b.split(".")
    for a_id, b_id in zip(a_ids, b_ids):
        if a_id == b_id:
            continue
        a_num = _is_digits(a_id)
        b_num = _is_digits(b_id)
        if a_num and b_num:
            return 1 if int(a_id) > int(b_id) else -1
        if a_num:
            return -1
        if b_num:
            return 1
        return 1 if a_id > b_id else -1
    if len(a_ids) != len(b_ids):
        return 1 if len(a_ids) > len(b_ids) else -1
    return 0


def version_compare(a, b):
    if a.core() != b.core():
        return 1 if a.core() > b.core() else -1
    if a.prerelease is None and b.prerelease is None:
        return 0
    if a.prerelease is None:
        return 1
    if b.prerelease is None:
        return -1
    return _compare_prerelease(a.prerelease, b.prerelease)


def version_equal(a, b):
    return version_compare(a, b) == 0


def parse_constraint(text):
    text = text.strip()
    if text == "*":
        return ("any",)
    for op, key in (("^", "caret"), ("~", "tilde"), (">=", "ge"), (">", "gt"),
                    ("<=", "le"), ("<", "lt"), ("=", "exact")):
        if text.startswith(op):
            ver = parse_version(text[len(op):].strip())
            return None if ver is None else (key, ver)
    ver = parse_version(text)
    return None if ver is None else ("exact", ver)


def _prerelease_permitted(candidate, bound, allow_prerelease):
    if candidate.prerelease is None or allow_prerelease:
        return True
    return bound.prerelease is not None and candidate.core() == bound.core()


def satisfies(version, constraint, allow_prerelease):
    kind = constraint[0]
    if kind == "any":
        return version.prerelease is None or allow_prerelease
    if kind == "exact":
        return version_equal(version, constraint[1])
    if not _prerelease_permitted(version, constraint[1], allow_prerelease):
        return False
    if kind == "gt":
        return version_compare(version, constraint[1]) > 0
    if kind == "ge":
        return version_compare(version, constraint[1]) >= 0
    if kind == "lt":
        return version_compare(version, constraint[1]) < 0
    if kind == "le":
        return version_compare(version, constraint[1]) <= 0
    if kind == "caret":
        bound = constraint[1]
        if version_compare(version, bound) < 0:
            return False
        if bound.major == 0 and bound.minor == 0:
            return version.core() == bound.core()
        if bound.major == 0:
            return version.major == 0 and version.minor == bound.minor
        return version.major == bound.major
    if kind == "tilde":
        bound = constraint[1]
        return (version_compare(version, bound) >= 0
                and version.major == bound.major and version.minor == bound.minor)
    raise AssertionError("unknown constraint kind " + kind)


# ---------------------------------------------------------------------------
# Resolver model (mirrors resolver.spl)
# ---------------------------------------------------------------------------

class Release:
    def __init__(self, name, version, checksum, yanked=False, deps=None):
        self.name = name
        self.version = version
        self.checksum = checksum
        self.yanked = yanked
        self.deps = deps or []  # [(name, constraint_text)]

    def lockable_error(self):
        if self.name == "":
            return "Un-lockable package descriptor: empty name"
        if not valid_checksum(self.checksum):
            return ("Un-lockable package '%s@%s': invalid or missing checksum '%s'"
                    % (self.name, self.version, self.checksum))
        return None


def valid_checksum(checksum):
    if not checksum.startswith("sha256:") or len(checksum) != 71:
        return False
    return all(ch in "0123456789abcdefABCDEF" for ch in checksum[7:])


class Options:
    def __init__(self, allow_prerelease=False, allow_yanked=False, max_steps=2048):
        self.allow_prerelease = allow_prerelease
        self.allow_yanked = allow_yanked
        self.max_steps = max_steps


def sort_releases_desc(releases):
    # Selection sort mirroring _sort_releases_desc: version desc, digest asc.
    out = list(releases)
    n = len(out)
    for i in range(n):
        for j in range(i + 1, n):
            precedence = version_compare(out[j].version, out[i].version)
            if precedence > 0 or (precedence == 0 and out[j].checksum < out[i].checksum):
                out[i], out[j] = out[j], out[i]
    return out


def ordered_candidates(name, constraint, catalog, preferred_lock, options):
    all_releases = sort_releases_desc(catalog.get(name, []))
    if not all_releases:
        return [], "Package '%s' not found in registry catalog" % name
    preferred_ver = None
    if preferred_lock is not None:
        locked = preferred_lock.get(name)
        if locked is not None:
            preferred_ver = locked[0]
    preferred_list = []
    rest_list = []
    rejection_reason = ""
    for rel in all_releases:
        if rel.yanked and not options.allow_yanked:
            if rejection_reason == "":
                rejection_reason = "only yanked releases exist for '%s'" % name
            continue
        if not satisfies(rel.version, constraint, options.allow_prerelease):
            continue
        lock_err = rel.lockable_error()
        if lock_err is not None:
            rejection_reason = lock_err
            continue
        if preferred_ver is not None and version_equal(rel.version, preferred_ver):
            preferred_list.append(rel)
        else:
            rest_list.append(rel)
    combined = preferred_list + rest_list
    if not combined:
        if rejection_reason != "":
            return [], rejection_reason
        return [], "No version of '%s' satisfies constraint" % name
    return combined, ""


def constraint_to_text(constraint):
    kind = constraint[0]
    if kind == "any":
        return "*"
    op = {"caret": "^", "tilde": "~", "ge": ">=", "gt": ">",
          "le": "<=", "lt": "<", "exact": ""}[kind]
    return op + str(constraint[1])


class SolverState:
    def __init__(self):
        self.selected = {}
        self.steps = 0
        self.last_conflict = ""
        self.conflicts = []


def record_conflict(state, msg):
    state.last_conflict = msg
    if msg not in state.conflicts:
        state.conflicts.append(msg)


def trail_contains(trail, target):
    return target in trail


def solve_recursive(queue, idx, catalog, preferred_lock, options, state):
    if state.steps >= options.max_steps:
        record_conflict(state, "Dependency resolution work bound exceeded (%d steps)"
                        % options.max_steps)
        return False
    state.steps += 1
    if idx >= len(queue):
        return True
    parent, dep_name, dep_constraint, trail = queue[idx]
    if dep_name == "":
        record_conflict(state, "Dependency with empty package name from '%s'" % parent)
        return False
    if trail_contains(trail, dep_name):
        record_conflict(state, "Dependency cycle detected: " + " -> ".join(trail + [dep_name]))
        return False
    if dep_name in state.selected:
        chosen = state.selected[dep_name]
        if not satisfies(chosen.version, dep_constraint, options.allow_prerelease):
            record_conflict(state, "Version conflict for '%s': '%s' incompatible with already selected %s"
                            % (dep_name, parent, chosen.version))
            return False
        return solve_recursive(queue, idx + 1, catalog, preferred_lock, options, state)
    candidates, cand_err = ordered_candidates(dep_name, dep_constraint, catalog,
                                              preferred_lock, options)
    if not candidates:
        record_conflict(state, "Cannot resolve '%s' required by '%s': %s"
                        % (dep_name, parent, cand_err))
        return False
    snapshot = dict(state.selected)
    for cand in candidates:
        state.selected = dict(snapshot)
        state.selected[dep_name] = cand
        next_queue = list(queue)
        next_trail = trail + [dep_name]
        for child_name, child_constraint in cand.deps:
            next_queue.append(("%s@%s" % (dep_name, cand.version), child_name,
                               child_constraint, next_trail))
        if solve_recursive(next_queue, idx + 1, catalog, preferred_lock, options, state):
            return True
    state.selected = snapshot
    return False


def resolve_graph(root_deps, catalog, preferred_lock, options):
    state = SolverState()
    queue = [("app", name, constraint, ["app"]) for name, constraint in root_deps]
    ok = solve_recursive(queue, 0, catalog, preferred_lock, options, state)
    if not ok:
        if not state.conflicts:
            record_conflict(state, "Unresolvable dependency graph")
        return None, state.conflicts
    return state.selected, []


def resolve_frozen(root_deps, catalog, lock, allow_yanked=False):
    """Frozen replay; returns (selected, conflicts). Mirrors resolve_frozen_lockfile."""
    visited = {}
    queue = [("app", name, constraint, ["app"]) for name, constraint in root_deps]
    idx = 0
    while idx < len(queue):
        parent, dep_name, dep_constraint, trail = queue[idx]
        idx += 1
        if dep_name in trail:
            return None, ["Frozen replay cycle detected: " + " -> ".join(trail + [dep_name])]
        if dep_name not in lock:
            return None, ["Frozen lockfile missing required package '%s' (required by '%s')"
                          % (dep_name, parent)]
        locked_version, locked_checksum = lock[dep_name]
        if not satisfies(locked_version, dep_constraint, False):
            return None, ["Frozen package '%s@%s' violates constraint from '%s'"
                          % (dep_name, locked_version, parent)]
        rel = None
        for candidate in catalog.get(dep_name, []):
            if version_equal(candidate.version, locked_version):
                rel = candidate
        if rel is None:
            return None, ["Frozen package '%s@%s' not found in registry catalog"
                          % (dep_name, locked_version)]
        if rel.yanked and not allow_yanked:
            return None, ["Frozen package '%s@%s' is yanked" % (dep_name, locked_version)]
        if rel.checksum != locked_checksum:
            return None, ["Frozen checksum mismatch for '%s@%s'" % (dep_name, locked_version)]
        if dep_name not in visited:
            visited[dep_name] = rel
            for child_name, child_constraint in rel.deps:
                if child_name not in lock:
                    return None, ["Frozen lockfile missing transitive dependency '%s' of '%s'"
                                  % (child_name, dep_name)]
                queue.append(("%s@%s" % (dep_name, locked_version), child_name,
                              child_constraint, trail + [dep_name]))
    if len(visited) != len(lock):
        return None, ["Frozen lockfile contains unreferenced extra packages"]
    return visited, []


# ---------------------------------------------------------------------------
# Acceptance matrix expectations (mirror the new resolver_graph_spec cases)
# ---------------------------------------------------------------------------

FAILURES = []


def check(label, condition, detail=""):
    if condition:
        print("PASS: %s" % label)
    else:
        print("FAIL: %s %s" % (label, detail))
        FAILURES.append(label)


def constraint(text):
    parsed = parse_constraint(text)
    assert parsed is not None, "bad fixture constraint " + text
    return parsed


def release(name, version, checksum, yanked=False, deps=None):
    parsed = parse_version(version)
    assert parsed is not None, "bad fixture version " + version
    return Release(name, parsed, checksum, yanked,
                   [(dep, constraint(con)) for dep, con in (deps or [])])


def scenario_conflicts():
    """Every violated constraint edge is collected and reported."""
    catalog = {
        "c": [release("c", "1.0.0", HASH_A, deps=[("x", "^2.0.0")])],
        "e": [release("e", "1.0.0", HASH_B, deps=[("x", "=2.5.0")])],
        "x": [release("x", "1.0.0", HASH_C), release("x", "2.0.0", HASH_A)],
    }
    root = [("x", constraint("*")), ("c", constraint("^1.0.0")), ("e", constraint("^1.0.0"))]
    selected, conflicts = resolve_graph(root, catalog, None, Options())
    check("conflict: resolution fails", selected is None)
    check("conflict: both violated edges reported", conflicts == [
        "Version conflict for 'x': 'e@1.0.0' incompatible with already selected 2.0.0",
        "Version conflict for 'x': 'c@1.0.0' incompatible with already selected 1.0.0",
    ], repr(conflicts))


def scenario_tie_break():
    """Equal-version ties break by ascending digest; replay is order-invariant."""
    root = [("lib", constraint("^1.0.0"))]
    r_c = release("lib", "1.0.0", HASH_C)
    r_a = release("lib", "1.0.0", HASH_A)
    r_b = release("lib", "0.9.0", HASH_B)
    first, conflicts = resolve_graph(root, {"lib": [r_c, r_a, r_b]}, None, Options())
    check("tie-break: resolution succeeds", conflicts == [])
    check("tie-break: ascending digest wins", first["lib"].checksum == HASH_A,
          first["lib"].checksum)
    second, conflicts2 = resolve_graph(root, {"lib": [r_b, r_a, r_c]}, None, Options())
    check("tie-break: replay succeeds", conflicts2 == [])
    check("tie-break: replay selects identical digest",
          second["lib"].checksum == first["lib"].checksum)


def scenario_prerelease():
    """allow_prerelease gates prerelease candidates on transitive edges."""
    catalog = {"pre": [release("pre", "1.0.0-rc.1", HASH_A),
                       release("pre", "1.0.0-rc.2", HASH_B),
                       release("pre", "0.9.0", HASH_C)]}
    root = [("pre", constraint("*"))]
    strict, _ = resolve_graph(root, catalog, None, Options())
    check("prerelease: strict selects stable", str(strict["pre"].version) == "0.9.0")
    preview, _ = resolve_graph(root, catalog, None, Options(allow_prerelease=True))
    check("prerelease: preview selects highest rc",
          str(preview["pre"].version) == "1.0.0-rc.2")


def scenario_frozen_replay():
    """Frozen replay passes on match and refuses checksum drift or yanked."""
    web = release("web", "1.2.0", HASH_A, deps=[("tls", "^2.0.0")])
    tls = release("tls", "2.1.0", HASH_B)
    catalog = {"web": [web], "tls": [tls]}
    root = [("web", constraint("^1.0.0"))]
    selected, conflicts = resolve_graph(root, catalog, None, Options())
    check("frozen: solve succeeds", conflicts == [])
    lock = {name: (rel.version, rel.checksum) for name, rel in selected.items()}
    replay, replay_conflicts = resolve_frozen(root, catalog, lock)
    check("frozen: replay passes", replay is not None and replay_conflicts == [])
    drift_tls = release("tls", "2.1.0", HASH_C)
    drift, drift_conflicts = resolve_frozen(root, {"web": [web], "tls": [drift_tls]}, lock)
    check("frozen: checksum drift refused",
          drift is None and drift_conflicts == ["Frozen checksum mismatch for 'tls@2.1.0'"],
          repr(drift_conflicts))
    yanked_tls = release("tls", "2.1.0", HASH_B, yanked=True)
    yanked, yanked_conflicts = resolve_frozen(root, {"web": [web], "tls": [yanked_tls]}, lock)
    check("frozen: yanked refused",
          yanked is None and yanked_conflicts == ["Frozen package 'tls@2.1.0' is yanked"],
          repr(yanked_conflicts))


def scenario_unlockable():
    """Un-lockable descriptors and yanked-only catalogs are refused."""
    bad = {"badpkg": [release("badpkg", "1.0.0", "sha256:not-a-valid-hex-digest")]}
    selected, conflicts = resolve_graph([("badpkg", constraint("^1.0.0"))], bad, None, Options())
    check("un-lockable: invalid checksum refused",
          selected is None and len(conflicts) == 1 and "Un-lockable" in conflicts[0],
          repr(conflicts))
    yanked_only = {"gone": [release("gone", "1.0.0", HASH_A, yanked=True)]}
    selected2, conflicts2 = resolve_graph([("gone", constraint("*"))], yanked_only, None, Options())
    check("un-lockable: yanked-only refused",
          selected2 is None and len(conflicts2) == 1 and "yanked" in conflicts2[0],
          repr(conflicts2))


def scenario_regression_anchor():
    """Ex5/6 anchor: preferred-lock inputs (Some/None) preserve lock stability."""
    catalog = {
        "http": [release("http", "1.1.0", HASH_A), release("http", "1.1.5", HASH_A),
                 release("http", "1.3.0", HASH_B), release("http", "2.0.0", HASH_C)],
        "log": [release("log", "1.0.0", HASH_A), release("log", "1.2.0", HASH_B)],
    }
    root = [("http", constraint("*")), ("log", constraint("^1.0.0"))]
    none_sel, none_conf = resolve_graph(root, catalog, None, Options())
    check("anchor: nil preferred lock resolves", none_conf == [])
    check("anchor: nil preferred lock picks latest",
          str(none_sel["http"].version) == "2.0.0")
    prior = {"http": (parse_version("1.1.0"), HASH_A), "log": (parse_version("1.0.0"), HASH_A)}
    pref_sel, pref_conf = resolve_graph(root, catalog, prior, Options())
    check("anchor: Some preferred lock resolves", pref_conf == [])
    check("anchor: preferred lock versions retained",
          str(pref_sel["http"].version) == "1.1.0"
          and str(pref_sel["log"].version) == "1.0.0",
          "%s %s" % (pref_sel["http"].version, pref_sel["log"].version))


def main():
    scenario_conflicts()
    scenario_tie_break()
    scenario_prerelease()
    scenario_frozen_replay()
    scenario_unlockable()
    scenario_regression_anchor()
    if FAILURES:
        print("ORACLE: FAIL (%d case(s): %s)" % (len(FAILURES), ", ".join(FAILURES)))
        return 1
    print("ORACLE: PASS (all Plan A resolver matrix cases)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
