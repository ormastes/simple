# registry_graph_resolver_spec

> Evidence class: source-contract. These unit scenarios construct typed host and sidecar fixtures without network or artifact activation. The repeated-declaration cases check that sidecar metadata is preserved and that solving and frozen reconstruction share one canonical edge representation.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 33 | 33 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# registry_graph_resolver_spec

Evidence class: source-contract. These unit scenarios construct typed host and sidecar fixtures without network or artifact activation. The repeated-declaration cases check that sidecar metadata is preserved and that solving and frozen reconstruction share one canonical edge representation.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/03_plan/agent_tasks/simple_registry_package_distribution.md |
| Plan | doc/03_plan/agent_tasks/simple_registry_package_distribution.md |
| Design | doc/05_design/infra/simple_registry_package_distribution.md |
| Research | N/A |
| Source | `test/01_unit/app/pkg/registry_graph_resolver_spec.spl` |
| Updated | 2026-12-03 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Evidence class: source-contract. These unit scenarios construct typed host and
sidecar fixtures without network or artifact activation. The repeated-declaration
cases check that sidecar metadata is preserved and that solving and frozen
reconstruction share one canonical edge representation.

## Examples

Select this exact spec to exercise the dependency resolver with in-memory
sidecars and lock bytes. A separate signed-install integration suite verifies
the external authentication and activation path. Expected results below do
not establish executable qualification.

**Requirements:** doc/03_plan/agent_tasks/simple_registry_package_distribution.md
**Plan:** doc/03_plan/agent_tasks/simple_registry_package_distribution.md
**Design:** doc/05_design/infra/simple_registry_package_distribution.md
**Research:** N/A

## Scenarios

### bounded pure registry graph resolution

#### retains the exact root when its declared dependency list is empty

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val root = graph_root()
val graph = graph_or_fail(solve_graph_fixture(root, []))
expect(graph.nodes.len()).to_equal(1)
expect(graph.edges.len()).to_equal(0)
expect(graph.root.artifact.sha256).to_equal(GRAPH_DIGEST)
expect(graph_version(graph, "@test/root")).to_equal("1.0.0")
```

</details>

#### intersects a diamond globally and emits one shared dependency

<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val root = graph_root([graph_dependency("@test/a", "*"), graph_dependency("@test/b", "*")])
val a = graph_release("@test/a", "1.0.0", [graph_dependency("@test/core", "^1.0.0")])
val b = graph_release("@test/b", "1.0.0", [graph_dependency("@test/core", ">=1.5.0 <2.0.0")])
val graph = graph_or_fail(solve_graph_fixture(root, [a, graph_release("@test/core", "2.0.0"), b,
    graph_release("@test/core", "1.2.0"), graph_release("@test/core", "1.5.0")]))
expect(graph.nodes.len()).to_equal(4)
expect(graph.edges.len()).to_equal(4)
expect(graph_version(graph, "@test/core")).to_equal("1.5.0")
expect(graph.nodes[0].identity.name).to_equal("@test/a")
expect(graph.nodes[3].identity.name).to_equal("@test/root")
```

</details>

#### backtracks from the highest candidate when its dependencies conflict

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val root = graph_root([graph_dependency("@test/a", "*"), graph_dependency("@test/b", "*")])
val high = graph_release("@test/a", "2.0.0", [graph_dependency("@test/core", "^2.0.0")])
val low = graph_release("@test/a", "1.0.0", [graph_dependency("@test/core", "^1.0.0")])
val b = graph_release("@test/b", "1.0.0", [graph_dependency("@test/core", "^1.0.0")])
val graph = graph_or_fail(solve_graph_fixture(root, [high, low, b, graph_release("@test/core", "1.0.0"),
    graph_release("@test/core", "2.0.0")]))
expect(graph_version(graph, "@test/a")).to_equal("1.0.0")
expect(graph_version(graph, "@test/core")).to_equal("1.0.0")
```

</details>

#### rejects a later constraint that conflicts with an already selected version

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val root = graph_root([graph_dependency("@test/a", "*"), graph_dependency("@test/z", "*")])
val a = graph_release("@test/a", "1.0.0", [graph_dependency("@test/core", "^1.0.0")])
val z = graph_release("@test/z", "1.0.0", [graph_dependency("@test/core", "^2.0.0")])
val reason = graph_refusal(solve_graph_fixture(root, [a, z, graph_release("@test/core", "1.0.0")]))
expect(reason).to_contain("@test/z@1.0.0")
expect(reason).to_contain("requires @test/core ^2.0.0")
expect(reason).to_contain("selected 1.0.0")
```

</details>

#### terminates cycles with one selected version per package

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val root = graph_root([graph_dependency("@test/a", "*")])
val a = graph_release("@test/a", "1.0.0", [graph_dependency("@test/b", "^1.0.0")])
val b = graph_release("@test/b", "1.1.0", [graph_dependency("@test/a", "^1.0.0")])
val graph = graph_or_fail(solve_graph_fixture(root, [a, b]))
expect(graph.nodes.len()).to_equal(3)
expect(graph.edges.len()).to_equal(3)
```

</details>

#### checks cycles back to the exact root instead of upgrading it

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val root = graph_root([graph_dependency("@test/a", "*")])
val incompatible = graph_release("@test/a", "1.0.0", [graph_dependency("@test/root", "^2.0.0", "app")])
val alternate_root = graph_release("@test/root", "2.0.0", [], "app")
val reason = graph_refusal(solve_graph_fixture(root, [incompatible, alternate_root]))
expect(reason).to_contain("selected 1.0.0")
val compatible = graph_release("@test/a", "1.0.0", [graph_dependency("@test/root", "^1.0.0", "app")])
expect(graph_or_fail(solve_graph_fixture(root, [compatible])).nodes.len()).to_equal(2)
```

</details>

#### ignores target-conditioned edges only when the current host is excluded

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val root = graph_root([graph_dependency("@test/native", "*"),
    graph_dependency("@test/foreign", "*", "library", "distribution", ["aarch64-apple-darwin"], "other.authority"),
    graph_dependency("@test/compiler", "*", "compiler", "distribution", ["aarch64-apple-darwin"])])
val graph = graph_or_fail(solve_graph_fixture(root, [graph_release("@test/native", "1.0.0")]))
expect(graph.nodes.len()).to_equal(2)
expect(graph.edges.len()).to_equal(1)
```

</details>

#### rejects active foreign authority edges and foreign catalog entries

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val root = graph_root([graph_dependency("@test/a", "*", "library", "distribution", [], "other.authority")])
expect(graph_refusal(solve_graph_fixture(root, []))).to_contain("foreign authority")
val foreign = graph_release("@test/a", "1.0.0", [], "library", GRAPH_HOST, GRAPH_DIGEST, "other.authority")
expect(graph_refusal(solve_graph_fixture(graph_root(), [foreign]))).to_contain("foreign authority")
```

</details>

#### requires an explicit phase contract for compiler dependencies

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val root = graph_root([graph_dependency("@test/compiler", "*", "compiler")])
expect(graph_refusal(solve_graph_fixture(root, []))).to_contain("explicit phase contract")
```

</details>

#### refuses divergent kind or role requirements in the same linkage domain

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val roles = graph_root([graph_dependency("@test/a", "*"), graph_dependency("@test/a", "*", "library", "sdk")])
expect(graph_refusal(solve_graph_fixture(roles, []))).to_contain("divergent kind/role")
val kinds = graph_root([graph_dependency("@test/a", "*"), graph_dependency("@test/a", "*", "tool")])
expect(graph_refusal(solve_graph_fixture(kinds, []))).to_contain("divergent kind/role")
```

</details>

#### uses the existing variant selector to skip incompatible hosts

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val root = graph_root([graph_dependency("@test/a", "*")])
val high = graph_release("@test/a", "2.0.0", [], "library", "x86_64-unknown-linux-gnu")
val low = graph_release("@test/a", "1.0.0")
expect(graph_version(graph_or_fail(solve_graph_fixture(root, [high, low])), "@test/a")).to_equal("1.0.0")
```

</details>

#### is independent of catalog arrival order including equal-precedence build metadata

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val root = graph_root([graph_dependency("@test/a", "*")])
val a = graph_release("@test/a", "1.0.0+a")
val z = graph_release("@test/a", "1.0.0+z")
val older = graph_release("@test/a", "0.9.0")
val first = graph_or_fail(solve_graph_fixture(root, [z, older, a]))
val second = graph_or_fail(solve_graph_fixture(root, [a, z, older]))
expect(graph_version(first, "@test/a")).to_equal("1.0.0+a")
expect(graph_version(second, "@test/a")).to_equal(graph_version(first, "@test/a"))
```

</details>

#### preserves prerelease opt-in semantics from the shared version owner

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val preview = graph_release("@test/a", "1.0.0-rc.1")
expect(graph_failed(solve_graph_fixture(graph_root([graph_dependency("@test/a", "*")]), [preview]))).to_be(true)
val requested = graph_root([graph_dependency("@test/a", "^1.0.0-rc.1")])
expect(graph_version(graph_or_fail(solve_graph_fixture(requested, [preview])), "@test/a")).to_equal("1.0.0-rc.1")
```

</details>

#### rejects conflicting immutable release bindings

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val root = graph_root([graph_dependency("@test/a", "*")])
val original = graph_release("@test/a", "1.0.0")
val different = graph_release("@test/a", "1.0.0", [], "library", GRAPH_HOST, GRAPH_OTHER_DIGEST)
expect(graph_refusal(solve_graph_fixture(root, [original, different]))).to_contain("conflicting sidecar digests")
```

</details>

#### should preserve signed declarations that contain a repeated dependency

- Declare the same dependency twice
- Encode and decode the sidecar declarations without dropping signed bytes
   - Expected: decoded.len() equals `2`
   - Expected: decoded[0].constraint equals `^1.0.0`
   - Expected: decoded[1].constraint equals `^1.0.0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Declare the same dependency twice")
val dependency = graph_dependency("@test/a", "^1.0.0")
val encoded = encode_registry_dependencies([dependency, dependency]).unwrap()
val record = SdnValue.Dict({"dependencies": encoded})
step("Encode and decode the sidecar declarations without dropping signed bytes")
val decoded = decode_registry_dependencies(record).unwrap()
expect(decoded.len()).to_equal(2)
expect(decoded[0].constraint).to_equal("^1.0.0")
expect(decoded[1].constraint).to_equal("^1.0.0")
```

</details>

#### should record repeated active transitive declarations as one canonical lock edge

- Prepare a typed sidecar fixture whose candidate repeats a dependency
- Resolve all declarations and encode a unique lock edge for each constraint
   - Expected: graph.nodes.len() equals `3`
   - Expected: graph.edges.len() equals `2`
   - Expected: encode_registry_graph_lock(graph, GRAPH_DIGEST).is_ok() is true
- Reconstruct the raw declaration list supplied to frozen replay
   - Expected: encode_registry_graph_lock(replay_graph, GRAPH_DIGEST).unwrap() equals `encode_registry_graph_lock(graph, GRAPH_DIGEST).unwrap()`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Prepare a typed sidecar fixture whose candidate repeats a dependency")
val dependency = graph_dependency("@test/core", "1.0.0")
val root_dep = graph_dependency("@test/a", "1.0.0")
val root = graph_root([root_dep, root_dep])
val repeated = graph_release("@test/a", "1.0.0", [dependency, dependency])
val core = graph_release("@test/core", "1.0.0")
step("Resolve all declarations and encode a unique lock edge for each constraint")
val graph = graph_or_fail(solve_graph_fixture(root, [repeated, core]))
expect(graph.nodes.len()).to_equal(3)
expect(graph.edges.len()).to_equal(2)
expect(encode_registry_graph_lock(graph, GRAPH_DIGEST).is_ok()).to_equal(true)
step("Reconstruct the raw declaration list supplied to frozen replay")
val root_edge = PackageRegistryGraphEdge(source: root.artifacts.identity, dependency: root_dep)
val transitive_edge = PackageRegistryGraphEdge(source: repeated.artifacts.identity, dependency: dependency)
val replay_edges = _graph_distinct_edges([root_edge, root_edge, transitive_edge, transitive_edge])
val replay_graph = PackageRegistryGraph(root: graph.root, nodes: graph.nodes, edges: replay_edges)
expect(encode_registry_graph_lock(replay_graph, GRAPH_DIGEST).unwrap()).to_equal(encode_registry_graph_lock(graph, GRAPH_DIGEST).unwrap())
```

</details>

#### should retain distinct constraints that bind the same package in one canonical graph lock

- Declare compatible but different constraints on a shared dependency
- Resolve all constraints and encode the exact selected graph
   - Expected: graph_version(graph, "@test/core") equals `1.5.0`
   - Expected: graph.edges.len() equals `3`
   - Expected: encode_registry_graph_lock(graph, GRAPH_DIGEST).is_ok() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Declare compatible but different constraints on a shared dependency")
val lower = graph_dependency("@test/core", ">=1.0.0")
val upper = graph_dependency("@test/core", "<2.0.0")
val root = graph_root([graph_dependency("@test/a", "1.0.0")])
val a = graph_release("@test/a", "1.0.0", [lower, upper])
val core = graph_release("@test/core", "1.5.0")
step("Resolve all constraints and encode the exact selected graph")
val graph = graph_or_fail(solve_graph_fixture(root, [a, core]))
expect(graph_version(graph, "@test/core")).to_equal("1.5.0")
expect(graph.edges.len()).to_equal(3)
expect(encode_registry_graph_lock(graph, GRAPH_DIGEST).is_ok()).to_equal(true)
```

</details>

#### should retain a shared declaration from two different source packages

- Declare the same shared constraint from both sides of a diamond
- Keep each source-to-target edge while resolving one version
   - Expected: graph.nodes.len() equals `4`
   - Expected: graph.edges.len() equals `4`
   - Expected: graph.edges[0].source.name equals `@test/a`
   - Expected: graph.edges[1].source.name equals `@test/b`
   - Expected: encode_registry_graph_lock(graph, GRAPH_DIGEST).is_ok() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Declare the same shared constraint from both sides of a diamond")
val dependency = graph_dependency("@test/core", "1.0.0")
val root = graph_root([graph_dependency("@test/a", "1.0.0"), graph_dependency("@test/b", "1.0.0")])
val a = graph_release("@test/a", "1.0.0", [dependency, dependency])
val b = graph_release("@test/b", "1.0.0", [dependency, dependency])
val core = graph_release("@test/core", "1.0.0")
step("Keep each source-to-target edge while resolving one version")
val graph = graph_or_fail(solve_graph_fixture(root, [b, core, a]))
expect(graph.nodes.len()).to_equal(4)
expect(graph.edges.len()).to_equal(4)
expect(graph.edges[0].source.name).to_equal("@test/a")
expect(graph.edges[1].source.name).to_equal("@test/b")
expect(encode_registry_graph_lock(graph, GRAPH_DIGEST).is_ok()).to_equal(true)
```

</details>

#### should preserve the resolver's single host profile and epoch in an exact graph lock

- Resolve a release graph and round-trip its canonical lock
   - Expected: decoded.graph.nodes.len() equals `2`
   - Expected: encode_registry_graph_lock(decoded.graph, GRAPH_DIGEST).unwrap() equals `lock_bytes`
- Refuse selected dependency artifacts from a different host profile or compatibility epoch


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Resolve a release graph and round-trip its canonical lock")
val dependency = graph_dependency("@test/library", "1.0.0", "library", "distribution", [GRAPH_HOST])
val root = graph_root([dependency])
val library = graph_release("@test/library", "1.0.0")
val graph = graph_or_fail(solve_graph_fixture(root, [library]))
val lock_bytes = encode_registry_graph_lock(graph, GRAPH_DIGEST).unwrap()
val decoded = decode_registry_graph_lock(lock_bytes, GRAPH_DIGEST).unwrap()
expect(decoded.graph.nodes.len()).to_equal(2)
expect(encode_registry_graph_lock(decoded.graph, GRAPH_DIGEST).unwrap()).to_equal(lock_bytes)
step("Refuse selected dependency artifacts from a different host profile or compatibility epoch")
for variant in [graph_variant("x86_64-unknown-linux-gnu"), graph_variant(GRAPH_HOST, "distribution", "debug"),
        graph_variant(GRAPH_HOST, "distribution", "release", 4)]:
    val changed = PackageArchiveSelection(identity: library.artifacts.identity,
        sidecar_sha256: library.artifacts.sidecar_sha256,
        artifact: PackageArchiveCandidate(variant: variant, sha256: GRAPH_DIGEST, length: 1234))
    val incompatible = PackageRegistryGraph(root: graph.root, nodes: [graph.root, changed], edges: graph.edges)
    expect(graph_lock_refusal(incompatible)).to_contain("root host, profile or package epoch")
```

</details>

#### should refuse lock edges that the ordinary resolver cannot activate

- Check that an edge for a different host cannot justify a reachable locked node
- Check that an exact compiler artifact cannot imply an undeclared dependency phase


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Check that an edge for a different host cannot justify a reachable locked node")
val root = graph_root()
val selected = graph_root_selection(root)
val library = graph_release("@test/library", "1.0.0")
val library_node = PackageArchiveSelection(identity: library.artifacts.identity,
    sidecar_sha256: library.artifacts.sidecar_sha256, artifact: library.artifacts.candidates[0])
val inactive = graph_dependency("@test/library", "1.0.0", "library", "distribution", ["x86_64-unknown-linux-gnu"])
val inactive_edge = PackageRegistryGraphEdge(source: selected.identity, dependency: inactive)
val inactive_graph = PackageRegistryGraph(root: selected, nodes: [selected, library_node], edges: [inactive_edge])
expect(graph_lock_refusal(inactive_graph)).to_contain("inactive dependency")
step("Check that an exact compiler artifact cannot imply an undeclared dependency phase")
val compiler = graph_release("@test/compiler", "1.0.0", [], "compiler")
val compiler_phase = PackageDescriptorPhase(schema: "simple-phase/1", number: 3)
val compiler_node = PackageArchiveSelection(identity: compiler.artifacts.identity,
    sidecar_sha256: compiler.artifacts.sidecar_sha256,
    artifact: PackageArchiveCandidate(variant: graph_variant(GRAPH_HOST, "distribution", "release", 3, Some(compiler_phase)),
        sha256: GRAPH_DIGEST, length: 1234))
val compiler_edge = PackageRegistryGraphEdge(source: selected.identity,
    dependency: graph_dependency("@test/compiler", "1.0.0", "compiler"))
val compiler_graph = PackageRegistryGraph(root: selected, nodes: [selected, compiler_node], edges: [compiler_edge])
expect(graph_lock_refusal(compiler_graph)).to_contain("explicit phase contract")
```

</details>

#### refuses ambiguous variants rather than silently choosing a lower release

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val root = graph_root([graph_dependency("@test/a", "*")])
val ordinary = graph_release("@test/a", "2.0.0")
val first = ordinary.artifacts.candidates[0]
val second = PackageArchiveCandidate(variant: first.variant, sha256: GRAPH_OTHER_DIGEST, length: 1234)
val ambiguous = PackageReleaseSidecar(artifacts: PackageReleaseArtifacts(identity: ordinary.artifacts.identity,
    sidecar_sha256: ordinary.artifacts.sidecar_sha256, candidates: [first, second], dependency_free: true), dependencies: [])
val reason = graph_refusal(solve_graph_fixture(root, [ambiguous, graph_release("@test/a", "1.0.0")]))
expect(reason).to_contain("ambiguous variants")
```

</details>

#### checks the exact root archive binding before searching

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val root = graph_root()
val selected = graph_root_selection(root)
val changed = PackageArchiveSelection(identity: selected.identity, sidecar_sha256: selected.sidecar_sha256,
    artifact: PackageArchiveCandidate(variant: selected.artifact.variant, sha256: GRAPH_OTHER_DIGEST, length: 1234))
expect(graph_refusal(solve_registry_package_graph(changed, root, [], graph_host()))).to_contain("Root exact archive plan")
```

</details>

#### bounds catalog size before exploring candidates

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var too_many: [PackageReleaseSidecar] = []
for index in 0..513:
    too_many.push(graph_release("@test/a", "1.0.0"))
expect(graph_refusal(solve_graph_fixture(graph_root(), too_many))).to_contain("512-release limit")
```

</details>

#### resolves a wide catalog without charging every release to each name's sort

<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var dependencies: [PackageRegistryDependency] = []
var candidates: [PackageReleaseSidecar] = []
for index in 0..80:
    val name = "@test/library{index}"
    dependencies.push(graph_dependency(name, "1.0.0"))
    for patch in 0..6:
        candidates.push(graph_release(name, "1.0.{patch}"))
val graph = graph_or_fail(solve_graph_fixture(graph_root(dependencies), candidates))
expect(graph.nodes.len()).to_equal(81)
expect(graph.edges.len()).to_equal(80)
expect(graph_version(graph, "@test/library79")).to_equal("1.0.0")
```

</details>

### compatible graph lock preferences

#### backtracks from an oversized preferred closure without relaxing the graph limit

- construct a preferred release requiring 127 distinct leaf nodes
- solve the exact root using the preferred high version as a hint
   - Expected: graph.nodes.len() equals `2`
   - Expected: graph_version(graph, "@test/a") equals `1.0.0`
   - Expected: graph.edges.len() equals `1`
- remove the smaller candidate and require explicit node-limit refusal


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("construct a preferred release requiring 127 distinct leaf nodes")
val root = graph_root([graph_dependency("@test/a", "*")])
var dependencies: [PackageRegistryDependency] = []
var leaves: [PackageReleaseSidecar] = []
for index in 0..127:
    val name = "@test/leaf{index}"
    dependencies.push(graph_dependency(name, "1.0.0"))
    leaves.push(graph_release(name, "1.0.0"))
val large = graph_release("@test/a", "2.0.0", dependencies)
val small = graph_release("@test/a", "1.0.0")
var candidates = [small, large]
for leaf in leaves:
    candidates.push(leaf)
step("solve the exact root using the preferred high version as a hint")
val graph = graph_or_fail(solve_registry_package_graph(graph_root_selection(root), root,
    candidates, graph_host(), [graph_root_selection(large)]))
expect(graph.nodes.len()).to_equal(2)
expect(graph_version(graph, "@test/a")).to_equal("1.0.0")
expect(graph.edges.len()).to_equal(1)
step("remove the smaller candidate and require explicit node-limit refusal")
var only_large = [large]
for leaf in leaves:
    only_large.push(leaf)
expect(graph_refusal(solve_graph_fixture(root, only_large))).to_contain("128-node limit")
```

</details>

#### counts distinct required names at the exact 128-node boundary

- construct a release with 126 distinct leaves and a repeated declaration
- resolve within the exact node limit and deduplicate the repeated graph edge
   - Expected: graph.nodes.len() equals `128`
   - Expected: graph.edges.len() equals `127`
   - Expected: graph_version(graph, "@test/leaf125") equals `1.0.0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("construct a release with 126 distinct leaves and a repeated declaration")
val root = graph_root([graph_dependency("@test/a", "*")])
var dependencies: [PackageRegistryDependency] = []
var candidates: [PackageReleaseSidecar] = []
for index in 0..126:
    val name = "@test/leaf{index}"
    dependencies.push(graph_dependency(name, "1.0.0"))
    candidates.push(graph_release(name, "1.0.0"))
dependencies.push(graph_dependency("@test/leaf0", "1.0.0"))
candidates.push(graph_release("@test/a", "1.0.0", dependencies))
step("resolve within the exact node limit and deduplicate the repeated graph edge")
val graph = graph_or_fail(solve_graph_fixture(root, candidates))
expect(graph.nodes.len()).to_equal(128)
expect(graph.edges.len()).to_equal(127)
expect(graph_version(graph, "@test/leaf125")).to_equal("1.0.0")
```

</details>

#### retains exact compatible locked nodes, independently of catalog arrival order

- resolve the previous graph
- add newer authenticated releases and solve with prior exact selections
   - Expected: graph_version(first, "@test/a") equals `1.0.0`
   - Expected: graph_version(first, "@test/b") equals `1.0.0`
   - Expected: graph_version(second, "@test/a") equals `1.0.0`
   - Expected: graph_version(second, "@test/b") equals `1.0.0`
- omit only the requested update from the preference list
   - Expected: graph_version(updated, "@test/a") equals `2.0.0`
   - Expected: graph_version(updated, "@test/b") equals `1.0.0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("resolve the previous graph")
val root = graph_root([graph_dependency("@test/a", "*"), graph_dependency("@test/b", "*")])
val a1 = graph_release("@test/a", "1.0.0")
val b1 = graph_release("@test/b", "1.0.0")
val prior = graph_or_fail(solve_graph_fixture(root, [a1, b1]))
step("add newer authenticated releases and solve with prior exact selections")
val a2 = graph_release("@test/a", "2.0.0")
val b2 = graph_release("@test/b", "2.0.0")
val first = graph_or_fail(solve_registry_package_graph(graph_root_selection(root), root, [a2, b1, b2, a1], graph_host(), prior.nodes))
val second = graph_or_fail(solve_registry_package_graph(graph_root_selection(root), root, [a1, b2, b1, a2], graph_host(), prior.nodes))
expect(graph_version(first, "@test/a")).to_equal("1.0.0")
expect(graph_version(first, "@test/b")).to_equal("1.0.0")
expect(graph_version(second, "@test/a")).to_equal("1.0.0")
expect(graph_version(second, "@test/b")).to_equal("1.0.0")
step("omit only the requested update from the preference list")
var retained: [PackageArchiveSelection] = []
for node in prior.nodes:
    if node.identity.name != "@test/a":
        retained.push(node)
val updated = graph_or_fail(solve_registry_package_graph(graph_root_selection(root), root, [a1, b2, b1, a2], graph_host(), retained))
expect(graph_version(updated, "@test/a")).to_equal("2.0.0")
expect(graph_version(updated, "@test/b")).to_equal("1.0.0")
```

</details>

#### backtracks from a preferred version when a later transitive constraint conflicts

- prefer a prior selection that conflicts with the new graph
   - Expected: graph_version(result, "@test/a") equals `2.0.0`
   - Expected: graph_version(result, "@test/core") equals `2.0.0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("prefer a prior selection that conflicts with the new graph")
val a1 = graph_release("@test/a", "1.0.0", [graph_dependency("@test/core", "^1.0.0")])
val a2 = graph_release("@test/a", "2.0.0", [graph_dependency("@test/core", "^2.0.0")])
val root = graph_root([graph_dependency("@test/a", "*"), graph_dependency("@test/z", "*")])
val z = graph_release("@test/z", "1.0.0", [graph_dependency("@test/core", "^2.0.0")])
val result = graph_or_fail(solve_registry_package_graph(graph_root_selection(root), root,
    [a1, a2, z, graph_release("@test/core", "1.0.0"), graph_release("@test/core", "2.0.0")],
    graph_host(), [graph_root_selection(a1)]))
expect(graph_version(result, "@test/a")).to_equal("2.0.0")
expect(graph_version(result, "@test/core")).to_equal("2.0.0")
```

</details>

#### ignores a preference with a different sidecar or archive binding

- offer a stale preference along with current validated candidates
   - Expected: graph_version(first, "@test/a") equals `2.0.0`
   - Expected: graph_version(second, "@test/a") equals `2.0.0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("offer a stale preference along with current validated candidates")
val root = graph_root([graph_dependency("@test/a", "*")])
val low = graph_release("@test/a", "1.0.0")
val high = graph_release("@test/a", "2.0.0")
val selected = graph_root_selection(low)
val stale = PackageArchiveSelection(identity: selected.identity, sidecar_sha256: GRAPH_OTHER_DIGEST, artifact: selected.artifact)
val changed = PackageArchiveSelection(identity: selected.identity, sidecar_sha256: selected.sidecar_sha256,
    artifact: PackageArchiveCandidate(variant: selected.artifact.variant, sha256: GRAPH_OTHER_DIGEST, length: 1234))
val first = graph_or_fail(solve_registry_package_graph(graph_root_selection(root), root, [low, high], graph_host(), [stale]))
val second = graph_or_fail(solve_registry_package_graph(graph_root_selection(root), root, [low, high], graph_host(), [changed]))
expect(graph_version(first, "@test/a")).to_equal("2.0.0")
expect(graph_version(second, "@test/a")).to_equal("2.0.0")
```

</details>

#### does not let a foreign authority or unavailable host preference substitute bytes

- offer preferences that cannot match a current compatible selection
   - Expected: graph_version(first, "@test/a") equals `2.0.0`
   - Expected: graph_version(second, "@test/a") equals `2.0.0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("offer preferences that cannot match a current compatible selection")
val root = graph_root([graph_dependency("@test/a", "*")])
val low = graph_release("@test/a", "1.0.0")
val high = graph_release("@test/a", "2.0.0")
val foreign = graph_root_selection(graph_release("@test/a", "1.0.0", [], "library", GRAPH_HOST, GRAPH_DIGEST, "simple.foreign"))
val original = graph_root_selection(low)
val wrong_host = PackageArchiveSelection(identity: original.identity, sidecar_sha256: original.sidecar_sha256,
    artifact: PackageArchiveCandidate(variant: graph_variant("x86_64-unknown-linux-gnu"), sha256: GRAPH_DIGEST, length: 1234))
val first = graph_or_fail(solve_registry_package_graph(graph_root_selection(root), root, [low, high], graph_host(), [foreign]))
val second = graph_or_fail(solve_registry_package_graph(graph_root_selection(root), root, [low, high], graph_host(), [wrong_host]))
expect(graph_version(first, "@test/a")).to_equal("2.0.0")
expect(graph_version(second, "@test/a")).to_equal("2.0.0")
```

</details>

#### refuses ambiguous duplicate preference input regardless of catalog

- provide two preferences for one linkage-domain name


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("provide two preferences for one linkage-domain name")
val root = graph_root([graph_dependency("@test/a", "*")])
val low = graph_release("@test/a", "1.0.0")
val high = graph_release("@test/a", "2.0.0")
val reason = graph_refusal(solve_registry_package_graph(graph_root_selection(root), root, [low, high],
    graph_host(), [graph_root_selection(low), graph_root_selection(high)]))
expect(reason).to_contain("duplicate preferences")
```

</details>

### explicit registry preference lock input

#### separates soft prior choices from immutable replay and frozen switches

- construct absolute input and new output lock arguments
   - Expected: parse_registry_install_arguments(args + [input, output]).is_ok() is true
- refuse frozen preferences, missing output, duplicate inputs and input/output alias
   - Expected: parse_registry_install_arguments(args + [input, output, "--frozen"]).is_err() is true
   - Expected: parse_registry_install_arguments(args + [input]).is_err() is true
   - Expected: parse_registry_install_arguments(args + [input, input, output]).is_err() is true
   - Expected: parse_registry_install_arguments(args + [input, "--registry-lock=" + base + "/previous.sdn"]).is_err() is true
   - Expected: parse_registry_install_arguments(args + ["--registry-preference-lock=relative.sdn", output]).is_err() is true
   - Expected: parse_registry_install_arguments(args + [output, "--frozen"]).is_ok() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("construct absolute input and new output lock arguments")
val base = cwd()
val args = ["@test/root@1.0.0", "--registry=simple.official", "--registry-binding=" + base + "/binding.sdn", "--toolchain-version=" + base + "/version.sdn"]
val input = "--registry-preference-lock=" + base + "/previous.sdn"
val output = "--registry-lock=" + base + "/next.sdn"
expect(parse_registry_install_arguments(args + [input, output]).is_ok()).to_equal(true)
step("refuse frozen preferences, missing output, duplicate inputs and input/output alias")
expect(parse_registry_install_arguments(args + [input, output, "--frozen"]).is_err()).to_equal(true)
expect(parse_registry_install_arguments(args + [input]).is_err()).to_equal(true)
expect(parse_registry_install_arguments(args + [input, input, output]).is_err()).to_equal(true)
expect(parse_registry_install_arguments(args + [input, "--registry-lock=" + base + "/previous.sdn"]).is_err()).to_equal(true)
expect(parse_registry_install_arguments(args + ["--registry-preference-lock=relative.sdn", output]).is_err()).to_equal(true)
expect(parse_registry_install_arguments(args + [output, "--frozen"]).is_ok()).to_equal(true)
```

</details>

#### reads prior lock bytes and passes only compatible selections to the solver

- write the old graph lock into a private fixture directory
- decode exact matching inputs and solve against current candidate metadata
   - Expected: graph_version(resolved, "@test/a") equals `1.0.0`
   - Expected: graph_version(absent, "@test/a") equals `2.0.0`
- reject mismatched inputs or malformed prior bytes without altering the old lock
   - Expected: read_registry_install_preferences(options, GRAPH_OTHER_DIGEST).is_err() is true
   - Expected: file_read_regular_no_follow_bounded_bytes(previous, 1048576).unwrap() equals `bytes`
   - Expected: read_registry_install_preferences(options, GRAPH_DIGEST).is_err() is true
- refuse an existing output instead of replaying or replacing it
   - Expected: read_registry_install_preferences(options, GRAPH_DIGEST).is_err() is true
   - Expected: file_read_regular_no_follow_bounded_bytes(output, 1048576).unwrap() equals `bytes`


<details>
<summary>Executable SSpec</summary>

Runnable source: 34 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("write the old graph lock into a private fixture directory")
val parent = cwd() + "/build/test-artifacts/pkg-preference-lock"
assert(dir_create_all(parent))
val directory = secure_temp_dir(parent, "case-").unwrap()
val previous = directory + "/previous.sdn"
val root = graph_root([graph_dependency("@test/a", "*")])
val old_release = graph_release("@test/a", "1.0.0")
val prior = graph_or_fail(solve_graph_fixture(root, [old_release]))
val bytes = encode_registry_graph_lock(prior, GRAPH_DIGEST).unwrap()
assert(file_write_bytes(previous, bytes))
val identity = prior.root.identity
val args = [identity.name + "@" + identity.version, "--registry=" + identity.registry, "--kind=" + identity.kind,
    "--registry-binding=" + directory + "/binding.sdn", "--toolchain-version=" + directory + "/version.sdn",
    "--registry-preference-lock=" + previous, "--registry-lock=" + directory + "/next.sdn"]
val options = parse_registry_install_arguments(args).unwrap()
step("decode exact matching inputs and solve against current candidate metadata")
val preferred = read_registry_install_preferences(options, GRAPH_DIGEST).unwrap()
val newer = graph_release("@test/a", "2.0.0")
val resolved = graph_or_fail(solve_registry_package_graph(graph_root_selection(root), root, [newer, old_release], graph_host(), preferred))
expect(graph_version(resolved, "@test/a")).to_equal("1.0.0")
val absent = graph_or_fail(solve_registry_package_graph(graph_root_selection(root), root, [newer], graph_host(), preferred))
expect(graph_version(absent, "@test/a")).to_equal("2.0.0")
step("reject mismatched inputs or malformed prior bytes without altering the old lock")
expect(read_registry_install_preferences(options, GRAPH_OTHER_DIGEST).is_err()).to_equal(true)
expect(file_read_regular_no_follow_bounded_bytes(previous, 1048576).unwrap()).to_equal(bytes)
assert(file_write_bytes(previous, text_to_bytes_linear("invalid")))
expect(read_registry_install_preferences(options, GRAPH_DIGEST).is_err()).to_equal(true)

step("refuse an existing output instead of replaying or replacing it")
val output = directory + "/next.sdn"
assert(file_write_bytes(previous, bytes))
assert(file_write_bytes(output, bytes))
expect(read_registry_install_preferences(options, GRAPH_DIGEST).is_err()).to_equal(true)
expect(file_read_regular_no_follow_bounded_bytes(output, 1048576).unwrap()).to_equal(bytes)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 33 |
| Active scenarios | 33 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/03_plan/agent_tasks/simple_registry_package_distribution.md`
- **Plan:** `doc/03_plan/agent_tasks/simple_registry_package_distribution.md`
- **Design:** `doc/05_design/infra/simple_registry_package_distribution.md`


</details>
