# Simply CAD/CAM app design and implementation plan

29 December 2026 KST · Proposed implementation and qualification plan

## Decision

Build **Simple Engineering Workbench** in the existing `simple-engineering` repository. Give it five task-specific entry points: **Drafting**, **Mechanical CAD**, **Surface Design**, **CAM**, and **Manufacturing Release**. Start with one installable engineering package and one document model. Carry forward the planned Simple CAD and Simple Manufacturing Planner names for future standalone packages. Launchers can open the same workspaces without duplicating the kernel, editors, or release data.

The first delivery proves two useful jobs: a scaled DXF-to-PDF drawing and a parameter change that updates an assembly, a drawing, and a bill of materials (BOM). Next, add a curved enclosure workflow, offline machining review, and a release workspace that catches stale results. In parallel, qualify individual workflows for commercial use as they clear vendor-comparable tests. Commercial readiness is awarded per workflow, file-format profile, host, and, for CAM, machine configuration.

## 1. What Simply already has

| Scope | Observed state | Implementation consequence |
|---|---|---|
| Engineering product | The inspected `simple-engineering` tree has a README and license. The README describes the repository as planned and says it has no installable application code. | Add the first real source entry point, package manifest, and CI here. [Engineering source][engineering] · [Simply project status][engineering-status] |
| Mechanical CAD | `CAD-BASE` is P2, planned, grade 1. It covers parametric CAD, assembly, drawings and PLM. The broad `cad-bim` catalog kind is grade 0 and unassessed. | Keep `CAD-BASE` as the mechanical workflow and preserve the evidence grade until it earns promotion. Mechanical CAD and BIM need separate acceptance. [Delivery tracker][tracker] |
| Drafting, surfacing, CAM and engineering release | No standalone installable product was found for these workflows in the inspected repositories and app inventory. I34 is `unproven` and its CAD/EDA/PLM verification is mapped as planned. `FACTORY-DESIGN` is P2 grade 0 and covers a wider plant/process job. | Track the new workflows under I34. Keep factory layout, MES and EDA evidence independent. [Registry][registry] · [Test map][test-map] · [Delivery tracker][tracker] |
| SDK CAD and editor donors | Current release source includes a typed CAD model for part, feature and assembly metadata and marker-based STEP AP242 fixture helpers. Draw/SDD provides a diagram extension. Scene authoring provides persistent object IDs and coalesced undo. | Reuse fixture compatibility and editor patterns. Implement and qualify the sketch solve, exact geometry, regeneration, dimensioned drafting and production exchange through the engineering entry points. [Typed CAD fixture][cad-donor] · [Fixture spec][cad-donor-test] · [Draw/SDD extension][draw-donor] · [Scene authoring][scene-donor] |
| Reusable authoring and rendering | The SDK has viewport, input, rendering and mesh/scene donors. `simple-drawable` currently has bootstrap docs defining document IDs, commands, history, selection and projections. The live engineering viewport still needs end-to-end proof. | Reuse available SDK and IDE paths for the first install. Adopt Drawable through the shared port after its installed authoring contract is verified. [Drawable repository][drawable] · [Drawable application plan][drawable-plan] |
| Product and business boundaries | Simple IDE already uses `package.sdn`, product members and source entry points. Simple ERP has its own manifest and owns orders, stock and accounting. The engineering roadmap assigns the shared engineering ports to Simple SDK. | Use existing IDE profile activation and SPM conventions. Publish a revisioned release artifact to ERP through the shared workflow boundary. [IDE package][ide-package] · [ERP package][erp-package] · [Engineering roadmap][engineering-plan] |
| Existing counterparts in the catalog | The current Simply seed lists FreeCAD and LibreCAD as reference products. The earlier delivery workbook groups CAD and civil-vehicle design in one workbench, with `CAD-BASE` as the lead. A newer authoring plan proposes `simple-cad` and `simple-cam` as eventual package names. | Add the five vendor benchmarks as reference products and track workspaces separately while keeping the first product install unified. [Catalog seed][catalog] · [Delivery workbook][workbook] · [Drawable application plan][drawable-plan] |

Repository observations are source and metadata evidence. This audit ran no CAD/CAM workflow or machine test. The application scope here covers the five requested CAD/CAM counterparts. The existing civil vehicle, marine, aviation, CAE, EDA, BIM and factory work retains its own roadmap and tests.

## 2. Benchmark-to-app mapping

| Reference | Simply entry point | Track A · usable minimum | Track B · commercial-level scope |
|---|---|---|---|
| **SOLIDWORKS** | **Mechanical CAD** in Simple CAD | Edit a constrained sketch and a feature-based solid. Assemble two components, update a BOM and an associative drawing, and exchange a STEP assembly. | Robust part history, configurations and design tables, large assemblies, interference/clearance, standard hardware, drawing/GD&T templates, sheet metal and flat patterns, weldments and cut lists. Qualify mold tools, routing, simulation links and document vault features as separately tested modules. [SOLIDWORKS packages][solidworks] |
| **CATIA** | **Surface Design** in Simple CAD | Create, trim and sew a curved enclosure surface. Inspect seams and preserve geometry through STEP. | Class A workflows with curvature and reflection diagnostics, higher-order continuity where required, high-quality transitions, publication/reference control, large product structures, tooling and customer-specific styling criteria. Composites and systems/MBSE get independent profile qualification. [CATIA mechanical][catia-mech] · [ICEM Surf][catia-surface] · [CATIA systems][catia-systems] |
| **AutoCAD** | **Drafting** | Make a dimensioned drawing using layers, snaps, blocks, model space and one paper-space layout. Edit a supported DXF file and plot a scaled PDF. | Complex layouts and publishing, xrefs, dynamic blocks, sheet sets, annotations, plotting styles, team standards and automation. Qualify DWG by file version and feature. Add basic 3D and AEC/domain toolsets as separately scoped profiles when required. [AutoCAD features][autocad] |
| **Mastercam** | **CAM** in Simple Manufacturing Planner | Define stock, fixture, work coordinate frame and tools. Reorder and simulate a small set of 2.5D operations using a fixed virtual three-axis mill. Export an offline review bundle. | Qualified three-axis programming first, then efficient roughing/rest machining, three-axis surface finishing, turning, indexed 3+2, simultaneous five-axis and mill-turn. Qualify postprocessors, machine kinematics, actual posted-program verification and measured shop pilots independently for each configuration. [Mastercam Mill][mastercam] · [Multiaxis][mastercam-multi] · [Mill-Turn][mastercam-turn] |
| **Siemens NX** | **Manufacturing Release** in Engineering Workbench | Follow one part revision through drawing, BOM, CAM setup and review bundle. Change the part, inspect the impact, and regenerate before review. | Direct editing of imported solids, semantic product and manufacturing information (PMI), associative feature-based process planning, fixtures/tooling, machine-aware simulation, inspection handoff, and revision/approval integration with product data or lifecycle management (PDM/PLM) systems. [NX CAD][nx-cad] · [NX CAD/CAM][nx-cam] · [NX post and simulation][nx-post] · [Direct editing][nx-sync] |

Vendor documentation defines the comparison jobs. Product owners define which editions, extensions and exchange profiles enter each benchmark and record them in the receipts.

## 3. Track A · implement the missing workspaces

| Order | Work package | Build | Required first installed workflow |
|---|---|---|---|
| A0 | Engineering foundation | SPM package, IDE profile, headless command path, typed units, document/revision IDs, command transactions, CPU viewport fallback, format capability reporting and fixture harness. Spike the geometry and sketch-solver candidates against small original fixtures. | Open an empty engineering document, commit and undo a change, save/reopen, recover after an interrupted write and run the same command against the headless entry point. Open a text-only IDE session without activating the engineering backend. |
| A1a | Drafting | Line, polyline, arc, circle, basic hatch, text, linear dimensions, selection and grips, snaps, grid, basic modify commands, layers, static blocks with simple attributes, one plotted layout, DXF and PDF. | Import a dimensioned shop-floor layout, change an opening width, reuse a block, reopen, and compare drawing units, entity types, layer assignments, attributes and PDF plot scale with independent tools. An unsupported entity produces a diagnostic before an export can overwrite its source. |
| A1b | Mechanical CAD | Sketch constraint solve with degrees-of-freedom and conflict feedback. Extrude, hole/pocket, boolean, one finish feature, measurements, component occurrences, fixed/planar/concentric mates, BOM and basic orthographic/section drawing. STEP exact solids and a bounded assembly profile. | Change an original mounting bracket parameter in a two-part assembly. Check expected dimensions, mass and part placement, a revised drawing and BOM, and STEP round-trip. Add a feature that splits a referenced face and verify explicit repair when reference resolution is ambiguous. |
| A2a | Surface Design | B-spline curves and surfaces, loft, trim, sew and surface analysis. Sample positional gap, normal angle and curvature across seams and label the continuity checks performed. | Open or construct an original appliance enclosure, edit a cross-section and regenerate the loft. Sew two patches, show a deliberate continuity failure, then verify the corrected STEP result against fixture-specific bounds. |
| A2b | CAM | Explicit stock, fixture, work coordinate frame and tool library. Facing, pocket, profile and drilling for one virtual three-axis configuration. Backplot, material removal, holder/fixture and limit checks. Add one explicitly simulation-scoped post and independent parser for test fixtures. | Plan an original fixture plate job, replay the stock result and produce a versioned review bundle. Check remaining stock and reject an intentional collision, stale input and unsupported command. Keep the minimum UI release action limited to offline review. |
| A3 | Manufacturing Release | Dependency and revision view, BOM diff, setup sheet, artifact manifest, local reviewer action, revision invalidation and offline release bundle. | Revise the bracket after a review is prepared. The workspace lists affected drawing, BOM and CAM entries. Regenerate, compare the differences, reopen, and confirm every artifact or retained result has provenance back to the selected revision. |

Drafting and Mechanical CAD can run in parallel once the command, storage and unit contracts settle. Drafting builds against the existing viewport and can ship while exact 3D work continues. CAM fixture work can start with imported geometry after the immutable revision and unit contracts land. Surface work and CAM then advance independently. Manufacturing Release follows the first shared CAD/CAM revision path.

Each workspace has a visible entry in the Engineering Workbench and a documented headless replay. A Track A claim requires a reproducible clean-install workflow at **E4** on the declared host. Source or a test package can earn lower grades earlier.

## 4. Design

### Ownership and user interface

| Owner | Responsibility |
|---|---|
| `simple-engineering` | Launcher profiles, native document schema, sketch/feature and assembly semantics, drawings, surfacing, CAM job and release graph, translator adapters, fixtures, tutorial jobs and product packaging. Start with `src/`, `test/`, `package.sdn` and CI following current sibling repos. |
| `simple` SDK | Existing units/math, platform and GPU/input/render primitives, and approved shared engine port contracts. Use the roadmap's `GeometryPortV1` and `WorkflowPortV1` directions and check their actual availability before relying on them. Upstream a generic port once engineering and its consumers prove the contract. |
| `simple-ide` and `simple-drawable` | IDE owns the shell, profile switching, commands, extension activation, accessibility and native host. Drawable owns shared editing and presentation contracts where verified. Domain models provide hit IDs, view projections and typed inspectors. |
| `simply`, SPM registry and `simple-erp` | Simply owns catalog, delivery states and evidence mapping. SPM publishes qualifying app packages. ERP consumes released item/BOM revisions and work-order references via a versioned adapter. |

Use the existing IDE shell with a viewport, feature/layer/operation tree, properties and constraints inspector, and a diagnostics panel. The drafting workspace adds a command input and sheet tabs. The surface workspace puts seam analysis next to geometry editing. CAM provides a setup and operation tree, stock replay and explicit blocking diagnostics. Manufacturing Release shows revision, dependencies and review state in one view. Reuse native focus, shortcuts, accessibility and theme behavior, with an original workspace layout and command vocabulary.

### Model, transactions and reference repair

- **Native documents.** Use a Simply-owned schema with explicit schema version, document/feature/body/occurrence IDs, typed quantities, coordinate frames, tolerance policy, materials and pinned external references. Store a feature dependency graph and typed drawing, BOM and CAM links. A feature graph provides design intent for native documents. Imported solids carry the file and translator provenance needed for inspection and later direct edit.
- **Authoritative geometry.** Keep exact curves, surfaces and boundary representations (B-rep) in the geometry provider. Render tessellation and simulation meshes are derived from a named source revision and error tolerance. Picking maps displayed features back to the authoritative part or occurrence. Keep CAD arithmetic in CPU double precision with explicit model tolerances. GPU use covers display, culling and optional previews.
- **Change transactions.** GUI and headless commands share a typed operation engine with expected revision, undo/redo and a bounded change set. Serialize commits per document. Run rebuild, tessellation and export on revision-stamped snapshots. Cancel obsolete work and discard results whose revision has changed before publication. Stage and validate writes before atomic replacement where supported, with journal recovery and migration tests.
- **Topology identity.** Resolve face and edge references first through provider change history and feature provenance, then through semantic constraints and bounded geometric matching. An ambiguous or missing candidate becomes a repair item visible to the user. Retain the last valid output for comparison and mark the affected feature, dimension, mate or CAM operation stale. A repaired link commits a new revision.
- **Provider boundary.** Spike OCCT for B-rep and STEP/XDE behind a versioned C adapter with opaque worker-local handles, explicit allocation ownership and typed errors. Keep sketch solving separate. Evaluate FreeCAD PlaneGCS after dependency/license review and compare regular, contradictory and nearly singular sketches. Evaluate candidate providers on real fixtures before locking in ABI or redistributing binaries. Run external format parsers in bounded workers with declared file and path access. Enable and load providers when a relevant workspace or command is invoked. [OCCT][occt] · [OCCT STEP guide][occt-step] · [PlaneGCS example][planegcs]

### Revision flow

```mermaid
flowchart TD
    A["Part and assembly revision"] --> B["Drawing and BOM"]
    A --> C["CAM setup and toolpath"]
    C --> D["Simulation and verification"]
    B --> E["Release review"]
    D --> E
    E --> F["Archive and ERP handoff"]
```

A CAM setup pins the geometry, stock, tools and holders, work and machine coordinate frames, fixture, machine description and post version. The toolpath intermediate representation records units and motion types. In commercial profiles, the post generates a target program and an independent interpreter compares the resulting motion and machine state against the expected job. Machine simulation checks the posted result with the qualified kinematic model. Record user approval against the exact release artifact. A relevant input change invalidates approval and blocks publication until reverified. Compute dependency changes per artifact so unaffected results can retain their verified provenance.

## 5. Interoperability and dependency choices

| Format or dependency | First delivery | Commercial qualification |
|---|---|---|
| Native engineering document | Lossless save/reopen of authored parameters, references, revisions and edits. Preserve original external artifacts and their source identity. | Versioned migrations, recoverable writes, reference relocation and checkout/release policy. Publish supported reader/writer versions and test opening prior releases. |
| DXF and PDF | Declare the DXF versions and entity subset, including units, layers, blocks and one layout. Verify exchange with ezdxf and visual/scale checks in an independent reader. | Add font, annotation, linetype, hatching, layouts and xref cases. Report missing fonts and links. Verify plotted output on realistic sheets at the declared scale. [ezdxf][ezdxf] |
| DWG | Supplier-exported DXF is the supported migration route. | Evaluate RealDWG and ODA Drawings for target platforms, SDK rights and redistribution. Publish per-version read/write support for entities, xrefs, dynamic blocks, proxies and custom objects. Report preserved, downgraded and unsupported data before export. [RealDWG][realdwg] · [ODA Drawings][oda] |
| STEP and mesh exchange | Exact geometry plus declared units, assemblies, transforms and names through a qualified STEP profile. Independently inspect shape, dimensions and mass properties. Export STL or glTF for explicitly tessellated downstream use if a job needs it. | Add AP242 semantic PMI and presentation PMI as separate claims. Test datums, feature links and units on published fixture suites and real supplier files. Validate each required label and relationship independently. Add legacy IGES or other approved profiles where a real workflow needs them. [ISO AP242][ap242] · [CAx-IF practices][cax-if] · [NIST STEP Analyzer][nist] |
| Native files from reference products | Document conversion inputs and expectations. Use licensed supplier exports for original workflows. | Assess licensed adapters for exact formats and versions used by pilot customers. SOLIDWORKS part/assembly/drawing, CATIA part/product, NX part, and Mastercam job data each need their own coverage. Separate imported body geometry, editable sketches/features, assemblies, annotations and CAM operations. Confirm every claim using versioned files and documented limitations. [Example native-format coverage matrix][native-formats] |
| Geometry, solver and CAM libraries | Benchmark OCCT and one scoped solver; use FreeCAD/LibreCAD as workflow references, and keep ezdxf as a test reference. Qualify the test post against an independent dialect interpreter. | Pin versions and ship license notices and reproducible dependency manifests. Review OCCT's LGPL and exception for each distribution route. Assess OpenCAMLib for selected 3D toolpath algorithms with its exact release license. Test each algorithm, post and target separately. [OCCT license][occt] · [OpenCAMLib][opencamlib] · [RS274 interpreter][rs274] |

Every import and export returns its format, profile, units, version, diagnostics and any changes to fidelity. Block a release when an exchange loss affects a required characteristic or reference. Optional proprietary providers can publish qualified capabilities without changing the native model.

## 6. Track B · reach commercial readiness by workflow

| Release order | Upgrade and qualify | Evidence needed to ship |
|---|---|---|
| B1 · production drafting | Harden command UX, block/attribute libraries, paper space, fonts, plotting, xrefs and recovery. Qualify the DWG adapter after DXF. | A drafting office can complete its representative imported-to-released drawing jobs, including linked sheets and revision changes. Review and plot output preserve declared content and scale. Publish the supported file profile. |
| B2 · production mechanical CAD | Expand feature, mate and drawing sets. Add configurations, sheet metal and BOM variants, large assembly loading, reference repair and templates. Build storage and update/recovery evidence. | Complete independent design-change jobs on assemblies and drawings. Inspect flat patterns, interference and BOM results against reference outputs. GD&T pilots use a declared ASME Y14.5 or ISO GPS profile and edition. [ASME Y14.5][asme] |
| B3 · production three-axis CAM | Add strategies demanded by pilot shops, tool and material libraries, setup sheets, holder/fixture and stock verification and one machine/controller/post combination. | Verify the actual posted program with an independent interpreter and the approved machine simulation. Qualified personnel supervise pilot execution and inspect the resulting part against the drawing. Record machine/configuration, program revision, and inspection results. Additional controller options and motion modes require their own qualification. |
| B4 · production surfacing and integrated release | Qualify Class A diagnostics and workflow profiles with styling engineers. Add direct editing, semantic PMI, revision-controlled release approvals and a pilot PDM/PLM integration for integrated manufacturing. | Assess surfaces against named styling tolerances and reflection/curvature checks. Prove a model change crosses CAD, drawings, CAM and inspection with fully traceable impact and role-based release controls. Exercise audit export, backup/restore, version migration and conflicting revisions. |
| B5 · advanced profiles | Add mold/die and tooling, composite design, systems/MBSE, turning, indexed and simultaneous multiaxis, mill-turn, advanced inspection and enterprise change management in customer-priority order. | Each profile has a named workflow owner, partner dataset, independent reference, supported performance envelope and qualified release recipe. Qualification depends on the corresponding host, formats, provider and machine profile. |

B1 and B2 can qualify while B3 and B4 are still in pilot. Track B completes when the advertised workflows have **E5** receipts that define their actual coverage. Measure the share of agreed customer jobs completed at parity and publish that scope alongside the receipts.

### Commercial gates and initial targets

These are proposed targets for planning. Record the host, SDK, providers, CPU/GPU mode, fixture, units, tolerance and baseline versions before measuring. Adjust the thresholds with the domain owners after the initial baseline.

| Gate | Proposed acceptance |
|---|---|
| Correctness and resilience | All supported required-field and negative fixtures pass. Zero silent geometry corruption, lost document changes or incorrect reattachments in the qualification corpus. Test save/reopen, undo/redo, migrations, broken links, provider failure and process interruption. Keep at least 20 seeded edit/rebuild/repair sequences per editor. |
| Interoperability | Use original or licensed customer data alongside public fixtures. For commercial formats, start with at least 30 representative files per claimed profile spanning supported versions and edge cases. Validate all required fields, topology/geometry metrics and scales within the job tolerance. Attach independent readback and loss reports. |
| Responsiveness | On the declared reference workstation, start with p95 pointer-to-visible-update ≤50 ms on a 100,000-entity drawing and a 1,000-occurrence assembly; p95 local rebuild ≤2 s for the declared 100-feature bracket; p95 interactive open ≤10 s for the assembly fixture. Declare a peak resident-memory budget, initially ≤4 GiB for the assembly fixture, and report cache state and separate cold/warm timings. |
| Task throughput | In each named release profile, benchmark at least five representative jobs with practitioners on the same input files and equivalent hardware. Initial target is a median end-to-end time at most 1.25× the named reference version for the advertised jobs, with an equivalent output review. Record task completion and operator interventions. |
| CAM release integrity | Every seeded collision, limit violation, stale artifact or unsupported machine instruction blocks release. Store comparison of posted motion/machine state, simulation outcome and operator approval. Use fixture-specific geometric and inspection tolerances. Track failure cases at each machine/post version change. |
| Delivery and support | Reproduce a clean SPM install, launch, workflow, update, reopen and rollback on every claimed target. Include offline help, documented supported formats, accessible keyboard paths and a diagnostic bundle with provider/SDK versions. Ship release notes and a support owner for each commercial profile. |

## 7. Delivery, tracking and first implementation batch

Use the sibling app pattern for `package.sdn` with one `src/main.spl` launcher, build/test/start scripts and app-profile metadata. Extend IDE's explicit profile activation for Engineering and load providers when their workspace needs them. Place app-level SSpec and fixtures under the engineering repository so installing the SDK alone adds no engineering app payload. The current split-package list has no entry for Engineering. Record Git source, binary release and public registry admission as separate states once they exist. [Media app manifest][media-package] · [IDE profile code][ide-profiles] · [Split package status][split-packages]

| Step | Proposed repository changes and evidence |
|---|---|
| 1. Bootstrap the product | In `simple-engineering`, add `package.sdn`, a normal executable entry point, a headless replay entry point and CI. Pin a tested SDK and target in the manifest and CI receipt. Confirm the package installs in a clean environment with the published SDK/SPM route before marking the target supported. |
| 2. Deliver the foundation and two first workflows | Establish document and command contracts, fixture exchange tests and crash recovery. Adapt the SDK's typed CAD fixture model where useful. Land separate Drafting and Mechanical CAD jobs through the same application shell. Keep fixture exporters callable by existing consumers and use the qualified provider for product STEP exchange. |
| 3. Deliver the remaining minimum workflows | Add Surface Design and CAM behind profile capabilities. Land Manufacturing Release with a single revision fixture and a deliberate stale-state regression. Reuse the same commands through the IDE and a headless test runner. |
| 4. Track real scope in Simply | Keep `CAD-BASE`. Propose `CAD-DRAFT`, `CAD-SURFACE`, `CAM-BASE` and `CAD-CAM-INTEGRATION` as new work-package IDs, using existing catalog kind references unless maintainers add a new kind. Add the benchmark products to the catalog as reference products. Map I34 to actual `unit`, `system` and `bench` suites after they land. Keep the broader I34 criteria and planned scopes traceable. |
| 5. Publish evidence and promote | Use existing Simply delivery states and E0–E5 grades. Attach the commit, command, fixture ID, platform, package/SDK version, test output, benchmark and expected/actual artifacts. Let the registry verifier compute feature/usability/performance status from `simple test --json` and benchmark receipts. Add host install evidence for E4 and commercial workflow qualification for E5. [World delivery plan][world] · [Completion criteria][criteria] |

**First target assumption.** Start headless CI and packaging on Linux x86-64 with the team's available SDK artifact. Qualify desktop Windows x86-64 early for drafting and manufacturing pilots. Add macOS/Linux desktop, other architectures and SimpleOS only when their CAD, render and provider paths pass the same gates. Confirm platform coverage for DWG and native translators before promising interoperability there.

**Staffing and sequencing.** Give geometry and constraints, drafting/UX, CAM and post verification, and product packaging/QA named owners. Partner with a drafting office, mechanical designers and a shop for representative files and acceptance. Budget two to four weeks to establish A0 and run provider spikes. With a dedicated team and a usable SDK, plan the first installable Drafting and Mechanical CAD pilots within one or two quarters, then extend to the remaining Track A profiles. Budget commercial qualification in subsequent releases by workflow. Use the first partner baselines to plan multiaxis, Class A and enterprise integration capacity.

**Release decisions still to verify.** Choose a kernel and solver revision after the fixture spike, confirm the first native packaging targets, and obtain named partner files and machine/controller combinations before setting supported-profile lists. The package layout and workspace names are proposed. Implementation and qualification are pending.

[engineering]: https://github.com/ormastes/simple-engineering/tree/beba29133e9f9ae0263998b408b0d755ad0c0485
[engineering-plan]: https://github.com/ormastes/simply/blob/c14d8729e940da2d58f9836ccf22655307e77a4e/doc/plan/engineering_factory_and_physical_emulation_plan.md
[tracker]: https://github.com/ormastes/simply/blob/c14d8729e940da2d58f9836ccf22655307e77a4e/data/software_delivery_plan.sdn
[registry]: https://github.com/ormastes/simply/blob/c14d8729e940da2d58f9836ccf22655307e77a4e/data/registry.sdn
[test-map]: https://github.com/ormastes/simply/blob/c14d8729e940da2d58f9836ccf22655307e77a4e/data/tests.sdn#L58
[catalog]: https://github.com/ormastes/simply/blob/c14d8729e940da2d58f9836ccf22655307e77a4e/data/software_catalog_seed.sql
[world]: https://github.com/ormastes/simply/blob/c14d8729e940da2d58f9836ccf22655307e77a4e/doc/plan/world_software_delivery_plan.md
[criteria]: https://github.com/ormastes/simply/blob/c14d8729e940da2d58f9836ccf22655307e77a4e/doc/plan/completion_criteria.md
[drawable]: https://github.com/ormastes/simple-drawable/tree/8a6d13f833f917b653c97e03e9917c0b817fc176
[ide-package]: https://github.com/ormastes/simple-ide/blob/main/package.sdn
[erp-package]: https://github.com/ormastes/simple-erp/blob/main/package.sdn
[cad-donor]: https://github.com/ormastes/simple/blob/6444f7e7c95d6eba7d49957d6daeae885c0b9bb6/src/lib/common/cad.spl
[draw-donor]: https://github.com/ormastes/simple/blob/6444f7e7c95d6eba7d49957d6daeae885c0b9bb6/src/lib/editor/extensions/builtin/draw_sdd_ext.spl
[scene-donor]: https://github.com/ormastes/simple/blob/6444f7e7c95d6eba7d49957d6daeae885c0b9bb6/src/lib/nogc_sync_mut/editor/scene_authoring.spl
[solidworks]: https://www.solidworks.com/solution/solidworks-design-packages-find-your-best-fit
[catia-mech]: https://www.3ds.com/products/catia/engineering/mechanical-engineering
[catia-surface]: https://www.3ds.com/products/catia/icem-surf
[catia-systems]: https://www.3ds.com/products/catia/systems-engineering
[autocad]: https://www.autodesk.com/products/autocad/product-details
[mastercam]: https://www.mastercam.com/solutions/products/mill-solutions/
[mastercam-multi]: https://www.mastercam.com/solutions/add-ons/multiaxis/
[mastercam-turn]: https://www.mastercam.com/solutions/products/mill-turn/
[nx-cad]: https://www.siemens.com/en-us/technology/nx-cad/
[nx-cam]: https://www.siemens.com/en-us/products/nx-manufacturing/offerings/cad-cam-advanced/
[nx-post]: https://www.siemens.com/en-us/products/nx-manufacturing/cam-software/postprocessing-simulation/
[nx-sync]: https://www.siemens.com/en-us/technology/synchronous-technology/
[occt]: https://occt3d.com/dev/doc/overview/html/
[occt-step]: https://occt3d.com/dev/doc/overview/html/occt_user_guides__step.html
[planegcs]: https://github.com/FreeCAD/FreeCAD/blob/main/src/Mod/Sketcher/App/planegcs/Constraints.cpp
[asme]: https://www.asme.org/codes-standards/find-codes-standards/y14-5-dimensioning-tolerancing
[ezdxf]: https://ezdxf.readthedocs.io/en/stable/introduction.html
[realdwg]: https://forge.autodesk.com/developer/overview/realdwg-api
[oda]: https://www.opendesign.com/products/drawings
[native-formats]: https://docs.techsoft3d.com/hoops/exchange/start/supported-formats.html
[ap242]: https://www.iso.org/standard/84300.html
[cax-if]: https://www.mbx-if.org/home/cax/recpractices/
[nist]: https://www.nist.gov/services-resources/software/step-file-analyzer-and-viewer
[opencamlib]: https://github.com/aewallin/opencamlib
[rs274]: https://linuxcnc.org/docs/stable/html/man/man1/rs274.1.html
[engineering-status]: https://github.com/ormastes/simply/blob/c14d8729e940da2d58f9836ccf22655307e77a4e/docs/projects/simple-engineering/index.html#L11-L12
[cad-donor-test]: https://github.com/ormastes/simple/blob/6444f7e7c95d6eba7d49957d6daeae885c0b9bb6/test/01_unit/common/cad_spec.spl#L25-L75
[media-package]: https://github.com/ormastes/simple-media-editor/blob/e61be9a50a327b389f21c31e8fbfc94a83b453e2/package.sdn
[ide-profiles]: https://github.com/ormastes/simple-ide/blob/6d1127ef50eb6ad9a13213be2956a519978398dc/src/editor/profile_plan.spl
[split-packages]: https://github.com/ormastes/simply/blob/c14d8729e940da2d58f9836ccf22655307e77a4e/data/split_packages.sdn
