# Simple Typed DataFrame-able Collections and Query Optimizer

**Second report — companion to `simple_adaptive_collections_design_plan_2026-09-16.md`**  
**Date:** 2026-09-16  
**Repository reviewed:** `ormastes/simple`  
**Live `main` observed during this research:** `41187e926c5822a34882cb67f45435a4a4b63ec1`  
**Status:** research, architecture, design, and staged implementation plan  

> This report is a static source/design audit plus external research. I did not execute Simple builds, tests, or benchmarks while producing it. Existing implementation facts are separated from proposed interfaces and performance hypotheses.

---

## 0. Executive decision

Simple should make **strongly typed `iter` / `col` values of record type automatically dataframe-able**, without requiring conversion to a separate `DataFrame` type.

The user-facing model should stay small:

```simple
struct User:
    id: u32
    age: i32
    name: text
    score: f32
    active: bool

val users: [User] = ...

val adults = users[.age >= 18]
val summary = users[.age >= 18][.name, .score]
```

`.field` means **the field of the implicit current element of the collection-query expression**. It is statically resolved to a field ID and type; it is not a string column name.

The important architectural decision is that this syntax does **not** introduce a separate dataframe execution engine. It lowers into the existing/accepted **CollectionPlan** direction:

```text
ordinary loops / map / filter ─┐
                               ├─> logical CollectionPlan
`.field` dataframe syntax ─────┘        │
                                        ├─ complexity analysis
                                        ├─ query/relational rewrites
                                        ├─ index + join selection
                                        ├─ profile-guided planning
                                        ├─ storage-layout planning
                                        └─ scalar / SIMD / GPU lowering
```

The goal is therefore larger than dataframe convenience:

1. **Strong typing:** schema is the record type; fields are compiler symbols.
2. **Declarative visibility:** predicates, projections, joins, grouping and windows become explicit optimizer IR rather than opaque callbacks.
3. **Complexity safety:** common O(n²) dataframe/collection mistakes can be rewritten to O(n), O(n log n), or diagnosed with an explanation when a safe rewrite is unavailable.
4. **Physical independence:** the same logical collection may be AoS, SoA, AoSoA, packed, dictionary encoded, indexed, or device-resident.
5. **GPU-friendly frontend:** `.identifier` can be classified as an implicit field reference without global name binding or receiver-type knowledge.
6. **Bounded optimizer cost:** dataframe/query optimization itself is controlled by Simple's existing optimization levels and must not introduce quadratic compile-time behavior.
7. **Interpreter viability:** cold/interactive execution should avoid paying O3 planning costs; hot paths can tier into better plans using existing interpreter/JIT/profile infrastructure.

### Recommended headline rule

> **Every `col<Record>` is a statically typed dataframe view when used through declarative collection expressions. `DataFrame` remains the dynamic-schema escape hatch.**

---

## 1. Repository findings that this design must reuse

### 1.1 CollectionPlan already points in the right direction

Simple's accepted collection-planner research already states that explicit loops and `map`/`filter` pipelines should converge into a semantic `CollectionPlan`, followed by complexity analysis, stream/loop fusion, index/join selection, profile-guided plan selection, and verified MIR lowering.

The existing design already names logical operations including:

```text
Source, Map, Filter, CompactMap, FlatMap, Find, Any, All, Fold,
Count, Take, Drop, DistinctBy, IndexBy, GroupBy,
SemiJoinBy, AntiJoinBy, JoinBy, LeftJoinBy,
IntersectBy, DifferenceBy, CartesianProduct,
SortBy, MergeBy,
CollectArray, CollectSet, CollectMap
```

and already proposes alternative physical semi-join plans such as nested-loop, hash, merge, direct-index and bitset forms.

**Decision:** typed dataframe expressions extend this IR. Do not build an independent `DfPlan` whose semantics duplicate `CollectionPlan`.

Repository reference:
- `doc/01_research/compiler/collection_planner/collection_plan_ir_2026-07-31.md`

### 1.2 Current `std.df` is useful compatibility code, but not the future static-schema fast path

`src/lib/nogc_sync_mut/df/mod.spl` already contains a dynamic dataframe library with:

- `Symbol` column names,
- `Series`, `DataFrame`, `DfValue`, missing masks,
- column selection,
- row access,
- assignment/drop/rename/cast,
- boolean filtering,
- joins/grouping-related support,
- dataframe-shaped compatibility APIs.

However, it also demonstrates exactly why the compiler-level planner is needed. For example, the currently inspected `unique_f64` / `unique_i64` implementations grow a `seen` array and repeatedly search it using `*_group_index`. Without a better physical structure, that is a classic quadratic pattern.

**Decision:**

- preserve `std.df` for dynamic schemas and pandas-like compatibility;
- route statically known record collections through typed CollectionPlan;
- progressively reimplement `std.df` operations using the same planner/runtime kernels where possible;
- do not make dynamic `Series`/`Symbol` dispatch the representation of typed `.field` queries.

### 1.3 Current optimization levels already exist

The current optimization infrastructure has levels including:

```text
None_        # O0
Basic        # O1
Standard     # O2/default-style
Aggressive   # O3

and compatibility/special-purpose levels:
Debug, Size, Speed
```

The MIR optimizer already changes pass strength by level. This report therefore does **not** invent an independent `--df-opt-level`.

**Decision:** dataframe/CollectionPlan optimization participates in the normal optimization pipeline and its compile-time budget.

Repository references:
- `src/compiler/60.mir_opt/_OptimizationPasses/engine.spl`
- `src/compiler/70.backend/backend/optimization_passes.spl`

### 1.4 Simple already has lifecycle optimization and interpreter/JIT plans

The optimization roadmap already treats optimization as a lifecycle:

```text
Source -> Parser -> HIR -> MIR -> SMF -> Interpreter -> JIT -> Native
       -> Runtime -> Production Feedback -> Next Build
```

and contains an interpreter/JIT hotness direction plus `.sprof` work.

**Decision:** collection query profiles and dynamic plan specialization feed the same profile/hotspot architecture instead of becoming a separate profiler.

Repository references:
- `doc/01_research/compiler/optimization/perf/simple_optimization_architecture_roadmap_2026-06-01.md`
- `src/compiler/95.interp/execution/tiered_jit.spl`

### 1.5 Storage layout is already a separate Simple concern

The earlier adaptive-container audit confirmed Simple already has a storage-layout architecture and should not duplicate AoS/SoA/AoSoA logic in the dataframe layer.

**Decision:** the query planner emits **field-use and access-shape facts** into the existing storage-layout planner. Query semantics do not directly own physical record layout.

---

## 2. Language model: `iter`, `col`, semantic families, and dataframe capability

### 2.1 Dataframe-able is a capability of typed record collections

Do not define:

```simple
val users: DataFrame<User>
```

for ordinary statically typed data.

Prefer:

```simple
val users: [User]
fn analyze(xs: col<User>): ...
```

and let query syntax be available when the element has a statically visible record/schema.

Conceptually:

```text
iter<T>
  └─ col<T>
      ├─ seq<T>
      ├─ set<T>
      └─ map<K,V>
```

A `col<Record>` additionally satisfies an internal capability such as:

```text
QueryableRecordCollection<Record>
```

without requiring the programmer to name that trait in ordinary code.

### 2.2 `.field` is an implicit-current-row field reference

Recommended syntax:

```simple
users[.age]
users[.age >= 18]
users[.age >= 18][.name, .score]
users[(.age >= 18) and .active][.name]
```

Semantics:

```text
.age
    ImplicitFieldRef(User.age)
    type: i32

users[.age]
    ColumnExpr<User.age>

users[.age >= 18]
    filtered col<User>

users[.age >= 18][.name, .score]
    projected typed collection of compiler-generated record schema
```

The projected schema should be a compiler-generated structural record type or a nominal synthesized type when ABI/public API requires identity.

### 2.3 Keep normal object syntax normal

```text
obj.field     explicit field access
.field        field of current query row
@tag(...)     source attribute/tag
$name         existing Simple dollar semantics
:...          existing colon/symbol/slice semantics
```

This division is important for language coherence.

### 2.4 Nested fields

```simple
users[.profile.age >= 18]
users[.profile.address.city == "Seoul"]
```

lower to typed field paths:

```text
FieldPath(User.profile, Profile.address, Address.city)
```

No runtime name lookup is required.

### 2.5 Multiple row scopes require explicit qualification

A single-source query can use `.field`.

For joins or correlated queries, implicit `.field` becomes ambiguous. Do not overload it with hidden left/right selection. Require aliases at the point where two row scopes exist.

Possible API-compatible V1:

```simple
users.join(orders, \u, o: u.id == o.user_id)
```

The query expression body still lowers to typed field references; aliases are only scope binders.

A later declarative form could be considered, but join aliases must remain explicit enough that source meaning is obvious.

---

## 3. Why this is stronger than normal Python dataframe syntax

Python dataframe APIs are productive but typically defer substantial schema and column-name validation to runtime. Pandas also warns that row iteration is generally slow and recommends vectorized operations when possible.

Simple can provide the same analytical surface while preserving:

- compile-time field existence,
- compile-time field type,
- compile-time nullability/optionality,
- compile-time row/result schema,
- ownership/effect information,
- known mutation/lifetime constraints,
- optimizer-visible field identity,
- target/layout information.

Kotlin DataFrame is a strong precedent: its compiler plugin generates type-safe column properties from schemas and statically interprets dataframe operations to update result schema. Simple can go further because record schemas are native language types rather than plugin-generated string-column façades.

External references:
- pandas User Guide: https://pandas.pydata.org/docs/user_guide/
- Kotlin DataFrame compiler plugin: https://kotlin.github.io/dataframe/compiler-plugin.html
- Kotlin DataFrame schemas: https://kotlin.github.io/dataframe/schemas.html

---

## 4. Python/pandas dataframe operation coverage -> strongly typed Simple

The pandas user guide covers construction, selection, missing data, operations, merge, grouping, reshaping, time series, categoricals, I/O, UDFs and window operations. The Simple design should map all important families, not only filter/project.

The table below is the target semantic coverage. Exact method spelling is illustrative; the logical operation and type rules matter more than matching pandas naming one-for-one.

| Python/pandas family | Typical Python | Proposed strongly typed Simple direction | Principal CollectionPlan form |
|---|---|---|---|
| Construct from records | `DataFrame(records)` | `val df: [Rec] = records` | `Source` |
| Construct from columns | `DataFrame({"a":...})` | typed struct/column constructor or dynamic `DataFrame` | `Source` |
| Column selection | `df["age"]` | `df[.age]` | `Field` |
| Multi-column projection | `df[["a","b"]]` | `df[.a, .b]` | `Project` |
| Boolean filter | `df[df.age >= 18]` | `df[.age >= 18]` | `Filter` |
| Filter + project | chained indexing | `df[.age >= 18][.name,.score]` | `Filter -> Project` |
| Row position | `iloc[i]` | ordinary `df[i]` when sequence/random access | `TakeRow/Index` |
| Slice rows | `iloc[a:b]` | existing `df[a:b]` | `Slice` |
| Label/key lookup | `loc[key]` | semantic key/index API, not overloaded row integer | `Lookup/IndexBy` |
| Add/replace field | `assign`, `df[x]=...` | `with(.total = .price * .qty)` or typed builder | `Map/ExtendRecord` |
| Drop field | `drop(columns=...)` | `drop(.large_blob)` | `Project` complement |
| Rename | `rename` | typed rename/schema conversion | `RenameField` |
| Cast | `astype` | compile-time cast expression | `Map/Cast` |
| Elementwise arithmetic | `df.a + df.b` | `.a + .b` inside expression | scalar expression IR |
| Broadcast scalar | `df.a + 1` | `.a + 1` | scalar expression IR |
| Null test | `isna/notna` | `.x.?`, `is_nil(.x)` or normal Option operations | scalar expression IR |
| Fill/coalesce | `fillna` | `.x ?? default` / typed fill | expression IR |
| Drop missing | `dropna` | filter on Option validity | `Filter` |
| Distinct | `drop_duplicates`, `unique` | `distinct_by(.key)` | `DistinctBy` |
| Count distinct | `nunique` | `count_distinct(.key)` | aggregate/distinct |
| Sort | `sort_values` | `sort_by(.key)` | `SortBy` |
| Top/bottom K | `nlargest`, `nsmallest` | `top(k, by=.score)` | `TopK` |
| Group aggregation | `groupby(...).agg(...)` | `group_by(.team).agg(...)` | `GroupBy + Aggregate` |
| Group transform | `groupby.transform` | grouped map/window-like op | `GroupTransform` |
| Group filter | `groupby.filter` | group predicate | `GroupFilter` |
| Inner/left/right/full join | `merge` | typed `join` variants | `JoinBy/LeftJoinBy/...` |
| Existence/membership join | `isin`, semi join | `contains`, `any`, query predicate | `SemiJoinBy` |
| Anti join | negated membership | typed anti join | `AntiJoinBy` |
| As-of join | `merge_asof` | `asof_join` requiring ordered key | `AsOfJoin` |
| Concat rows | `concat(axis=0)` | collection append/concat | `ConcatRows` |
| Concat columns | `concat(axis=1)` | schema merge with equal cardinality proof | `Zip/ConcatCols` |
| Pivot | `pivot/pivot_table` | typed only when output categories known; otherwise dynamic schema | `Pivot` |
| Melt/unpivot | `melt` | typed long-form sum/value representation | `Melt` |
| Stack/unstack | hierarchical reshape | typed reshape when dimensions/schema known | `Reshape` |
| Explode | `explode` | flatten list-valued field | `FlatMap` |
| Transpose | `T` | usually dynamic/matrix path; not record collection default | ndarray/dynamic DF |
| Rank | `rank` | `.rank(by=...)` | `WindowRank` |
| Shift/lag/lead | `shift` | typed window lag/lead | `Window` |
| Diff/pct_change | methods | window expression | `Window` |
| Cumulative sum/min/max | `cumsum` etc. | scan/prefix ops | `Scan` |
| Rolling | `rolling` | typed window | `Window` |
| Expanding | `expanding` | prefix aggregate | `Scan/Window` |
| Exponential window | `ewm` | recurrence kernel | `WindowRecurrence` |
| Resample/time bucket | `resample` | typed temporal grouping | `TimeGroup` |
| String ops | `.str.*` | normal typed `text` column expressions | scalar/vector expression |
| Datetime ops | `.dt.*` | normal date/time typed fields | scalar/vector expression |
| Categorical | `Categorical` | enum/symbol/dictionary encoding plan | physical representation |
| Query/eval strings | `query/eval` | avoid strings; native expressions are already AST | direct QueryExpr |
| Element UDF | `map` | typed `map`; optimizer barrier unless analyzable/pure | `MapOpaque/MapKnown` |
| Row/column UDF | `apply` | typed lambda; try inline/effect summary, else barrier | opaque plan node |
| Pipe | `pipe` | ordinary function composition | may inline to plan |
| CSV/JSON/Parquet | readers | typed schema parameter/inference + runtime validation | `ScanSource` |
| Arrow/database input | connectors | typed schema or dynamic `DataFrame` | `ScanSource` |

### 4.1 Dynamic-schema boundary

Not every pandas operation can preserve a statically known record schema.

Examples:

- pivot where output columns depend on runtime values,
- arbitrary JSON whose fields are discovered at runtime,
- runtime strings selecting columns,
- arbitrary UDF returning unknown-shaped objects.

For these cases:

```text
col<Record> / typed dataframe path
          │
          ├─ statically known schema -> remain typed
          │
          └─ runtime-dependent schema -> DynamicDataFrame / DataFrame
```

Do not make the entire typed system dynamic because a minority of operations are dynamic.

Kotlin DataFrame reaches the same general boundary: compile-time-known arguments can update schema statically; data-dependent/external schemas require explicit schema or dynamic handling.

---

## 5. Query expression IR

`.field` should lower to a compact scalar-expression tree independent of the main AST after typed binding.

```text
enum QueryExprKind:
    Field(FieldId)
    Literal(Const)
    Parameter(ValueId)

    Add, Sub, Mul, Div, Mod
    Eq, Ne, Lt, Le, Gt, Ge
    And, Or, Not
    IsNil, Coalesce
    Cast

    Intrinsic(QueryIntrinsicId)
    PureCall(FunctionId)       # only with usable effect/cost summary
    OpaqueCall(FunctionId)     # optimizer barrier
```

Important metadata per expression:

```text
QueryExprFacts:
    type
    nullable
    effects
    deterministic
    may_throw
    cost
    vectorizable
    gpu_legal
    referenced_fields
```

This IR allows expression simplification without rewalking the full language AST.

### 5.1 Extend CollectionPlan, do not fork it

Add or refine plan nodes as needed:

```text
Project(fields/expressions)
ExtendRecord(derived_fields)
Aggregate
GroupAggregate
Window
TopK
Limit
Slice
Pivot
Melt
Zip
AsofJoin
ScanSource
Materialize
```

All nodes carry:

```text
cardinality
ordering
uniqueness/keys
required fields
effects
cost
memory estimate
source span
schema
```

---

## 6. Optimization catalogue

This section collects optimizer techniques from analytical engines, dataframe compilers, array compilers, and conventional compiler passes. The important rule is to classify them by **legality cost**, **planning cost**, and **optimization level**.

### 6.1 Scalar/query-expression rewrites

Cheap, local rewrites:

- constant folding;
- algebraic identities;
- boolean simplification;
- null/Option simplification;
- comparison normalization;
- move constants across equality where safe (`x + 1 == 6` -> `x == 5`);
- range combination (`x >= 3 && x >= 5` -> `x >= 5`);
- impossible-range elimination;
- redundant cast elimination;
- common scalar subexpression elimination;
- normalize commutative expressions for matching;
- replace expensive recognized expressions with cheaper equivalents;
- strength reduction;
- fold constant field expressions.

These should share normal optimizer expression infrastructure where possible.

### 6.2 Pipeline fusion and materialization elimination

```text
Filter -> Filter            => one Filter
Project -> Project          => one Project
Map -> Map                  => fused map if effects permit
Filter -> Map -> Collect    => one traversal/builder
Filter -> Project           => one scan/kernel
Map -> Reduce               => fused producer/consumer
```

Avoid:

- materialized intermediate boolean arrays when not semantically observable;
- materialized filtered records before projection;
- per-element closure objects;
- tuple/row objects when fields can remain SSA values or columns.

This is the same general principle demonstrated by Futhark-style fusion and Weld: keep high-level data-parallel structure visible long enough to fuse across library-style operators.

### 6.3 Predicate pushdown

Move filters as close as legality allows to their source.

Benefits:

- fewer rows through later operators;
- less memory traffic;
- smaller hash tables/grouping states;
- fewer transferred bytes for GPU/offload;
- potential source-level row-group/index pruning.

Also propagate equalities:

```text
left.id == right.id
left.id == 5

=> right.id == 5
```

when null/equality semantics permit.

### 6.4 Projection pushdown / column pruning

Compute required-field sets backward from outputs and predicates.

```simple
users[.age >= 18][.name, .score]
```

needs only:

```text
age   predicate
name  output
score output
```

This fact should feed:

- scan-source column selection,
- storage layout planning,
- host-device transfer selection,
- late materialization,
- field-access profiling.

### 6.5 Limit/slice pushdown

`take`, `head`, known slices and limits should move toward the source where ordering semantics allow.

A plan such as:

```text
Project -> Limit(10)
```

can frequently become:

```text
Limit(10) -> Project
```

and source scans can stop early.

### 6.6 Filter ordering

For independent conjunction terms, evaluate according to a cost/selectivity model:

```text
cheap selective comparisons
    before
expensive regex/hash/UDF conditions
```

Only reorder when effects/throws/order observability permit.

### 6.7 Index synthesis and access-path selection

Repeated predicates should generate candidates:

```text
@id == x               -> hash/direct index
@small_dense_id == x   -> direct array/bitset
@timestamp range       -> sorted/B-tree/range index
@category == c         -> dictionary/bitmap/hash index
prefix(text)           -> radix/FST candidate where justified
```

Indexes can be:

- temporary query-plan indexes,
- collection-lifetime secondary indexes,
- frozen indexes after build phase,
- profile-selected persistent physical choices.

Do not synthesize an index if build cost + memory exceeds predicted saved work.

### 6.8 Join recognition

Recognize equivalent semantics from:

- explicit `join`,
- membership tests,
- nested `find/any` patterns,
- nested loops with equality conditions,
- dataframe filters over paired sources,
- cross product + equality filter.

Turn them into logical join/semi-join/anti-join nodes before physical selection.

### 6.9 Join algorithm selection

Candidates:

```text
nested loop       tiny side / non-indexable condition
hash join         equality, enough memory
merge join        compatible sorted inputs
index join        persistent index exists
direct-index      dense integer key
bitset semi-join  dense/small membership domain
GPU hash join     resident/batched, supported key semantics
```

Cost model must include:

- build/probe cardinality,
- key width,
- expected duplicates,
- ordering requirement,
- memory budget,
- residency/transfer,
- existing index availability,
- reuse count.

### 6.10 Join ordering

For multiple joins, cardinality explosions are a major risk.

O2 should use bounded heuristics.

O3 may use bounded dynamic programming for a small join graph, then fall back to greedy/heuristic planning when relation count exceeds a configured cap.

Never use factorial exhaustive search.

### 6.11 Dynamic/runtime join filters

When building a hash table on the smaller side, derive min/max or other inexpensive filters and apply them to the probe side where safe. DuckDB uses this style of dynamic join filter pushdown.

For Simple, only enable this where extra statistics collection and branch/filter overhead is measured profitable.

### 6.12 Distinct/dedup optimization

Replace quadratic "growing seen list + linear find" with:

- hash distinct expected O(n),
- sorted distinct O(n log n),
- bitset/direct set for dense integral domains,
- adjacent dedup O(n) when already ordered,
- dictionary-code dedup for categorical/text.

This is immediately relevant to current `std.df` unique implementations.

### 6.13 Group-by strategy

Candidates:

- hash group,
- sort group,
- direct-index group,
- dictionary-code group,
- streaming group for preordered keys.

Use cardinality estimates/profile information to choose.

### 6.14 Aggregate fusion

For:

```text
group_by(key).agg(sum(x), count(), min(y), max(y))
```

use one grouping traversal and one state per group rather than four independent group traversals.

Likewise, fuse multiple global reductions when legal.

### 6.15 Sort elimination and reuse

Track ordering properties.

Avoid repeated sorting when:

- source is already ordered by compatible key;
- a previous sort dominates and no relevant mutation occurs;
- merge join can reuse order;
- later window operation can reuse a sort.

### 6.16 Top-K / partial selection

```text
sort_by(score).take(k)
```

should become `TopK` when ordering/tie semantics permit.

This avoids full O(n log n) sorting for small `k`; heap/selection implementations can approach O(n log k) or better specialized selection.

### 6.17 Window optimization

Prevent naïve repeated recomputation:

- rolling sum/mean: subtract outgoing + add incoming -> O(n), not O(n*w);
- expanding sum/min/max: prefix state -> O(n), not O(n²);
- cumulative operations: scan/prefix kernel;
- lag/lead: offset load, no per-row search;
- rank: reuse sort/order info;
- multiple windows with same partition/order: share partitioning and sort;
- GPU: segmented scans/window kernels when profitable.

### 6.18 Reshape optimization

For pivot/melt/explode:

- derive cardinality bounds before allocation;
- reserve output when possible;
- warn on multiplicative/unbounded explode;
- dictionary encode pivot keys;
- avoid row-object construction;
- retain column vectors/views where possible.

### 6.19 Dictionary/categorical encoding

For low-cardinality `text`, enums or symbols:

```text
values -> compact integer codes + dictionary
```

Benefits:

- lower memory,
- faster equality/grouping/join,
- SIMD-friendly codes,
- reduced GPU transfer.

Do not apply if dictionary/build overhead or unstable mutation pattern dominates.

### 6.20 Common subplan elimination

When a logical subplan is used multiple times:

- share it,
- cache/materialize only if profitable,
- avoid reevaluating expensive scans or filters.

This is distinct from scalar CSE.

### 6.21 Late materialization

Carry row IDs / narrow key columns through selective joins/filters, then fetch wide/cold fields near final output.

Especially useful for:

- wide records,
- large text/blob fields,
- GPU filters on small scalar columns,
- sparse final result sets.

### 6.22 Source pruning

For CSV/Parquet/Arrow/database-backed sources:

- projection pruning;
- predicate pushdown;
- row-group/partition pruning;
- limit pushdown;
- statistics/min-max pruning;
- dictionary predicate use.

### 6.23 SIMD planning

Recognize:

- contiguous primitive columns,
- aligned/known layout,
- mask-generating predicates,
- vector reductions,
- gather/scatter cost.

AoSoA width should come from target/layout planning rather than being hard-coded in dataframe code.

### 6.24 GPU planning

GPU candidates include:

- filter + project fusion,
- map/broadcast expressions,
- reductions,
- group-by where implementation exists,
- sort/top-k,
- joins,
- scans/windows,
- dictionary encoding.

But GPU selection must include:

```text
transfer cost
launch/synchronization cost
resident-state reuse
output cardinality/compaction cost
peak device memory
supported types/effects
```

A large collection is not automatically a GPU workload.

---

## 7. O(n²) bug-prevention matrix

A core objective is not merely to make declarative syntax faster; it is to **prevent or expose accidental complexity regressions**.

| Pattern | Naïve complexity | Planner rewrite/candidate | Typical planned complexity | If rewrite blocked |
|---|---:|---|---:|---|
| `for x in A: B.contains(key(x))` with linear B | O(A*B) | hash/bitset semi-join | expected O(A+B) | COLL diagnostic |
| nested equality find | O(A*B) | hash/merge/index join | O(A+B) expected or O(A log B) | diagnostic with blocker |
| cross product + equality filter | O(A*B) materialization | recognize join | join-dependent | reject/warn explosion |
| large `x in [v1..vm]` per row | O(n*m) | hash set / MARK/semi join | O(n+m) expected | warn if m unbounded |
| growing `seen` array for unique | O(n²) | hash/sort/direct distinct | O(n) expected / O(n log n) | diagnostic |
| group-by by scanning existing groups | O(n*g) up to O(n²) | hash/direct/sort group | O(n) expected / O(n log n) | diagnostic |
| repeated equality filter for each key | O(k*n) | build `IndexBy` once | O(n+k) expected | suggest/index remark |
| repeated sort unchanged input | O(k*n log n) | hoist/reuse sort/index | O(n log n + uses) | COLL repeated_sort |
| sort all then head(k) | O(n log n) | TopK | O(n log k) typical | remark |
| expanding aggregate recomputed each row | O(n²) | prefix/scan state | O(n) | warn if opaque UDF |
| rolling width w recomputed | O(n*w) | incremental window | O(n) for supported agg | UDF barrier remark |
| concat immutable array in loop | O(n²) copying | builder/reserve | O(n) amortized | existing COLL001 family |
| string concat in loop | O(total²) copying | string builder | O(total) amortized | existing COLL006 family |
| remove first element repeatedly | O(n²) shifting | deque/cursor/ring | O(n) total | existing COLL003 family |
| repeated UTF-8 codepoint indexing | O(n²) | iterator/index/cache | O(n) traversal | existing COLL012 direction |
| row-object creation per element | heavy O(n) allocations | scalar replacement/column loop | O(n), low alloc | performance remark |
| lookup column by string every row | hash/string O(n*L) | compile-time FieldId | O(n) fixed field access | dynamic-schema only |
| repeated string hash/group key | O(n*L) each op | intern/dictionary encode | integer operations after build | profile candidate |
| explode nested lists with unknown size | multiplicative | cardinality bound + reserve | unavoidable output-sensitive | warn on unbounded output |
| join order creates huge intermediate | potentially multiplicative | join ordering/cardinality | minimized intermediates | O3/PGO warning |

### 7.1 Do not equate O(n²) with automatically wrong

For a collection statically/profilingly bounded to 4 elements, a simple linear/nested plan may beat constructing a hash table.

Therefore planning uses:

```text
asymptotic cost
+ estimated cardinality
+ constant/build cost
+ memory cost
+ reuse count
```

The diagnostic should say both:

```text
symbolic worst/expected complexity
chosen physical plan and why
```

### 7.2 Prevent complexity regression in CI

Extend the existing planned `COLL017 complexity_regression` idea so stable benchmark/API sites can compare symbolic summaries across revisions:

```text
before: O(n)
after:  O(n²)
```

Only fail CI when confidence is high and input variables are comparable. Unknown callees/effects should produce incomplete evidence, not fabricated proof.

---

## 8. Optimization levels: dataframe/query planning must be budgeted

The optimizer must never become the next performance bug.

### 8.1 Proposed pass matrix

| Level | Query planning | Transform policy | Compile/interpreter budget |
|---|---|---|---|
| **O0 / None** | parse/type/query semantics only | no cost-driven restructuring; direct faithful lowering | minimum startup + memory |
| **O1 / Basic** | cheap local expression + one-pass pipeline canonicalization | constant fold, filter/project fusion, obvious projection pruning, trivial distinct/index choices, reserve | strict linear-ish analysis budget |
| **O2 / Standard (default)** | bounded relational/collection optimizer | pushdowns, fusion, O(n²) pattern recognition, join recognition, hash/direct index selection, group strategy, TopK, sort reuse, SIMD candidate planning | bounded worklists; no expensive global search |
| **O3 / Aggressive** | cost/profile-driven planning | join-order search with cap, secondary-index synthesis, layout feedback, late materialization, dictionary encoding, GPU/offload candidates, deeper common-subplan/window planning | explicit time/memory caps; fallback to O2 |
| **Size** | optimize peak/runtime/code size | compact layouts, avoid large code specialization/index duplication | prefer lower memory/code growth |
| **Debug** | preserve observability and source mapping | only semantics-safe cheap transforms; avoid transformations that obscure debugging unless transparent | predictable plan/source mapping |

### 8.2 O0 still needs semantic lowering

`df[.age >= 18][.name]` cannot mean “unimplemented” at O0.

O0 should directly execute the semantic operator chain, for example:

```text
scan rows
  -> evaluate predicate
  -> emit projected result
```

without invoking expensive plan enumeration.

That means dataframe syntax remains usable in interpreter/debug builds.

### 8.3 O1 should catch low-cost disasters

Some transformations are so cheap and important that O1 should do them:

- eliminate obvious intermediate materialization;
- fuse adjacent filter/project;
- turn a statically large repeated membership set into a basic index if proof and thresholds are trivial;
- reserve known output capacity;
- use prefix implementations for known cumulative aggregates;
- recognize directly quadratic stdlib patterns where rewrite is mechanically safe.

### 8.4 O2 is the normal “performance safety” level

O2 should be the level at which developers expect common O(n²) collection mistakes to be:

1. automatically converted to a safe standard plan, or
2. reported with a complexity remark/lint if legality blocks conversion.

O2 must not rely on expensive combinatorial planning.

### 8.5 O3 is where global/cost/profile decisions belong

O3 may consume:

- collection `.sprof` summaries,
- field access profiles,
- cardinality/selectivity information,
- target SIMD/GPU information,
- existing physical representation facts.

It may produce more code variants and indexes, but must still obey memory/code-size budgets.

---

## 9. Optimizer-self performance architecture

This is a first-class requirement.

LLVM's modern pass-manager guidance is directly relevant: expensive analyses should be cached/reused, invalidated precisely, and passes over the same IR unit should be grouped for locality. LLVM also explicitly warns that allowing inner passes to trigger outer whole-module analyses can create quadratic compile time.

Simple should apply the same principle to CollectionPlan.

### 9.1 One shared analysis snapshot per revision

```text
CompilationRevision
   ├─ TypedCollectionFacts
   ├─ PerfFacts
   ├─ CollectionPlanProperties
   ├─ CardinalityFacts
   ├─ Ordering/UniquenessFacts
   ├─ Effect/AliasFacts
   └─ ProfileFacts
```

Passes query these caches rather than independently rescanning HIR/MIR.

### 9.2 Group plan passes by plan/function

Bad:

```text
run predicate pass over every function
run projection pass over every function
run fusion pass over every function
run cost pass over every function
```

Preferred:

```text
for each function/query-plan region:
    canonicalize
    simplify expressions
    push predicates/projections
    fuse
    physical-plan cheaply
```

This keeps plan nodes/facts hot and reduces repeated traversal.

### 9.3 Worklist, not blind whole-plan fixed point

When a rewrite changes node `N`, revisit:

```text
N
parent(N)
affected children
property dependents
```

not every node in every query.

### 9.4 Bound fixed-point rewrites

Expression simplification may run to a fixed point, but enforce:

```text
rewrite_iteration_cap
node_growth_cap
per-plan time budget
```

If exceeded:

```text
stop at last valid plan
emit optional optimizer-budget remark
```

Never make optimization failure a compile failure for ordinary performance transforms.

### 9.5 Hash-cons/canonical expression identities

Use structural IDs/hashes so CSE and equality comparison do not repeatedly serialize full expressions into text keys.

Current Simple optimizer code has historically used text-keyed maps in some places; dataframe/query IR should use compact numeric IDs from the start.

### 9.6 Bounded join-order search

Suggested policy:

```text
relations <= 6 or configured cap:
    O3 bounded DP/search
else:
    greedy selectivity/cardinality heuristic
```

Exact threshold must be benchmarked.

O2 should normally use greedy/left-deep heuristics unless the graph is tiny.

### 9.7 Arena/pool allocation for transient plan nodes

Optimization produces many short-lived nodes.

Prefer:

- bump/arena allocation per compilation revision or query region,
- interned expression nodes,
- compact vectors/IDs,
- no per-node general heap allocator where avoidable.

Release the entire plan arena when the revision/region is discarded.

### 9.8 Incremental invalidation

A source change in one function should not rebuild CollectionPlan for all modules.

Cache key should include:

```text
function/HIR digest
operation-registry digest
optimization-level
profile digest (when consumed)
target/layout capability digest
```

### 9.9 Optimizer metrics

Every optimized build should be able to report:

```text
query_plans_seen
query_nodes_before/after
optimizer_time_total
analysis_time
rewrite_time
physical_plan_time
join_search_time
peak_plan_memory
rewrites_applied by rule
rewrites_rejected by reason
budget_exhaustions
```

This allows Simple's optimizer to be profiled by the same performance infrastructure it improves.

---

## 10. Interpreter design: fast cold path, optimized hot path

The interpreter must not instantiate the full O3 optimizer for each one-line REPL query.

### 10.1 Cold path

At parse/type time produce compact query bytecode/plan nodes:

```text
LOAD_FIELD age
CONST_I32 18
GE
FILTER
LOAD_FIELD name
PROJECT 1
```

or equivalent typed compact operations.

Execute directly using:

- current physical container interface,
- no row-object allocation where possible,
- no intermediate bool/filtered dataframe when fusion is trivial.

### 10.2 Lightweight O1/O2 interpreter planner

For repeated interpreted operations, cheap plan canonicalization can run once and cache by:

```text
query-plan hash
record type/layout generation
collection capability generation
```

### 10.3 Hotspot tier

When existing interpreter/JIT hotness thresholds are reached:

```text
query plan
  -> optimized physical plan
  -> specialized iterator/SIMD/JIT kernel
```

Profile information can include:

- actual collection sizes,
- predicate hit ratio,
- operation counts,
- stable field use,
- update/lookup ratios.

### 10.4 Deoptimization

If a specialized plan assumed:

- representation generation,
- schema/type identity,
- frozen key set,
- device residency,

and the assumption changes, fall back to generic interpreter plan or replan at a safe boundary.

### 10.5 Bound interpreter plan caches

Use an LRU/clock or generational cache with explicit memory budget. Query optimization must not turn the interpreter into an unbounded code/plan cache.

---

## 11. GPU-friendly parsing

### 11.1 `.field` is structurally useful

The lexer can classify:

```text
DOT IDENT
```

inside an expression as a potential implicit field reference without binding the field.

The GPU/local parser can emit:

```text
ImplicitFieldRef(name_token_id)
```

The later local/type stage resolves it against the query receiver's record element type.

This is compatible with Simple's planned GPU frontend division where valid-source structural/token/grammar work is accelerated while global binding/error recovery remain CPU-owned.

### 11.2 Do not require first-token query classification

A valid expression may begin with parentheses:

```simple
df[(.age >= 18) and .active]
```

The structural parser should not need a special `[.` dispatch rule for correctness. It can parse brackets generically and tag `.identifier` nodes.

### 11.3 One-pass language does not mean one kernel

The existing GPU parser design correctly states that one-pass language semantics do not imply one literal GPU kernel/memory read. GPU implementation may use:

```text
classification
count
prefix scan
exact reservation
emit
```

stages while still avoiding semantic source reparse.

### 11.4 Keep dot-number ambiguity tests

Simple already has regression coverage for `.`, numbers, tuple indexing, ranges and floats. Add cases for:

```simple
df[.x]
df[.x > 0]
df[(.x > 0) and (.y < 1.0)]
tuple.0
nested.0.1
0.5
1..2
1..=2
1...
```

Canonical lexer rule:

```text
DOT + identifier-start -> Dot token + identifier
DOT + digit            -> existing tuple/member context rules
leading fractional     -> require 0.5, not .5
```

if consistent with final language spec.

### 11.5 Flat GPU parser output

Avoid pointer-rich query ASTs on device.

Use SoA/flat records such as:

```text
QueryNodeKind[]
child_begin[]
child_count[]
payload_id[]
source_span[]
```

or direct Parsed-HIR sidecars compatible with the canonical parser framework.

---

## 12. Execution planning: scalar, SIMD, GPU

### 12.1 Scalar baseline is authoritative

Every logical query operation needs a simple, correct scalar implementation. GPU/SIMD are acceleration providers, not semantic authorities.

### 12.2 SIMD example

```simple
df[.age >= 18][.score]
```

SoA/AoSoA physical form can become:

```text
load age vector
compare >= 18 -> mask
masked gather/load score
compact/store result
```

### 12.3 GPU example

Logical:

```text
Filter(age >= 18)
Project(name, score)
```

Possible GPU stages:

```text
predicate kernel
count/scan for compaction
scatter projected fields
```

or a one/few-kernel warp-compact variant when measured better.

Do not expose kernel count as language semantics.

### 12.4 Residency-aware optimization

If data is already device resident, the threshold for GPU work is much lower than if every query requires PCIe transfer.

Planning therefore needs:

```text
current_residency
required_fields
transfer_bytes
output estimate
reuse horizon
```

---

## 13. Physical data/layout feedback

Query planning and storage planning must cooperate, but remain separate layers.

Example profile:

```text
95% of hot operations:
    predicate: energy
    outputs: x,y,z

cold fields:
    name, metadata, debug_blob
```

This should feed the existing layout system as evidence for:

```text
SoA/AoSoA for energy,x,y,z
hot/cold split for large cold fields
```

not cause QueryPlan to define its own `SoA` enum.

### 13.1 Arrow-inspired physical concepts

Apache Arrow's columnar format is a useful interoperability/reference model because it emphasizes:

- adjacency for sequential scans,
- O(1) random access,
- SIMD/vectorization-friendly buffers,
- struct values represented by child arrays,
- dictionary encoding,
- validity bitmaps,
- relocatable/zero-copy-friendly layouts.

Simple should not blindly adopt Arrow as its in-memory representation, but its typed column-buffer concepts are a strong FFI/data-exchange target.

Reference: https://arrow.apache.org/docs/format/Columnar.html

---

## 14. Collection profile integration

This report uses the profile architecture from the first adaptive-container report.

For query/dataframe planning, extend per-site/profile evidence with:

```text
QueryProfile:
    query_site_id
    execution_count

    input_size histogram
    output_size histogram
    selectivity histogram

    fields_read
    fields_written

    filter_cost samples
    join side cardinalities
    group cardinality

    materialized_bytes
    temp_peak_bytes

    scalar_time
    simd_time (sampled/candidate)
    gpu_time / transfer_time where measured
```

Profile data remains **evidence**, not correctness proof.

### 14.1 Profiler must cooperate with normal Simple perf

Use the same execution/session identities so a developer can correlate:

```text
function is hot
query site inside it is hot
query spends 70% in hash build
collection size p95 = 2M
GPU transfer would be 160 MB
```

Avoid a separate telemetry universe.

---

## 15. UDFs and optimizer barriers

Python's dataframe ecosystem uses `apply`/UDFs heavily, but pandas documentation also recommends vectorized operations where possible because Python-level row iteration/calls are expensive.

Simple should classify lambdas/functions:

```text
AnalyzablePure
AnalyzableEffectful
OpaquePure
OpaqueEffectful
```

### 15.1 Analyzable pure UDF

If a small Simple lambda can be inlined into QueryExpr and has safe effect facts:

```simple
df.map \r: r.x * 2 + 1
```

can still fuse/vectorize/GPU-lower.

### 15.2 Opaque UDF

Opaque FFI/dynamic callbacks become optimization barriers:

- no reordering across observable effects;
- no GPU execution unless a provider exists;
- cost marked unknown/profiled;
- warn when opaque callback creates a hot O(n²) shape.

### 15.3 Row UDF warning

When code creates row objects only to access a few fields, emit a performance remark suggesting a typed field expression or analyzable lambda.

---

## 16. Missing/null semantics must be explicit

Dataframe optimizers can become incorrect if SQL-style null, pandas NA, and language Option semantics are conflated.

For statically typed record collections, prefer language-native:

```text
T?
Option<T>
```

and define query comparison/filter semantics precisely.

Examples needing specification:

```text
nil == nil
filter predicate yielding nil
join keys containing nil
sort order of nil
aggregate skip/include nil
```

Do not copy SQL or pandas behavior implicitly. Make it a Simple semantic contract and encode it in optimizer legality rules.

Dynamic `std.df` compatibility may retain pandas-like missing-mask behaviors where documented.

---

## 17. Ordering, stability, and deterministic semantics

Many physical rewrites change iteration order unless constrained.

Plan properties need:

```text
Unordered
PreservesInputOrder
SortedBy(key...)
StableWithinEqualKeys
```

Examples:

- hash distinct may reorder values;
- hash group may reorder groups;
- hash join may reorder matches;
- parallel/GPU execution may reorder output.

If the semantic API promises stable order, use a stable physical algorithm or reconstruct order using row IDs. Never silently change it for speed.

---

## 18. Mutation, views and COW

Dataframe-style expressions often look value-oriented:

```simple
val y = x[.age >= 18]
```

The physical result may be:

- materialized collection,
- index/selection view,
- mask view,
- borrowed filtered range,
- lazy plan.

The representation must not violate Simple's ownership/mutation semantics.

Planner decisions need:

```text
escape
alias
lifetime
mutation
COW uniqueness
thread/device ownership
```

A view optimization is legal only when later mutation/destruction behavior remains correct.

---

## 19. Migration plan for `std.df`

### Stage A — typed collections first

Implement `.field` + QueryExpr + CollectionPlan lowering over normal `col<Record>`.

Do not block this on fully refactoring `std.df`.

### Stage B — share kernels

Have dynamic `Series`/`DataFrame` use common scalar/SIMD kernels for operations such as:

- filter,
- distinct,
- sort/top-k,
- grouping,
- joins,
- windows.

### Stage C — expose dynamic source as typed when schema is supplied

```simple
val df = DataFrame.read_csv(path)
val typed = df.cast<UserRow>()?
```

After runtime schema validation, `typed` can enter the static query path.

### Stage D — optimize compatible dynamic plans

Dynamic columns still get QueryPlan optimization using runtime `FieldId/SymbolId`; they simply lack full compile-time schema proof.

---

## 20. Proposed compiler pass pipeline

### Frontend / typed HIR

```text
Parse `.field`
    ↓
ImplicitFieldRef
    ↓
resolve against collection row type
    ↓
Typed QueryExpr / typed bracket query
```

### Collection planning

```text
Collect logical operations
    ↓
Canonicalize into CollectionPlan
    ↓
derive schema/cardinality/order/uniqueness/effects/cost
```

### O1 local pipeline

```text
query expression simplify
adjacent filter/project fusion
required-field calculation
known capacity/reserve
```

### O2 standard pipeline

```text
complexity pattern detection
predicate/project/limit pushdown
pipeline fusion
join/semi-join recognition
basic access-path/index selection
hash/direct/sort group choice
top-k/sort reuse
window scan recognition
SIMD legality candidates
```

### O3 aggressive pipeline

```text
profile/statistics import
bounded join-order search
secondary index synthesis
common subplan/materialization costing
late materialization
layout feedback/dictionary candidates
GPU/offload candidate costing
multi-version/hot-plan candidates
```

### MIR/backend

```text
PhysicalCollectionPlan
    ↓
verified MIR lowering
    ↓
scalar / SIMD / GPU provider
```

---

## 21. Compile-time and memory budgets

Introduce explicit optimizer budgets, configurable via normal optimization config/SDN rather than new language syntax.

Illustrative fields:

```sdn
query_optimizer:
    o2:
        max_plan_nodes: 20000
        max_rewrite_rounds: 4
        max_join_search_relations: 4
        max_time_ms_per_module: 50

    o3:
        max_plan_nodes: 100000
        max_rewrite_rounds: 8
        max_join_search_relations: 7
        max_time_ms_per_module: 500
        max_extra_code_bytes: ...
        max_index_memory_ratio: ...
```

Exact defaults must be established by compiler benchmarks, not guessed into production.

When a budget is reached:

```text
keep last valid plan
fall back to cheaper planner
record receipt/reason
continue compilation
```

### 21.1 Required compiler benchmarks

Measure at every optimization level:

```text
wall compile time
frontend time
CollectionPlan analysis time
query optimizer time
MIR optimizer time
peak RSS
plan-node peak
analysis-cache peak
binary size
```

Corpus categories:

- many tiny functions/no dataframe use;
- many tiny dataframe queries;
- one huge expression/query;
- wide record schemas;
- long chained transforms;
- many joins;
- generated source;
- interpreter startup/REPL.

A dataframe feature that slows ordinary programs materially when unused is a design failure.

---

## 22. Runtime performance and memory acceptance metrics

For each benchmark capture:

```text
rows/s
latency
allocations
bytes allocated
peak RSS
bytes scanned
fields/columns scanned
intermediate rows/bytes
hash/index build bytes
SIMD utilization when measurable
GPU transfer bytes
device peak memory
kernel count/syncs
```

Also record plan-independent correctness checksums.

### Required algorithmic scaling tests

For sizes such as:

```text
1K, 2K, 4K, 8K, 16K, ...
```

fit/inspect growth for known scenarios so quadratic regressions are caught even when absolute timing noise hides them.

---

## 23. Diagnostics and optimizer remarks

Examples:

```text
remark[COLL-PLAN]: converted repeated membership scan to hash semi-join
  before: expected O(orders * users)
  after:  expected O(orders + users)
  index build: users.len entries
  reason: equality key User.id is hashable and callback is pure
```

```text
warning[COLL010]: repeated linear lookup inside dynamic iteration
  estimated: O(a.len * b.len)
  rewrite unavailable:
    equality callback calls an effectful function
  alternatives:
    precompute an index outside the loop
    make key extraction pure
```

```text
remark[QUERY-BUDGET]: aggressive query optimization stopped at configured budget
  retained valid O2 plan
  explored joins: 7
  elapsed planner time: ...
```

No claim of a transform should be emitted unless that transform actually executed.

---

## 24. Correctness/proof gates

Every transformation needs a specific legality gate.

At minimum:

- field/type validity;
- alias/effect proof;
- callback purity/order behavior;
- ordering/stability requirements;
- null/Option semantics;
- exceptions/traps;
- allocation/destruction timing where observable;
- concurrency/atomic/volatile constraints;
- ownership/borrow/escape constraints;
- overflow/FP reassociation rules;
- device/provider feature support;
- backend semantic parity.

Hash/index rewrites additionally require correct equality/hash contracts.

Join rewrites require exact duplicate/multiplicity semantics.

Window rewrites require identical boundary/min-period/null behavior.

---

## 25. Implementation waves

### Wave 0 — contracts and regression gates

1. Pin `.field` grammar semantics.
2. Add dot-number/query parser regression corpus.
3. Define typed query schema rules and null/order semantics.
4. Add optimizer compile-time/RSS baseline benchmarks.
5. Audit current `std.df` complexity and create focused scaling fixtures.

### Wave 1 — QueryExpr + static typed filter/project

1. Parse `ImplicitFieldRef`.
2. Resolve field against current collection row type.
3. Support:
   - `df[.field]`,
   - `df[predicate]` with `.field`,
   - `df[.a,.b]` projection.
4. Lower to CollectionPlan.
5. Scalar interpreter/native execution.
6. No aggressive planning yet.

### Wave 2 — cheap O1 fusion

1. Predicate/projection expression simplification.
2. Required-field calculation.
3. Filter/project fusion.
4. Intermediate materialization removal.
5. Capacity/reserve.

### Wave 3 — O2 complexity safety

1. Finish generic exact index substrate needed by planner.
2. Semi-join/membership recognition.
3. Distinct/group hash/direct plans.
4. repeated-filter `IndexBy` candidates.
5. TopK and repeated-sort reuse.
6. window prefix/incremental transforms.
7. COLL009–018 integration/remarks.

### Wave 4 — dataframe API breadth

1. typed assign/drop/rename/cast;
2. joins;
3. grouping/aggregates;
4. windows;
5. reshape/explode;
6. time/categorical typed operations;
7. dynamic-schema boundary.

### Wave 5 — SIMD + existing storage-layout integration

1. vector predicate kernels;
2. mask/compaction primitives;
3. reduction/group primitives;
4. feed hot-field facts to `StorageLayoutPlanV1`;
5. AoS/SoA/AoSoA performance corpus.

### Wave 6 — profile cooperation

1. `.sprof` query/site counters;
2. selectivity/cardinality profiles;
3. profile-guided access path/layout recommendations;
4. interpreter/JIT hot query plan cache;
5. plan receipt/provenance.

### Wave 7 — GPU execution

1. GPU parser conformance for `.field` syntax;
2. filter/project GPU baseline;
3. reduction/scan;
4. group/join only after correctness and memory gates;
5. resident dataset reuse;
6. transfer-aware planner.

### Wave 8 — O3 global planning

1. bounded join ordering;
2. common subplans;
3. late materialization;
4. secondary-index synthesis;
5. dictionary encoding;
6. runtime adaptive plans at safe boundaries.

---

## 26. Verification matrix

Every major operation needs parity across supported lanes.

| Dimension | Required cases |
|---|---|
| Execution | interpreter, JIT where applicable, native backends |
| Optimization | O0/O1/O2/O3, Debug, Size as relevant |
| Layout | AoS reference, admitted SoA/AoSoA |
| Target | scalar, SIMD variants, GPU when supported |
| Nullability | non-null, Option/missing |
| Cardinality | empty, one, tiny, medium, large |
| Key distribution | unique, duplicates, skewed, dense, sparse |
| Ordering | unordered, stable, pre-sorted |
| Mutation | immutable, build-then-read, mixed updates |
| UDF | pure analyzable, effectful, opaque |

Differential oracle:

```text
O0 scalar semantic execution
```

must match every optimized plan unless O0 itself is independently proven incorrect.

---

## 27. External research synthesis

### Pandas

Useful for operation coverage and user expectations, but its runtime/dynamic nature demonstrates why Simple should not simply copy its internal model. Pandas warns that dataframe row iteration is generally slow and recommends vectorized operations where possible.

References:
- https://pandas.pydata.org/docs/user_guide/
- https://pandas.pydata.org/docs/user_guide/basics.html
- https://pandas.pydata.org/docs/reference/frame.html
- https://pandas.pydata.org/docs/user_guide/groupby.html
- https://pandas.pydata.org/docs/user_guide/user_defined_functions.html

### Kotlin DataFrame compiler plugin

Strong evidence that compile-time schema tracking and generated typed column access is practical in a mainstream strongly typed language/toolchain.

References:
- https://kotlin.github.io/dataframe/compiler-plugin.html
- https://kotlin.github.io/dataframe/schemas.html

### Polars

Useful optimizer reference: predicate/projection/slice pushdown, common subplan elimination, expression simplification, join ordering, type coercion, cardinality estimation.

Reference:
- https://docs.pola.rs/user-guide/lazy/optimizations/

### DuckDB

Useful relational optimizer reference: expression rewriting, filter pushdown, join recognition/order, statistics propagation, filter reordering, IN-to-join rewriting, TopN, dynamic join filters, unused-column/late-materialization style passes.

References:
- https://duckdb.org/2024/11/14/optimizers
- https://duckdb.org/docs/current/internals/overview
- https://duckdb.org/docs/current/guides/performance/how_to_tune_workloads

### DataFusion

Useful rule-based logical/physical plan architecture reference for pushdowns, projection pruning, join/algorithm selection, statistics and extensible providers.

Reference:
- https://datafusion.apache.org/

### Apache Arrow

Useful physical/interop reference for columnar typed buffers, structs as child arrays, validity bitmaps, dictionary encoding, SIMD-friendly layout and zero-copy interchange.

Reference:
- https://arrow.apache.org/docs/format/Columnar.html

### Weld

Useful IR precedent: preserve lazy data-parallel semantics across library boundaries and perform fusion/data-movement optimization before hardware code generation.

Reference:
- https://arxiv.org/abs/1709.06416

### LLVM New Pass Manager

Critical reference for **optimizer performance itself**: cache analyses, invalidate precisely, group passes by IR unit, and avoid outer-scope recomputation from inner passes because it can create quadratic compile time.

Reference:
- https://llvm.org/docs/NewPassManager.html

---

## 28. Final architecture

```text
                         Simple source
                              │
        ┌─────────────────────┴─────────────────────┐
        │                                           │
 ordinary loops/map/filter                 typed query syntax
                                              `.field`
        │                                           │
        └─────────────────────┬─────────────────────┘
                              ▼
                        Typed HIR facts
                              │
                        QueryExpr nodes
                              │
                              ▼
                       CollectionPlan
                  logical semantics + facts
                              │
          ┌───────────────────┼────────────────────┐
          │                   │                    │
       O1 local            O2 standard          O3 aggressive
     simplification        complexity safety     cost/profile
          │                   │                    │
          └───────────────────┼────────────────────┘
                              ▼
                   PhysicalCollectionPlan
          ┌───────────────────┼──────────────────────┐
          │                   │                      │
      storage/index       layout plan           execution plan
 array/hash/tree/...   AoS/SoA/AoSoA/...    scalar/SIMD/GPU
          │                   │                      │
          └───────────────────┴──────────────────────┘
                              │
                         verified MIR
                              │
            interpreter / JIT / native / GPU
                              │
                        `.sprof` evidence
                              │
                     next plan / next build
```

### Final recommendation

Simple should not add “a dataframe object system” to normal strongly typed programs. Instead, make **typed collections relationally/queryable when the programmer uses declarative field expressions**, and feed those expressions into the same CollectionPlan that already exists for collection complexity optimization.

The distinctive value proposition is:

```text
Python-like dataframe brevity
+ native strong record typing
+ compiler-known field IDs
+ automatic O(n²) detection/removal
+ storage/index/layout planning
+ SIMD/GPU execution
+ profile-guided adaptation
+ bounded optimizer compile-time/memory cost
```

The most important implementation constraint is equally clear:

> **The query optimizer must be cheaper than the performance mistakes it prevents. O2 should use bounded, cached, mostly local/greedy planning; expensive global/profile/layout/GPU search belongs to O3 and must have explicit time/memory caps.**

---

## 29. Implementation design revision · 2026-11-29

The September report above preserves its original inspection and proposals. This revision defines the DataFrame lane of the [shared DataFrame and STile (Simple Tile) processing architecture](../../../04_architecture/compiler/dataframe_tile_processing_contract.md). It applies the shared PX-01–PX-10 requirements and adds DF-01–DF-12 below. All newly described API and backend behavior requires the implementation and evidence gates in this section.

### 29.1 Release baseline and code owners

The release worktree inspected for this revision contained the CollectionPlan implementation under [semantic performance analysis](../../../../src/compiler/35.semantics/perf/collection_plan.spl), with [unary HIR extraction](../../../../src/compiler/35.semantics/perf/collection_plan_extractor.spl) and [proof-gated algorithm selection](../../../../src/compiler/35.semantics/perf/collection_plan_selection.spl). Its existing architecture separates recognition, selection, verified MIR lowering, and execution evidence. The existing [column planner spec manual](../../../06_spec/03_system/app/compiler/feature/collection_planner_columns_spec.md) records its authored evidence status. These entry points and documents establish ownership. They give individual features only the qualification that their actual tests demonstrate. [Collection planner architecture](../../../04_architecture/collection_planner.md)

The earlier quadratic numeric unique example is historical. At this revision, [std.df](../../../../src/lib/nogc_sync_mut/df/mod.spl) uses [NumericJoinIndex](../../../../src/lib/nogc_sync_mut/df/numeric_index.spl) in both numeric unique functions. Preserve its observed first-occurrence behavior and missing/NaN/signed-zero rules in migration tests. Test expected and collision-heavy scaling separately because the existence of a hash index alone gives no worst-case guarantee. Retain the executable compatibility corpus while auditing other grouping and join paths.

CollectionPlan owns typed and dynamic relational planning. Typed HIR owns binding and effects. ProcessingIR owns eligible data-parallel kernels and tile semantics. The shared Processing Execution V1 boundary under `std.common.contracts.sosix` owns admitted execution and completion. The existing storage-layout and device owners retain allocation, layout, residency, and transfer authority. The DataFrame lane adds no scheduler and owns no new device allocation lifecycle. [SOSIX operations](../../../../src/lib/common/contracts/sosix/operation_v1.spl) · [SOSIX completions](../../../../src/lib/common/contracts/sosix/completion_v1.spl)

### 29.2 Observable contract

- **Typed source and rows.** Resolve implicit fields by scope and identity after parsing. The receiver's statically known record type defines the field paths. Existing index and slice expressions preserve their meanings. A bracket expression with an implicit field gets the typed column, predicate, or projection interpretation after type checking. Single-field selection returns a typed column view/expression as specified in Section 2. Predicate selection requires a Boolean result. An optional Boolean must be explicitly coalesced or otherwise handled. Multi-field projections establish a deterministic field order, diagnose duplicate output names, and preserve existing ABI rules at public boundaries. Capture values once according to normal evaluation and lifetime rules. Give each side of a join an explicit binder.
- **Collection contracts.** A finite `iter<Record>` can filter/project without random access. Operations requiring revisit, indexing, grouping, reordering, or finite materialization declare those requirements and introduce a bounded materialization or reject an unsupported unbounded source. `col<Record>` retains source order and collection-family constraints when the operation contract preserves them. Preserve row identities internally where output order or multiplicity needs them. Resolve query result type and ownership before any profile binding.
- **Missingness and comparison.** Typed expressions use the language's exact `Option<T>` and scalar operation semantics. Use the specified key contract for each operator. The proposed portable default for explicit join keys excludes missing keys from matching unless the operator has an explicit missing-key equality mode. Grouping/distinct can retain a single missing-key class. A selected output schema specifies unmatched-side nullability for outer joins. Keep typed Option treatment, dynamic `std.df` missing masks, IEEE NaNs, and provider-specific NULL behavior distinct. Test every admitted key type and operation together, including signed zero, NaNs, nested nulls, missing ordering, and empty populations.
- **Order, arithmetic and errors.** Portable filters and projections over ordered inputs retain row order. Stable sort and TopK break ties with source ordinal. An ordered join emits left rows in source order and their right matches in right input order, followed by unmatched right rows in right input order for a full join. Group output may require first-seen order if its public operation promises it. Preserve overflow, non-finite/rounding rules, exceptions, and error order wherever observable. Parallel reductions and window accelerators must prove each operation's permitted reassociation and empty/missing behavior. An explicit change in comparison, collation, timezone, precision, or null policy belongs to semantic identity.
- **Dynamic boundary.** Runtime-discovered fields and data-dependent shape become dynamic DataFrames with explicit schema, or use an explicitly validated target record schema. Checked conversion validates names, uniqueness, field type, nested shape, and nullable-to-non-null constraints before exposing typed values. Keep legacy dynamic errors and missing semantics through their API adapters. Dynamic data uses the same eligible physical kernels and checked preparation route with runtime field IDs.

### 29.3 Operation coverage and execution category

Every row in this inventory needs a standalone CPU reference implementation, an optimized CPU admission path, and an end-to-end composition test through the device-enabled profile. The optimized CPU path may deliberately reuse a reference kernel when that is a measured decision and the selected profile's qualified end-to-end behavior and performance still meet its gate. A strict device segment qualifies only the operation, type, effects, numeric policy, provider, and hardware that execute natively. The GPU-enabled profile stays usable for complete queries by binding planned host and device segments when its policy permits composition. Distinguish a profile designed to compose segments from a strict all-native request.

| Public operation family | Canonical plan and CPU implementation | Device/native specialization and composition boundary |
|---|---|---|
| Construct records, columns, typed/dynamic conversion | `Source`, checked builders, explicit schema validation, immutable batches/views | Adopt compatible resident batches through a checked lease or transfer; defer runtime schema discovery to host |
| Column/row selection, gather, slice, head/tail, limit, key lookup, concat rows/columns, zip | Field/Project, TakeRow/Gather, Slice/Limit, IndexBy, Concat/Zip; axis-appropriate bounds and length checks | Bounds/selection/gather and reorder kernels; retain equal-cardinality and order guards across segments |
| Predicates, filters, projections, derived/replace/drop/rename fields, casts | QueryExpr plus Filter/Project/ExtendRecord; streaming/column fusion | ProcessingIR masks, expression kernels, scan and stable compaction; preserve traps, invalid rows and out-of-range memory guards |
| Arithmetic, broadcast, Option/missing, fill/drop missing; text and date/time | Shared scalar expression, validity, encoding and calendar functions | SIMD/device primitive arithmetic and validity kernels. Route unsupported text, Unicode or calendar semantics through host segments |
| Distinct, count distinct, repeated membership/index | Stable hash/sort/direct/bitset plans depending on key facts and budget | Hash or sorted key/index kernels where equality and output order are qualified; keep local residuals for unrepresentable comparators |
| Sort, TopK, repeated-sort reuse | Stable sort, keyed heap/partial selection, reusable ordering proof | Stable device sorting/selection or restore order from ordinals; qualify ties, null ordering and output-limit correctness |
| Group aggregate, transform, filter, global aggregates | GroupBy and Aggregate or GroupTransform/GroupFilter; hash/sorted/stream/direct implementations. Fuse state once when legal | Segmented reduction/hash group and ordered merge for supported variants; dispatch arbitrary/effectful callbacks to their declared host boundary |
| Inner/left/right/full/semi/anti joins; intersection, difference, product | Explicit binary operators with duplicate-aware hash, merge, index, product paths; valid output bounds and stable merge | Admit supported keys and multiplicity. Carry left/right ordinals or restore stability, and bound skewed build/output memory. Prune only under verified null and comparison rules |
| As-of join and ordered positional alignment | AsOfJoin and ordered merge/binary search with direction, equality, tolerance and deterministic tie policy | Ordered merge/gather only for admitted keys and time semantics; host handles unmatched temporal/collation rules |
| Rank, lag/lead, diff/pct change; scans/cumulative, rolling, expanding, EWM | Window, Scan, WindowRecurrence; share partition/order; incremental deque/prefix/recurrence where exactly legal | Segmented sort/scan/window when dtype, order, null and numeric policies match. General/opaque window functions stay in host execution |
| Temporal grouping and resample | TimeGroup, explicit timezone/calendar/unit/origin/inclusion conventions | Numeric bucket kernels use semantics already normalized on host; time zone transitions use a qualified calendar implementation |
| Pivot, melt/unpivot, stack/unstack, explode, transpose, categorical | Cardinality-checked reshape; fixed typed pivot categories or dynamic result; explicit rank/layout path for transpose | Use dictionary/gather/scatter/compact primitives with proven output bounds. Build or validate runtime schema on host and retain validity and dictionary identity |
| Query composition, UDFs and apply | Known pure functions become QueryExpr/typed plan. Opaque/effectful callbacks form ordered host execution barriers | Offload only a proved lowering or admitted equivalent implementation. Host stages carry exact effects and sequencing for the full plan |
| Scan/write CSV, JSON, Parquet, Arrow and database relations | `ScanSource` and sink adapters with bounded streaming; typed validation, source and published-result provenance | Use existing SOSIX I/O, Arrow interchange or configured connectors. Admit exact/inexact/residual pushdown explicitly, and bind write effects and commit independently from read-only query execution |

Use this inventory to reconcile the detailed coverage table in Section 4 and the existing dynamic API. Include existing row and schema access, numeric series, categorical encoding, value counts, and CSV output in the compatibility corpus. Setup data, scan results, file writes, and external table mutations must have independent ownership and cleanup rules. A source that is dynamically read or effectful stays behind the corresponding connector or host boundary even when later stages use a device.

### 29.4 Switching and full usable profiles

Configure the prepared session through the shared SDN/variation owner. With an identical normalized application and semantic plan digest, switching a profile may change code artifacts, execution provider, storage, partitioning, batching, I/O pushdown and device transfers. It preserves the result type, allowed result values, error contract, effects, and order guarantees.

| Profile | Required usable implementation | Qualification |
|---|---|---|
| CPU reference | Built-in pure Simple scalar execution for the full portable operation inventory and dynamic compatibility bridge. Clear errors for malformed sources and explicit unsupported input types | Run the portable contract and legacy corpus with no optional provider packages. Retain this as an independent oracle for optimized CPU and accelerator routes |
| CPU optimized | Full portable query route with column and iterator kernels, bounded optimizer, memory-budgeted hash/sort/stream alternatives, SIMD where qualified, and native host execution as its normal path | Run the same corpus against the oracle with the reference override disabled for accelerated cases. Measure scaling, peak memory, cold/warm preparation and throughput separately |
| Device enabled | Full end-to-end application queries through one prepared host/device plan. Initial necessary native segments include numeric filter/project, reductions/scans and gather/compaction; extend to joins, grouping, sorting and supported windows. The ordinary profile includes only explicitly allowed host segments for other operations | Test fixed admitted hardware/API/device-driver combinations with device-origin output for claimed native segments. Verify input residency, transfer bounds, zero-copy or copy evidence, and a query crossing host/device boundaries. Reject coverage gaps in strict native mode before submission |
| Tabular connector | Native file connectors and a configured Arrow/ADBC database connector with typed and dynamic schema admission, parameter binding, bounded batch backpressure, projection/filter pushdown, and checked hosted residuals | Use real connector fixtures with retry and cancellation tests. For a database, prove snapshot/transaction scope, parameters, observable ordering, and remote versus local operation origin |
| Optional native offload | Admit a locked DataFusion or DuckDB adapter for its parameterized relational subset and a libcudf implementation for qualified GPU kernels. They plug into the same prepared CPU/GPU profile or connector capability as appropriate | Ship a route only after automated dependency/toolchain and ABI checks, operator parity, errors, install-to-execute smoke and strict disabled-fallback evidence pass. Keep executable base profiles usable without these packages |

The pure Simple database owner is the default integration candidate for local in-tree database scans where it exposes the required behavior. Keep SQL bridges optional and distinct from the compiler's relational optimizer. ADBC is an interchange/driver boundary and does not itself prove equivalent filter or aggregate behavior. Only the adapter's declared and tested relations can be delegated. [Pure SQL database](../../../../src/lib/nogc_sync_mut/database/pure_sql/database.spl) · [ADBC API standard](https://arrow.apache.org/adbc/22/format/specification.html)

### 29.5 Prepared execution, performance extensions and trust

1. Validate physical plan operation IDs, effects, key and ordering policy, source effects, schema bounds and memory/I/O quotas. Prepare all executable segments, including CPU residuals and transfer dependencies, in `PreparedProcessingPlan`. Batch buffers retain source identity, layout/strides, validity, provenance, ownership mode and generation. Validate imported alignment and extents before zero-copy; use checked conversion where format or lease is incompatible.
2. Prepare a connector contract for each pushdown. Exact predicates may remove the host residual after proving matching semantics. Inexact predicates may reduce work only if they cannot eliminate any matching row, and the residual remains. Unsupported predicates stay local. Projection keeps residual-required columns. Limit moves only when all required filter, order and window obligations remain valid. Use typed or generated parameterized plans and validate identifiers against registered schema and allowed providers. Source permissions and credentials come from the prepared session.
3. Submit through the shared `ProcessingTicket` and `ProcessingCompletion`. Graph segments retain the underlying buffer, stream/queue and provider leases until their recorded dependencies complete. Batch streams use bounded quotas and backpressure. Internal completion records advance the plan without committing partial table results as complete. Native sinks define abort/commit visibility. Cancellation stops new eligible work and drains accepted work before releasing leases. An accepted segment with failure or an unknown `ProcessingObservation` has no automatic replay without definitive no-effect evidence. Unknown observations preserve the associated leases until retirement is authoritative.
4. Performance interfaces may optionally expose verified external buffers, pinned batching, residency hints, column encodings, index/statistics receipts, fusion and vector widths, and specialized GPU/tile kernels. They change allocation or cost and must preserve base behavior and evidence. Restricted lane removal tests disable the extension and exercise a defined base implementation. A chosen executor with hard unmet semantics fails admission even if an optimization of the same name exists. Budget guards cover build/probe skew, join output explosion, spilling, transfer churn and profiling overhead.

Arrow C streams require per-batch release and serialized access to a producer without thread-safety guarantees. Device interchange must additionally honor event and release ownership, pin the supported ABI revision, and qualify valid metadata and memory layouts before zero-copy. Use the shared provider queue and lifetime owner. The interoperability specification is not an authorization or publication mechanism. [Arrow C Stream](https://arrow.apache.org/docs/format/CStreamInterface.html) · [Arrow C Device Data Interface](https://arrow.apache.org/docs/format/CDeviceDataInterface.html)

DataFusion's pushdown model distinguishes exact and inexact filters from unsupported predicates. DuckDB explicitly excludes joins and grouping from guaranteed order preservation and may use an unstable sort. Preserve source ordinals or retain stable operations locally when those source semantics matter. libcudf joins expose explicit null equality, stream, and memory-resource inputs. Bind all three at preparation and test stable output independently. [DataFusion custom table providers](https://datafusion.apache.org/library-user-guide/custom-table-providers.html) · [DuckDB order preservation](https://duckdb.org/docs/current/sql/dialect/order_preservation) · [libcudf column joins](https://docs.rapids.ai/api/cudf/nightly/libcudf/api_docs/column_join/) · [libcudf developer guide](https://github.com/nvidia/cudf/blob/main/cpp/doxygen/developer_guide/DEVELOPER_GUIDE.md)

### 29.6 SPipe acceptance, migration and parallel delivery

Each requirement is a real assertion candidate for the compiler or data subsystem SSpec. Existing CollectionPlan tests remain in scope. Generate human-readable manuals only from admitted executable specifications. The plan does not introduce placeholder tests for routes that cannot execute yet.

| Requirement | Evidence to collect |
|---|---|
| DF-01 Field and type binding | Existing index/slice source plus nested dot paths, invalid scope/type/field, aliased joins, deterministic projected schema, ordinary generic/type parity |
| DF-02 Semantics and API coverage | Parse/type/execute at every applicable O-level and test every family in §29.3 including typed/dynamic and legacy compatibility, empty and unbounded sources, errors and read-only versus effectful calls |
| DF-03 Exact parity | Differential oracle on empty, tiny, large, skewed and duplicate-heavy inputs, Option/NaN/signed-zero, stable sort/join ties, overflow, collations and timezone edges. Use exact order/value assertions or the specified numeric relation |
| DF-04 CPU routes | Host-only reference and optimized CPU installations execute the same suite; report implementation selected for performance-sensitive operators |
| DF-05 GPU route | Real device readback and origin in strict subset, host/device composition in an explicitly permissive profile, transfer and memory receipts, rejection for unsupported hard requirements |
| DF-06 Source and sink parity | Parameterized live connector and CSV/JSON/Parquet/Arrow fixtures; typed schema mismatch, exact and inexact residuals, pushdown order, partial batch failure, write abort and backpressure |
| DF-07 Backend switching | Same typed input and semantic digest under distinct prepared profiles with expected provider/path identity; rebind between submissions while prior tickets retain original generation |
| DF-08 Safety and lifetime | Allocation bounds and lease ownership on valid/malformed batches; concurrent mutation/COW, nonreplay on unknown completion, cancellation with in-flight work, bounded drain and exactly-once release |
| DF-09 Extensions | Disable every optional extension while preserving contract results/effects/errors; enable each on a qualified workload and retain its actual effect on transfers, layout, plan, or timing evidence |
| DF-10 Optimization cost | Compare O0/O1/O2/O3 semantics and budgeted compile RSS; crop feedback data and rebind only relevant records. Track no-query corpus overhead and bounded interpreter plan caching |
| DF-11 Complexity and memory | Scaling with growing distinct/group/join/window/sort workloads, skew and collisions, measured output sensitivity, fallback under memory limits, and receipts for missed legality versus budget |
| DF-12 Migration | Old dynamic DataFrame tests and legacy storage carriers retain semantics; versioned schema/cache invalidation, prepare dependency absence and fallback policy, no stray provider imports in portable Simple source |

Deliver in work packages under the shared plan:

1. **DF-A Contracts and corpus.** Freeze typed binding, row/order/null semantics, the legacy migration harness, schema identities, and a numbered requirement-to-operator inventory. Run real parser and interpreter checks for subset gates. Start independent reference query fixtures and connector fixture development when the semantic contract is stable.
2. **DF-B Reference and compatibility.** Extend the existing CollectionPlan owner with typed expressions, then implement the full portable operation inventory in dependency slices: projection/predicate; relational/group/sort; windows/reshape/time/categorical; dynamic bridge and I/O. Each slice lands with CPU reference and legacy parity. Add typed/dynamic import/export through schema checks. Preserve existing direct paths until equivalent behavior is evidenced.
3. **DF-C Prepared execution and optimized CPU.** Bind reference/optimized CPU profiles via Processing Execution V1. Extend the existing O0–O3/planner/interpreter ownership, run bounded complexity, invalidation and warm dispatch tests, and qualify full CPU execution before removing compatibility paths. Test layout- and capability-dependent plans through the same operation inventory.
4. **DF-D Device and connector routes.** In parallel against the stable execution and interchange contract, validate native numeric kernels and real device readback, qualify connector source/sink paths and optional native offload, and admit per-operation extensions only with evidence. Finish with mixed host/device/connector graphs, strict native negative cases, and live provider-generation switches. Device profile scope expands as operators meet the same qualification gate.
5. **DF-E Full acceptance.** Confirm the complete supported inventory across both CPUs, at least one actually executable device profile with planned composition and native-evidence coverage, and file/database connector paths. Publish exact capability boundaries, generated spec manuals and performance evidence. No compile-only or report-only route earns execution status.

---

## 31. Candidate update on 2026-12-01

The shared Ready path now accepts a named optional-U32 summary whose
declaration selects a nested field, for example `rows[.measurement.value]`.
CollectionPlan checks each declared owner and member along the path. The
terminal field witnesses the optional element type. Prepare evaluates the
original inputs and calls the original named projector once. The
[regression](../../../../test/fixtures/compiler/authored_prepared_u32_reduction_native.spl)
uses the same name for the outer and inner members, with different values
and missingness. Native and LLVM execution of this regression remain open.

CUDA and Vulkan Window owners verify returned observation counts against
the exact uploaded presence mask. The existing Ready result preserves
available transfer subdivisions when SelectionTile crosses from a record
scan into Tile execution. That evidence distinguishes buffered and resident
execution even when their aggregate readback byte counts match.

The [shared delivery plan](../../../03_plan/dataframe_tile_processing_delivery.md)
tracks backend parity, signed replay, and the remaining operator and
optimizer gates. The full inventory above remains the delivery scope.
