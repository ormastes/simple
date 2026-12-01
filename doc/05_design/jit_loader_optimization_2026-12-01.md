# First JIT/loader optimization slice

The [complete plan](../04_architecture/compiler/optimization/simple_jit_loader_shared_linker_optimization_2026-12-01.md)
owns the wider architecture. This slice adds no infrastructure or wire format.

The relocation partitioner returns immediately for no relocations. It admits
binary lookup only for an existing ordered, disjoint array of named section-zero
functions with positive sizes and nonnegative offsets. Offset subtraction
avoids endpoint overflow. An unadmitted inventory retains the original scan,
including empty-name behavior; overlap is rejected only for patches with two
actual full-width owners. Upper bound finds the last start at or before the
patch, then applies the original width/delta containment check. Input relocation
order and error precedence remain unchanged. Lookup becomes O(S + R log S)
instead of O(R*S) with constant auxiliary index storage. Small-table cost and
end-to-end speed remain measurement questions.

The JIT helper appends the five existing conditional variable facts to a supplied
prefix. The public list constructor calls it with an empty prefix; two planner
consumers use the returned array directly. This removes the variable-only
temporary and copy loop. Fact order, admission, public signatures and compiler
proof requirements remain unchanged. The documented legacy proof-default gap
is unresolved by this slice.

No publication/lifetime/ABI/OS implementation changes here. Strict executor
routing, recursion, compiler-issued admission and safe code generations remain
the next program gates.

Focused interpreter execution also exposed the pre-existing first-bucket read
throwing before `?? []`. Initialize a typed empty bucket, then index only
after `contains_key(owner)` succeeds. Both interpreter method surfaces support
that guard. JIT specs compare fact-list lengths and each text position because
RC71 aggregate equality reports arrays unequal, including identical values.
