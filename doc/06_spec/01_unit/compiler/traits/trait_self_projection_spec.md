# Trait method associated type projections

Run `bin/simple test test/01_unit/compiler/traits/trait_self_projection_spec.spl --mode=interpreter`.

For REQ-GENERIC-BOUND-TRANSPORT, inspect HIR after lowering real trait declarations.

1. Check that the optional return type contains a projection whose base identifies
   the declaring trait and whose member is Entry.
2. Reject a reference to Entry in a second trait that declares only Output.
3. Lower the iterator fixture with its concrete implementation without errors.
   Runtime evaluation of the fixture is a separate acceptance check.
