# SDoctest environment profile scope

```sdoctest:env=ci
>>> use std.nogc_sync_mut.io.env_ops.{env_get}
>>> print env_get("SIMPLE_TEST_MODE")
ci
```

```sdoctest:env=slow
>>> use std.nogc_sync_mut.io.env_ops.{env_get}
>>> print env_get("SIMPLE_TEST_MODE")
profile-baseline
```
