# JIT spec: early `return` from an `it` block after binding a class value -> SIGILL

- Date: 2026-12-01
- Seed: `bin/local/simple` sha256 `2452139b6d7fa17e`, JIT (`SIMPLE_JIT_SPEC_ENTRY=1 ... run`)
- Status: open (worked around in the spec below, not fixed)

## Symptom

`test/01_unit/lib/gpu/engine2d/vulkan_named_retry_spec.spl`, last example, run on a
host with no Vulkan driver (`VK_ICD_FILENAMES=/nonexistent/icd.json`). This form:

```
val cached = vulkan_shared_session()
if not cached.is_valid():
    print "... not exercised (no Vulkan device)"
    return
```

prints its message, then the process dies with `Illegal instruction` (exit 132)
before the spec verdict. Two runs, both 132.

The same file passes 4 of 4 in these three cases:
- under the interpreter (`test --no-session-daemon`);
- under the JIT when the guard is written as `if not cached.is_valid(): print ... else: <body>` with no `return`;
- with the NVIDIA ICD, where the branch is not taken.

The same three lines in a plain `fn` that is called from `main` also do not crash
under the JIT (both ICDs, exit 0). The trigger therefore needs the spec `it`
closure and an early `return` after a class-valued (`VulkanSession`) binding. It
has not been minimised further.

## Workaround in tree

The example uses the `if/else` form. The spec has a comment pointing here.
