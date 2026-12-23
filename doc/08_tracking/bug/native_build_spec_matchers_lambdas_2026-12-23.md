# Native build: a spec with matchers and lambdas cannot be compiled (rc.78)

- Date: 2026-12-23
- Status: open
- Component: compiler, MIR lowering (native-build, self-hosted rc.78, x of `simple-rc78`)
- Found by: lane L5 (ftpd), while trying to run `account_spec.spl` natively
- Tree: 157a3b5f06cf547881fc6e59afa6953274dffe85

## What happens

    SIMPLE_CACHE_SCOPE=<lane> SIMPLE_BOOTSTRAP=1 simple native-build --release \
      --source src/lib --entry-closure \
      --entry test/01_unit/lib/common/account/account_spec.spl -o accspec

stops after 1520 s with exit code 1 and no program. The same spec runs on the
Rust seed (`simple test`). Small programs without the spec framework that use
library code build (for example `test/03_system/ftpd/files_check_main.spl`).

## Messages (count of lines in the log, workers may repeat one)

    297  unresolved method call: to_equal route=runtime-fallback key=::to_equal
         owner= struct_method_syms=no record_instance_method=n/a lookup_method_in_type=no
      8  the same for to_contain
      4  the same for to_start_with
     49  cannot materialize lambda for its declared function slot

First places: `account_spec.spl:50:15` (`receiver_has_type=false
receiver_type_kind=-1`) for a matcher, `account_spec.spl:49:71` and `:54:65`
for a lambda. 49:71 is the block of `it "..."`.

After it, twelve modules are reported as FAILED, `lib.common.account.account`
and `lib.common.crypto.argon2` among them:

    [mir-shard] done owner=0/1@0+fork-m6 claimed=12 passed=0 sealed_failed=12
    [file-worker] aggregate failure exit=1 failed_modules=12 blocked=; link blocked

## Reading, not proven

- `expect(...)` gives a value whose type the lowering does not know
  (`receiver_type_kind=-1`), so `.to_equal` finds no owner. The seed warns that
  `expect` has two co-compiled definitions, `(?)->i64` and `(bool)->i64`; that
  may be the reason the type is missing.
- The block of `it` / `describe` is a lambda passed to a function slot.
- The modules besides the spec are probably reported because they shared its
  shard: the messages above all point into the spec, and ftpd, which contains
  `account` and `argon2`, builds with the same compiler.

## Why it matters

Unit specs give no native evidence at all. Each lane writes small programs that
repeat the assertions of a spec, which costs time and can drift from the spec.

## To close

A spec with one `describe`, one `it` and `expect(1).to_equal(1)` builds with
`native-build`, prints its verdict, and exits non-zero when the value is wrong.
The smallest failing case is not found yet.
