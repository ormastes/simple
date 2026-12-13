# HIR worker pricing

Run `bin/simple test test/01_unit/app/cli/hir_worker_price_spec.spl --mode=interpreter`.

The admission note identifies an explicit override, the largest eligible
record, the measured price including its margin and floor, and the effective
budget. The initial live note includes the sample and cap. With no override,
the note is empty.

Check a 9,958,906 KiB record against a 3,407,872 KiB override. The measured
price is 12,448,632 KiB. When the live cap is 9,000,000 KiB the diagnostic
keeps both numbers. The role isolation case in `shard_peak_persistence_spec.spl`
checks that a larger MIR record cannot supply the HIR path or price.
