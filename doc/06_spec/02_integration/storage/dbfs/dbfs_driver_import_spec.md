# DBFS namespace import order

Run `bin/simple test test/02_integration/storage/dbfs/dbfs_driver_import_spec.spl --mode=interpreter`.

The package must initialize the device transaction owner, open a memory-backed
volume, provide the namespace method for an absent file, and close the exact
instance. Loading the namespace extension from the driver itself previously
requested the inode table before initialization.

The regression covers module loading and device lifetime. Write and read
round trips require separate handle visibility checks.
