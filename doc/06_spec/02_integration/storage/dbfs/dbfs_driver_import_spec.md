# DBFS namespace import order

Run `bin/simple test test/02_integration/storage/dbfs/dbfs_driver_import_spec.spl --mode=interpreter`.

The package must initialize the device transaction owner, open a memory-backed
volume, provide the namespace method for an absent file, and close the exact
instance. Loading the namespace extension from the driver itself previously
requested the inode table before initialization.

The second example creates a file through the namespace extension and checks
the extent through the driver. An empty binding returns Unsupported. Once one
byte is committed, a 512-byte request returns TooLarge. Closing the handle
must let the device owner release the same instance.

Closing the root directory twice must reject the second close with StaleHandle
and leave the device available for teardown.
