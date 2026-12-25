# An image that is rewritten in place is not synced before its log is deleted (2026-12-25)

Found by reading, not reproduced.

`_image_put` in `pure_database.spl` writes the image with `file_atomic_write`, syncs the
folder and deletes the log. When the rename is refused with EBUSY or EXDEV, as it is when
the database file itself is a mount point, `file_atomic_write` rewrites the file in place
and returns true. That write is neither atomic nor synced, but `_image_put` treats it as
durable. A kill during the write leaves half an image; a power failure after it can leave
no image and no log.

A database in an ordinary folder is not affected: the rename succeeds there.

Wanted: `_image_put` refuses such a write before the old image is touched, for example with
the durable variant, which never writes in place. A spec makes the rename fail.
