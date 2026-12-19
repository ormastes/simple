# Portable filesystem probe

[Executable specification](../../../../../../test/03_system/os/simpleos/feature/simpleos_portable_filesystem_probe_spec.spl)

## REQ-003 — Portable filesystem application

### Writes, closes, reopens and verifies exact content

1. Write and reopen a file in a private temporary directory. The probe succeeds.
2. Reopen the file again with the expected payload. Verification succeeds.
3. Verify with an altered payload of the same length. The probe reports `content mismatch`.
4. Verify with a shorter payload. The probe reports `size mismatch`.
5. Remove the temporary directory.

### Reports failed reads and writes when a parent is a file

1. Write a regular file in the temporary directory. The probe succeeds.
2. Verify a child path under the regular file. The probe reports `read failed`.
3. Write to the same child path. The probe reports `write failed`.
4. Remove the temporary directory.
