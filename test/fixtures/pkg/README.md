# Signed registry fixture

`signed_registry.py` is an independent test oracle for the package manager.
Use an archive whose descriptor names registry `simple.fixture` and package
`@ormastes/greeting@1.0.0` with kind `library`. Specify the same target
triple that the archive declares.

```text
python test/fixtures/pkg/signed_registry.py path/to/greeting.spk --target x86_64-unknown-linux-gnu
```

The fixture binds to loopback, generates ephemeral Ed25519 keys and a local
TLS certificate, and prints the absolute client binding and certificate
paths. Use a fresh `SIMPLE_USER_STORAGE_ROOT` for each fixture run. Select
the emitted certificate through the test client's isolated trust inputs and
keep the server running during the client command.

```text
simple pkg install @ormastes/greeting@1.0.0 --kind=library --registry=simple.fixture --registry-binding=/absolute/binding.sdn --toolchain-version=/absolute/version.sdn
```

`--self-check` verifies the signatures with OpenSSL and fetches all published
responses over certificate-verified loopback TLS from an independent Python
client. This checks the fixture protocol bytes. The actual CLI run supplies
the installation evidence.
