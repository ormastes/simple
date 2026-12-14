# Chrome component parity corpus verification for TODO 1466

The Linux x86-64 compiler-library interpreter passed seven distinct examples
from `test/01_unit/app/test/chrome_component_renderer_parity/manifest_spec.spl`.
The first group ran the five existing examples. The second ran the two added
controls for duplicate identities and a well-formed record with a missing source.
The receipt references the commit containing the assembled spec and its SHA-256.

All 132 famous-site and 92 HTML compatibility pages already existed. Eight new
focused pages complete the 232 records. The original manifest was unavailable.
The replacement pins a 1024 by 768 viewport, 1x pixel ratio and exact comparison.
`sh tools/parity/generate_component_manifest.shs --check` matched the checked
manifest byte for byte. Its SHA-256 is
`14b959fd0e00843ff0fe7af461f6f8a3eb0766e2c88ea7563f91b8b330130362`.

Source, font and configuration digests were checked independently. The loader
rejected malformed or incomplete records, duplicate identities, missing files,
altered hashes and policy drift. This completes the manifest and loader task.
No Chrome execution or renderer comparison was measured. The broader missing
product paths issue remains open.
