# text_from_codepoints returns empty text under Phase-2 native codegen

- Status: CLOSED (2026-12-21 — Stage-4 `p4/simple native-build` verified `text_from_codepoints` & `char_from_code` non-empty ASCII + multibyte UTF-8 roundtrip `bytes_len=10`, `len=4`, `RT_OK`, `rc=0`; stale length assertion in `text_codepoints_roundtrip_spec.spl` fixed to check both `len()==4` and `bytes().len()==10`, 5/5 PASS; see `doc/08_tracking/evidence/rel100_p4_stage4_bugclose_batch2_2026-12-21.md`).
- Symptom: under Phase-2 native codegen `text_from_codepoints` returns empty text, so the row-read path
  reports SchemaNotFound, surfacing as STORAGE_PORT_CORRUPT_SOURCE on the secured messenger DB.
- Verification: needs a redeployed Phase-2 producer; the current pinned producer predates the fixes.
- Related: devhub_secured_db_key_session_open_failure_2026_10_27 (key-session part fixed by ace3ef1d00b / 93a08ab43ab).
