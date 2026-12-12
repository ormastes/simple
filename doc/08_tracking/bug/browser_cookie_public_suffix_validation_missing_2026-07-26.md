# Browser cookie public-suffix validation is missing
## Closed 2026-09-16 — Resolution 2026-07-26: PSL owner implemented; specs not executed (compiler-blocked)

Reviewed in the 2026-09-16 bug-ledger normalization pass; classification is
bookkeeping from in-file evidence, not a re-run of the repro. Re-open with a
fresh dated repro if the symptom returns.

## Status

Implementation fixed; executable target evidence is compiler-blocked.

## Evidence

`parse_cookie_line_for_url()` checks that a Domain attribute is a suffix of the
response host, but no maintained Public Suffix List owner exists in the
browser stack. A host such as `example.com` can therefore attempt to set
`Domain=com`; multi-label suffixes such as `co.uk` have the same class of risk.

Adjacent parser boundaries are enforced independently: cookie prefixes and
`SameSite=None` are validated, while unsupported partitioned cookies fail
closed rather than silently losing their partition key.

## Required fix

Add one maintained, versioned Public Suffix List owner shared by cookie and
site/origin policy. Reject Domain attributes whose normalized domain is a
public suffix, while preserving valid parent-domain cookies.

## Resolution (2026-07-26)

`common.web.public_suffix` now owns a binary-search lookup generated from the
official Public Suffix List at commit
`e1b8015c3b2f0f4f8c18659c2480fc1a22c07b20` (2026-07-25). The generated
artifact includes ICANN and private rules, wildcard/exception semantics, and
deterministic RFC 3492 ASCII aliases for Unicode rules. Source hash, license,
and a reproducible update command are checked in under
`third_party/public_suffix_list/`.

The shared cookie parser rejects Domain attributes that name a public suffix
or are attached to IPv4/IPv6 hosts, while retaining valid registrable
parent-domain cookies. Host-only cookies remain valid for IP literals.

## Required evidence

Cover single-label and multi-label public suffix rejection, valid registrable
parent-domain acceptance, private suffix policy, IDNA hosts, IP literals, and
PSL version/update provenance.

Focused specs cover each row, but have not been executed because the tracked
target compiler failure exhausted its three allowed repair cycles.


## Triage 2026-12-12 (macOS aarch64 host)

- **attempted**: `bin/simple test` (deployed `aarch64-apple-darwin-macho` full CLI) on `test/01_unit/lib/common/web/public_suffix_spec.spl`: killed at the 400 s bound (exit 124), no example verdict.
- **status unchanged**: `common.web.public_suffix` present; executable evidence still blocked (spec does not complete in bounded time on this host).

## Verified 2026-12-12 (second pass, macOS aarch64, deployed full CLI)

- **Timeout root cause**: the first-run 400 s kills were (a) a cold SCV
  inventory scan of a fresh checkout (~3 min, once) and (b) dependency fan-out:
  `browser_session_cookies.spl` imported `BrowserCookie` from
  `browser_session.spl`, which pulls the whole browser engine (714 modules at
  ~3 s HIR each, >35 min). `BrowserCookie` now lives in the import-free leaf
  `src/lib/gc_async_mut/web/browser_cookie_types.spl` (re-exported by
  `browser_session.spl`); the cookie spec now compiles only a handful of modules.
- **Real bug found and fixed**: a valid `__Host-ok=1; Secure; Path=/` cookie was
  rejected because `cookie_attribute_value(..) != Some("/")` is not a value
  comparison on the interpreter. Now compares the unwrapped text.
- **Spec**: `to_not_be_nil` is not a matcher on the expect handle (`unresolved
  method call: to_not_be_nil (receiver kind i64)`); those rows now assert
  `assert_true(<parse>.is_some())`.
- **Evidence**: `public_suffix_spec.spl` PASS 2/2 (101 s);
  `browser_session_cookies_spec.spl` PASS 12/12 (182 s), including the
  public-suffix (`com`, `co.uk`, `github.io`, IDNA), IP-literal, host-only IP
  and registrable-parent rows.
- **Status**: CLOSED — verified.
