# security: an enrolment can be opened with the copy of a revoked session (2026-12-26)

begin_device_enrollment judged the copy of the session that its caller holds and did not ask the store, so a session that was revoked meanwhile still opened a challenge.

Repair: the store decides, by the same function as for a user certificate.

Case: `test/01_unit/lib/security/ssod_hardening/ssod_enrolment_rights_spec.spl`, red with the old
code and green with the repair; by the request handler and over a restart:
`test/03_system/security/ssod_enrolment_restart_spec.spl`. No program in the tree serves with this library yet.
