# security: a device that waits for approval ends everybody's session (2026-12-26)

Completing an enrolment raised the policy revision, and a session is bound to it. Any account with a session can enrol a device, so any account could end the sessions of all others.

Repair: the revision rises when a device is approved, not when it begins to wait.

Case: `test/01_unit/lib/security/ssod_hardening/ssod_enrolment_rights_spec.spl`, red with the old
code and green with the repair; by the request handler and over a restart:
`test/03_system/security/ssod_enrolment_restart_spec.spl`. No program in the tree serves with this library yet.
