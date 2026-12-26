# security: a host certificate can be signed for a name with a separator in it (2026-12-26)

The signed form of a certificate joins its names with a comma and its fields with a bar. Host names were not checked for either, so the names [a,b] as one and as two had the same signature.

Repair: a host name that is empty or has one of the two characters is refused before a serial is used, as it already was for a user.

Case: `test/01_unit/lib/security/ssod_hardening/ssod_enrolment_rights_spec.spl`, red with the old
code and green with the repair; by the request handler and over a restart:
`test/03_system/security/ssod_enrolment_restart_spec.spl`. No program in the tree serves with this library yet.
