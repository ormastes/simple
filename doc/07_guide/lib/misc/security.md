# Security Library Guide

The security library provides cross-cutting security for Simple applications via MDSOC/AOP. Compile-time MIR weaving is the primary execution path, and business modules can stay free of direct security boilerplate. The interpreter also has a narrow verified runtime interception slice for `init(...)` join points, but that should not be treated as a blanket replacement for compiled security weaving.

## Quick Start

```simple
use std.security.sanitize.{sanitize_html, sanitize_url, sanitize_path, sanitize_url_path}
use std.security.types.{SecurityEvent, AuditEntry, SecurityContext}
use std.security.audit_log.{log_security_event, format_audit_entry}
```

## Module Layout

```
std.security
├── types           # SecurityEvent, AuditEntry, SecurityContext, AuditConfig
├── audit_log       # Structured JSON audit logging
├── sanitize        # HTML, URL, path, identifier sanitization
└── aspects/        # AOP advice (primarily compile-time woven)
    ├── audit_advice      # Around/After: request + auth logging
    ├── auth_advice       # Before: authentication checks
    └── validation_advice # Around: output sanitization
```

## Input Sanitization

### HTML (XSS Prevention)

```simple
use std.security.sanitize.{sanitize_html, sanitize_attribute, strip_html_tags}

val safe = sanitize_html("<script>alert('xss')</script>")
# → "&lt;script&gt;alert(&#x27;xss&#x27;)&lt;&#x2F;script&gt;"

val attr_safe = sanitize_attribute("value\" onclick=\"hack()")
# → "value&quot; onclick=&quot;hack()"

val plain = strip_html_tags("<p>Hello <b>world</b></p>")
# → "Hello world"
```

### URL Validation

```simple
use std.security.sanitize.{sanitize_url}

val ok = sanitize_url("https://example.com")     # Ok("https://example.com")
val bad = sanitize_url("javascript:alert(1)")     # Err("unsupported URL scheme")
val rel = sanitize_url("/page/about")             # Ok("/page/about")
val host = sanitize_url("//other.host/x")         # Err("a URL with a host needs a scheme")
```

Accepted are `http://`, `https://`, a path that starts with `/`, and `#anchor`. Everything
else is an error, also `mailto:`, `ftp:`, `page.html` without a slash, `//host`, `/\host` and
control characters. `Ok` means a safe scheme, not the same site: an `https://` URL may name any
host. For a redirect target inside your site use `sanitize_url_path`.

### Path Traversal Prevention

```simple
use std.security.sanitize.{sanitize_path, sanitize_url_path, is_path_traversal}

val safe = sanitize_path("docs/file.txt")          # Ok("docs/file.txt")
val abs = sanitize_path("/etc/passwd")             # Err("absolute path not allowed")
val bad = sanitize_path("../../etc/passwd")        # Err("path traversal detected")

val page = sanitize_url_path("/static/style.css")  # Ok("/static/style.css")
val host = sanitize_url_path("//other.host/x")     # Err("a URL path starts with one slash")

# Direct check
is_path_traversal("../secret")     # true
is_path_traversal("%2e%2e/secret") # true (URL-encoded)
is_path_traversal("/normal/path")  # false
```

`sanitize_path` takes a path relative to a directory your program chose; an absolute path, a
drive letter, `..`, or a null byte is an error. Join the result to your root yourself. For the
path of a request use `sanitize_url_path`; its result is not a file path. The result is the
input, still percent-encoded: decode it once only. `%255c` and `%25252e%25252e` are accepted, and
a second decoding would turn them into a backslash and `..`.

Changed 2026-12-25: `std.security.sanitize` is one source for all library families. A program
that passed an absolute path to `sanitize_path` now gets `Err("absolute path not allowed")`;
that is intended. `sanitize_url` refuses `//host` in every family and accepts only the forms listed above.

### Identifier Sanitization

```simple
use std.security.sanitize.{sanitize_identifier}

val ok = sanitize_identifier("user_name")   # Ok("user_name")
val bad = sanitize_identifier("table; DROP") # Err("invalid character...")
val num = sanitize_identifier("1bad")        # Err("must not start with a digit")
```

Whitelist: `[a-zA-Z0-9_]`, max 128 chars, must not start with digit.

## Audit Logging

The audit system logs structured JSON entries for security events. In production, AOP aspects handle this automatically — you rarely call it directly.

### Security Events

```simple
use std.security.types.{SecurityEvent, SecuritySeverity, AuditEntry, AuditConfig}

# Event types and their severity:
# Info:     AuthSuccess, SessionCreated, InputSanitized, RequestProcessed, SessionExpired
# Warning:  AuthFailure, AccessDenied, CapabilityDenied
# Critical: CsrfViolation
```

### Manual Logging (when needed)

```simple
use std.security.types.{SecurityEvent, AuditEntry, AuditConfig}
use std.security.audit_log.{log_security_event}

val event = SecurityEvent.AuthFailure(
    user: "alice",
    peer: "10.0.0.5",
    reason: "invalid password"
)
val entry = AuditEntry.new(
    event: event,
    correlation_id: "req-abc-123",
    module_path: "auth.login"
)
log_security_event(entry, AuditConfig.default())
```

### JSON Output Format

```json
{"timestamp_ms":1711590000,"severity":"warning","event":"auth_failure","correlation_id":"req-abc-123","module":"auth.login","data":{"user":"alic****","peer":"10.0.0.5","reason":"invalid password"}}
```

Secrets are masked automatically when `mask_secrets: true` (default).

### Audit Config

```simple
val config = AuditConfig(
    enabled: true,
    log_file: "tmp/security_audit.log",  # File path (append mode)
    log_to_stdout: false,
    min_severity: SecuritySeverity.Warning,  # Skip Info events
    mask_secrets: true
)
```

## UI Capability Enforcement

### Capability Enum

20 capabilities grouped by category:

| Category | Capabilities |
|----------|-------------|
| Input | Mouse, Touch |
| Display | Color, Images, FullScreen |
| UI Chrome | NativeDialogs, Notification, SystemTray |
| Security | FileSystemRead, FileSystemWrite, NetworkAccess, ClipboardRead, ClipboardWrite, Camera, Microphone, Geolocation |
| Developer | DevTools |
| External | ExternalUrls, ShellAccess, ProcessSpawn |

### Default-Deny Policy

```simple:skip
use common.ui.capability.{Capability}
use common.ui.capability_policy.{CapabilityPolicy, check_capability, grant, deny}

# Default-deny: nothing allowed
var policy = CapabilityPolicy.new("main_window")

# Grant specific capabilities
policy = grant(policy, Capability.Notification)
policy = grant(policy, Capability.FileSystemRead)
policy = grant(policy, Capability.ClipboardRead)

# Explicitly deny dangerous ones
policy = deny(policy, Capability.ShellAccess)

# Check
val result = check_capability(policy, Capability.FileSystemRead)
# → Ok(true)

val blocked = check_capability(policy, Capability.ProcessSpawn)
# → Err("Capability ProcessSpawn not granted for window main_window")
```

### SDN Config File

```
# window_main.capability.sdn
window:
    id: main
    default: deny
    granted:
        - Notification
        - FileSystemRead
        - ClipboardRead
        - Mouse
        - Color
        - Images
    denied:
        - ShellAccess
        - ProcessSpawn
        - DevTools
```

```simple:skip
use common.ui.capability_config.{load_capability_config}

val policy = load_capability_config("window_main.capability.sdn", "main")
```

### Session Integration

```simple:skip
use nogc_sync_mut.ui.session.{UISession}
use common.ui.capability_policy.{CapabilityPolicy, grant}

# Create session with policy
var policy = CapabilityPolicy.new("main")
policy = grant(policy, Capability.Mouse)
policy = grant(policy, Capability.Color)

val session = UISession.new_with_policy(tree, policy)

# Check capability from session
session.check_cap(Capability.Mouse)           # Ok(true)
session.check_cap(Capability.ShellAccess)     # Err(...)

# Gated surface open
session.open_surface_gated("popup", tree, Capability.FullScreen)  # Err if FullScreen not granted
```

## HTTP Security Middleware

All middleware plug into the async HTTP server's phase pipeline.

### Enable All Security Middleware

```simple:skip
use std.http_server.rate_limit.{RateLimitConfig, RateLimitStore, rate_limit_handler}
use std.http_server.request_validation.{RequestValidationConfig, request_validation_handler}
use std.http_server.csrf.{CsrfConfig, csrf_handler}
use std.http_server.cors.{CorsConfig, cors_handler}
use std.http_server.security_headers.{SecurityHeadersConfig, security_headers_handler}
```

### Rate Limiting

```simple:skip
val config = RateLimitConfig(
    requests_per_window: 100,  # Max requests per window
    window_ms: 60000,          # 1 minute window
    burst_size: 20,            # Allow bursts
    exempt_paths: ["/health", "/metrics"]
)
# Returns 429 "Rate limit exceeded" when limit hit
```

### CSRF Protection

```simple:skip
val config = CsrfConfig(
    secret_key: "your-server-secret",
    token_header: "X-CSRF-Token",
    cookie_name: "csrf_token",
    exempt_paths: ["/api/webhook"],
    exempt_methods: ["GET", "HEAD", "OPTIONS"]
)
# Uses HMAC-SHA256 double-submit cookie pattern
# Returns 403 "CSRF validation failed" on mismatch
```

### CORS

```simple:skip
val config = CorsConfig(
    allowed_origins: ["https://app.example.com"],
    allowed_methods: ["GET", "POST", "PUT", "DELETE"],
    allowed_headers: ["Content-Type", "Authorization"],
    expose_headers: [],
    allow_credentials: true,
    max_age_seconds: 3600
)
# Returns 403 "Origin not allowed" for blocked origins
```

### Security Headers

```simple:skip
val config = SecurityHeadersConfig.default()
# Adds to every response:
# Content-Security-Policy: default-src 'self'; script-src 'self'; style-src 'self' 'unsafe-inline'
# X-Content-Type-Options: nosniff
# X-Frame-Options: DENY
# Strict-Transport-Security: max-age=31536000; includeSubDomains
# Referrer-Policy: strict-origin-when-cross-origin
```

### Pipeline Order

```
Request → [Rate Limit] → [Request Validation] → [CSRF] → [CORS] → [Security Headers] → Handler
           PreRead:100     Read:90               Access:150 Access:180 Access:200
```

## MDSOC Security Dimension

Security is a first-class MDSOC dimension with 5 layers:

```
┌─────────────────────────┐
│ audit    (highest)      │  Observes all via AOP weaving
├─────────────────────────┤
│ auth                    │  Session, CSRF, identity
├─────────────────────────┤
│ validation              │  Input sanitization, request checks
├─────────────────────────┤
│ enforcement             │  Capability gates, permissions
├─────────────────────────┤
│ crypto   (lowest)       │  Pure primitives (HMAC, SHA, random)
└─────────────────────────┘
```

Layer rules: lower layers cannot depend on upper layers. The audit layer observes through AOP weaving, not direct imports.

### AOP Aspects (Automatic)

These are primarily woven at compile time — you don't call them manually. Treat interpreter-mode interception as feature-specific and test-backed rather than as general security-AOP coverage:

| Aspect | Form | What It Does | Predicate |
|--------|------|-------------|-----------|
| audit_advice | Around | Logs HTTP request duration + result | `execution(*.handle_request) & within(http_server.**)` |
| audit_advice | AfterSuccess | Logs auth successes | `execution(*.authenticate*)` |
| audit_advice | AfterError | Logs auth failures | `execution(*.authenticate*)` |
| auth_advice | Before | Checks `@requires_auth` | `attr(requires_auth) & within(http_server.**)` |
| validation_advice | Around | Sanitizes HTML render output | `execution(*.render_html*) & within(ui.**)` |
| validation_advice | Before | Validates `@validates_input` | `attr(validates_input) & within(http_server.**)` |

### Using @requires_auth

```simple:skip
@requires_auth
fn get_user_profile(request: HttpRequestData) -> PhaseResult:
    # Auth check is normally compile-time woven before this runs
    # If SecurityContext is not authenticated, returns 401
    pass_todo("implement profile handler")
```

## Security Context

```simple:skip
use std.security.types.{SecurityContext}

# Anonymous context (no auth)
val ctx = SecurityContext.anonymous("10.0.0.1")
ctx.is_authenticated()    # false
ctx.has_capability("fs")  # false

# Authenticated context
val auth_ctx = SecurityContext(
    peer_addr: "10.0.0.1",
    session_id: "sess-abc",
    user_id: "alice",
    correlation_id: "req-123",
    capabilities: ["fs_read", "notification"]
)
auth_ctx.is_authenticated()         # true
auth_ctx.has_capability("fs_read")  # true
```

## Related Documents

- [Design](../../05_design/security_aop.md) — Architecture diagrams and type definitions
- [Requirements](../../02_requirements/feature/security_aop.md) — Acceptance criteria
- [NFR](../../02_requirements/nfr/security_baseline.md) — Performance and quality targets
- [Research](../../01_research/local/security_aop_architecture_2026-03-28.md) — Gap analysis and decisions
- [Limitations](../../08_tracking/bug/security_aop_limitations.md) — Known limitations
- [AOP Verification](../../09_report/2026/03/aop_completion_verification_2026-03-31.md) — Verified AOP/compiler/runtime slice
