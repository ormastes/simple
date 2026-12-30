# Password reset tokens can be reused after a restart

**Status:** open. Found 2026-12-22.

**Owner:** `src/lib/nogc_sync_mut/web_framework/password_reset.spl`.

Redeemed tokens are remembered in the `redeemed` list of the object that
verified them. A second verification by the same object is refused
(`auth_token_strict_base64url_spec.spl`). By construction, a restarted process,
or another process or object with the same secret, starts with an empty list and
accepts the token again until it expires.

Fix: record redeemed tokens in the application database, or bind the token to
the current password hash so that a reset invalidates it.
