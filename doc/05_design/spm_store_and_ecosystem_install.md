# Detail Design — SPM Store and Ecosystem Install

## Data Schemas
- **Install Descriptor (`simple-spm-install-descriptor/1`):**
  - `schema`, `pkg_id`, `version`, `kind` (`lib|app|server|web_server|daemon|appstore|tool|plugin`), `entry_path`, `source_path`, `channel`
  - Optional `daemon:` section (`service_name`, `args`, `health_probe`, `stop_timeout_ms`, `start_policy`)
  - Optional `web_server:` section (`site_id`, `host`, `path_prefix`, `mount_kind`, `upstream_port`, `static_root`, `health_path`, `tls_enabled`)
  - `appstore:` section (`display_name`, `summary`, `category`, `tags`, `repository_url`, `license`, `install_hint`)
- **Store Receipt (`simple-spm-store-receipt/1`):** written at `<store>/packages/<pkg_id>/.simple-spm-store-receipt.sdn`.
- **Service Inventory (`config/spm/service_inventory_v1.sdn`):** exact 91 rows (`SV-01..SV-91`) with H=20, G=27, S=24, X=20.

## Storage & Environment Defaults
- Store root: `$SIMPLE_STORE_DIR` (default `~/.local/share/simple/store`)
- Services root: `$SIMPLE_SERVICES_DIR` (default `~/.local/share/simple/services`)
- Web sites root: `$SIMPLE_WEB_SITES_DIR` (default `~/.local/share/simple/web/sites`)

## Security Controls
- Strict identifier allowlist `[A-Za-z0-9._-]`, 1..128 bytes, rejecting `.`, `..`, `/`, `\`.
- Relative path validation forbidding leading `/`, `\`, `..` segments, and ASCII control chars.
- Port bounds `1..65535` (or `0` when non-proxy mount).
- Reserved web mount prefixes `/management`, `/management/*`, `/boot`, `/boot/*`.
- Foreign-owner protection on both `service_installer` and `web_mount_installer`.
- Portal HTML escaping via `html_escape_core`, secret redaction via `redact_secret_text`, ETag/`If-Match` returning `412`, `Idempotency-Key` conflict returning `409`, bounded page sizes `<= 100`.
