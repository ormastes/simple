# Simple Restaurant/Store Web App

> **Development moved to [ormastes/simple-restaurant](https://github.com/ormastes/simple-restaurant).** This directory contains the Phase 1 transition snapshot from `release/1.0.0` at [`3b2f68390a7fe343dfd8b7dcce7f36a4a206ac4a`](https://github.com/ormastes/simple/tree/3b2f68390a7fe343dfd8b7dcce7f36a4a206ac4a/examples/06_io/restaurant_webapp) (destination baseline [`da1942b09f5044949f03b03fb06253f28d5972ab`](https://github.com/ormastes/simple-restaurant/commit/da1942b09f5044949f03b03fb06253f28d5972ab), PRs `#1` / `#2`). Continue edits in [simple-restaurant](https://github.com/ormastes/simple-restaurant) and record bugs, todos, and features in the [destination SDN trackers](https://github.com/ormastes/simple-restaurant/blob/main/doc/08_tracking/README.md). For handoff provenance and Phase 2 removal gates, see [repo_split_cohort1_handoff_2026-12-16.sdn](../../../doc/03_plan/infra/ecosystem_presentation/repo_split_cohort1_handoff_2026-12-16.sdn). Build and standalone workflow instructions are in the [destination README](https://github.com/ormastes/simple-restaurant/blob/main/README.md).
>
> *CI freeze enforcement:* Unauthorized edits to this legacy tree are blocked by `scripts/check/check-frozen-migrated-sources.shs` (`config/check/frozen_migrated_sources.sdn`).

**Simple web infra test vehicle** — exercises web_framework, http_server, database/sql,
template SSR, sessions, CSRF, form validation, and pagination.

## Quick Start

```bash
cd examples/06_io/restaurant_webapp
bin/simple run main.spl
# Visit http://localhost:3001
# Admin: http://localhost:3001/admin/login (admin / admin123)
```

## What This Tests

| Layer | Feature |
|-------|---------|
| http_server | Routing, GET/POST, param extraction |
| web_framework | Controllers, ControllerContext, render_page/json/redirect |
| database/sql | Migrations, Repository, DbCodec, query_builder |
| template | Handlebars SSR with loops, conditionals, partials, layouts |
| sessions | Admin auth via session_set/get |
| CSRF | csrf_token_for_session + verify_csrf_token |
| form_validation | Validator rules on menu items |
| pagination | Order listing |

## Features

- **Templates**: Default restaurant (appetizers/mains/desserts/drinks) and store (featured/regular/sale)
- **Groups**: Menu categories with sort order
- **Items**: Name, price (cents), description, availability toggle
- **Conditions**: Time-based, day-of-week, seasonal availability rules
- **Additional menus**: Extras tied to main items
- **Orders**: Create, list, filter by status, send to cook, print sticker
- **Payment**: Mock gateway (desk-pay / gate-pay / store checkout) — Phase 4

## Spec

```bash
bin/simple test test/02_integration/app/restaurant_webapp_spec.spl
```
