# SPM Store, Daemons, Web Mounts, and AppStore Guide

## Durable Local Store (`spm store`)
```sh
simple spm store init [--store-dir=DIR]
simple spm store install simple-web-server [--gen=gen-1] [--daemon] [--web-mount]
simple spm store list
simple spm store status simple-web-server
simple spm store verify simple-web-server
simple spm store rollback simple-web-server
simple spm store gc simple-web-server
simple spm store recover simple-web-server
simple spm store uninstall simple-web-server [--keep-data]
```

## AppStore & Search (`spm appstore`, `spm search`)
```sh
simple spm appstore list [--kind=web_server|server|daemon|app|lib|plugin|appstore]
simple spm appstore search redis [--rc|--beta|--prerelease]
simple spm appstore info simple-web-server
simple spm search simple-web-server --rc [--json]
```

## Daemon Registration (`spm service` / `spm daemon`)
```sh
simple spm service register redis-server
simple spm service list
simple spm service status simple-redis
simple spm service render redis-server --target=systemd|launchd|freebsd|simpleos
simple spm service deregister simple-redis --owner=redis-server
```

## Web Server Mounts (`spm web`)
```sh
simple spm web mount enterprise-store-app
simple spm web list
simple spm web unmount enterprise-store-app --owner=enterprise-store-app
```

Environment overrides:
- `SIMPLE_STORE_DIR` (default `~/.local/share/simple/store`)
- `SIMPLE_SERVICES_DIR` (default `~/.local/share/simple/services`)
- `SIMPLE_WEB_SITES_DIR` (default `~/.local/share/simple/web/sites`)
