# Reject undecodable SOCKS5 domain names

Run `bin/simple test test/01_unit/os/proxy/socks5_domain_text_spec.spl --mode=interpreter`.

Complete request and reply frames with invalid UTF-8 must follow the existing empty-domain error path. Previously both called len on nil.
