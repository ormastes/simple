# Error pages and templates put the text of a request into HTML unescaped

Status: fixed in source, verification pending natively. Found 2026-12-25 by reading.

| Builder | Value of the request in it |
|---|---|
| `build_error` (`std.http_server.response`: HTTP/1.1 and HTTP/2 of the asynchronous server, embedded server, web framework) | the path, in the 404 of `AppDispatcher` |
| `html_not_found_page`, `html_error_page` (`nogc_sync_mut` HTTP server) | the path; no caller in the tree |
| `generate_404_page` (`gc_async_mut` HTTP server) | the path; no caller, and it stopped with an unresolved `status_reason` |
| `/wm/native_window` of `src/app/ui.web` | `app_id`, escaped as JSON only |
| package search of `src/app/portal` | the search text; the controller is not connected to a server |
| `error_page` (`std.http_server.error`) | the message; no caller in the tree |
| `read_template` behind `render_page` (`std.web_framework.controller`) | every `{{key}}`: search text, user name, package name of `src/app/portal`; the controllers are not connected to a server |
| `src/app/web_stack_sample` | user name, title, details, search text, message |
| loading and error page of `simple_browser_page` | address and reason, in the browser's own page |

A path with a plain `<` arrived as markup. `%3C` stays `%3C` in the path, so a
client that escapes the path, as browsers do, was not affected.

Now each builder passes the message through `common.web.html_escape`.

`read_template` had a second fault: in a string literal `"{{"` is one brace, so it
replaced `{key}` and left the outer braces on the page. Now `{{key}}` is escaped text
and `{{{key}}}` markup. It fills the page in one pass, so a placeholder inside an
inserted value stays text. The portal passes markup only in `{{{...}}}`: `packages_html`,
`pagination_html`, `readme_html`, `versions_html`, `featured_html`, `recent_html`,
`docs_nav_html`, `doc_content`, `tokens_html`, `activity_html`. The copy button of a
package page has its command in `data-copy`; escaping does not protect text inside an
`onclick`, because a browser decodes it before it runs the script.

## Read, without a finding

- `HttpResponse.error` of the synchronous server, its HTTP/2 side, the file list
  of `multipart_response.spl`, `ui.tui_web` and the JSON errors of `ui.web`: plain
  text or JSON, with fixed text.
- `template.spl` of `src/app/portal` escapes. `src/app/simple_portal`: only fixed text.
- Redirects: the only `Location` values are fixed text. Both servers answer 500
  for a header with CR, LF or NUL.

## Open

- `generate_html_page` of `ui.web` and the screenshot page of `ui.test_api` do not
  escape the title. It comes from the program, not from a request.
- Not in a separate native program. Compiled by the seed's JIT in strict mode, 10 of 11
  cases pass. The other one needs a connection, and there a plain path gets no answer either:
  `jit_event_loop_poll_never_reports_ready_2026-12-22`.
