# First five replayed top-100 sites: visible render defects

Status: open. Found 2026-12-22 by the offline corpus replay.

Host: Windows, interpreted Rust seed `simple-local-20261205-lazyjit-beta.exe`
(diagnostic only, not a self-hosted binary), software raster, 1280x800.
All five pages replay with 0 misses. No Chrome reference was rendered: the
entries below are what is visibly wrong against the archived markup.

| Site | Seen in the frame |
|---|---|
| nginx.org | The first paragraph breaks around its links: link and following text land in separate columns, overlap the menu and run off the right edge |
| w3.org | Navigation headings wrap one or two letters per line in a column about 40 px wide; two language links overlap; the page body is not in the first screen |
| wikipedia.org | No "Wikipedia" wordmark and none of the ten featured language links around the globe; a clipped "AFRIKAANS" shows inside the search box |
| apache.org | Header logo and navigation are missing; empty white rounded boxes with shadows are painted over the header and hero text |
| example.com | The paragraphs that `s.js` adds with `insertAdjacentHTML("afterend", ...)` on `document.body.children[0]` are not in the document |

Memory: peak resident size was 7.6 to 11.1 GB per page, 7.6 GB for the
577-byte example.com page. This is the interpreter lane; it blocks running
sites in parallel for the full sweep.

Causes are not known. Each row needs its own reduction to a self-authored
fixture before a fix.

Reproduce (needs the capture store, see
`config/ui/browser_top100_corpus_manifest_v1.sdn`):

```
SIMPLE_LIB=src <simple> run src/app/browser_corpus/main.spl top_nginx_org out.png
```
