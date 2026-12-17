# Scanner for check-called-but-undefined-functions.shs. Run: awk -f ccu_scan.awk LISTFILE
# (LISTFILE = newline list of .spl paths). Prints `symbol|file` rows, unsorted.
# strip(): one left-to-right pass that tracks string state, so a `"""` or `#`
# inside a comment or a plain string is never mistaken for a delimiter. String
# bodies are blanked, comments cut, and triple-quote state persists across lines.
function strip(raw,   out, i, n, c, c3, j, q) {
  out = ""; n = length(raw); i = 1
  while (i <= n) {
    c = substr(raw, i, 1)
    if (tq) {
      if (substr(raw, i, 3) == "\"\"\"") { tq = 0; i += 3 } else i++
      continue
    }
    if (c == "#") break
    if (substr(raw, i, 3) == "\"\"\"") { tq = 1; out = out "\"\""; i += 3; continue }
    if (c == "\"" || c == "'") {
      q = c; j = i + 1
      while (j <= n) {
        c3 = substr(raw, j, 1)
        if (c3 == "\\") { j += 2; continue }
        if (c3 == q) break
        j++
      }
      if (j <= n) { out = out q q; i = j + 1; continue }
    }
    out = out c; i++
  }
  return out
}
function scanfile(f, pass,   line, t, s, n, a, i, isdecl) {
  tq = 0
  while ((getline raw < f) > 0) {
    line = strip(raw); t = line
    if (pass == 1) {
      while (match(t, /(^|[^A-Za-z0-9_])(fn|me|class|struct|enum|trait|type|union|actor|val|var|let|mixin|impl|as|for|bitfield|newtype|alias)[ \t]+[A-Za-z_][A-Za-z0-9_]*/)) {
        s = substr(t, RSTART, RLENGTH); sub(/^[^A-Za-z_]*/, "", s); sub(/^[A-Za-z]+[ \t]+/, "", s); def[s] = 1
        t = substr(t, RSTART + RLENGTH)
      }
      t = line
      while (match(t, /[A-Za-z_][A-Za-z0-9_]*[ \t]*[:=,)]/)) {
        s = substr(t, RSTART, RLENGTH); sub(/[ \t]*[:=,)]$/, "", s)
        if (line ~ /(^|[^A-Za-z0-9_])(fn|me)[ \t]/ || t ~ /^[A-Za-z_][A-Za-z0-9_]*[ \t]*[:=]/) def[s] = 1
        t = substr(t, RSTART + RLENGTH)
      }
      t = line
      while (match(t, /\|[A-Za-z_0-9, \t]*\|/)) {
        s = substr(t, RSTART + 1, RLENGTH - 2); n = split(s, a, /[ \t,]+/)
        for (i = 1; i <= n; i++) if (a[i] != "") def[a[i]] = 1
        t = substr(t, RSTART + RLENGTH)
      }
    } else {
      if (line ~ /^[ \t]*(pub[ \t]+)?(extern[ \t]+)?(static[ \t]+)?(fn|me)[ \t]/) continue
      while (match(t, /(^|[^A-Za-z0-9_.@])[a-z_][a-z0-9_]*\(/)) {
        s = substr(t, RSTART, RLENGTH); sub(/^[^a-z_]*/, "", s); sub(/\($/, "", s)
        if (s ~ /^(rt|spl)_/) { t = substr(t, RSTART + RLENGTH); continue }
        calls[s SUBSEP f] = 1
        t = substr(t, RSTART + RLENGTH)
      }
    }
  }
  close(f)
}
BEGIN {
  n = split("if while for match return and or not in is print println assert elif else loop spawn await yield unsafe fn me pass_do_nothing pass_dn pass_todo todo volatile __init_array_start __init_array_end __fini_array_start __fini_array_end", kw, " ")
  for (i = 1; i <= n; i++) skip[kw[i]] = 1
  lf = ARGV[1]; nf = 0
  while ((getline f < lf) > 0) files[++nf] = f
  close(lf)
  for (i = 1; i <= nf; i++) scanfile(files[i], 1)
  for (i = 1; i <= nf; i++) scanfile(files[i], 2)
  for (k in calls) { split(k, p, SUBSEP); if (!(p[1] in def) && !(p[1] in skip)) print p[1] "|" p[2] }
  exit 0
}
