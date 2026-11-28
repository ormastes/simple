#!/bin/bash
# mail-cli message formatting — RFC 2822 compose + parse
# Depends on: config.shs (sourced by main entry point)

# C10: page long listing output. Prints $1 as-is when stdout isn't a tty,
# --no-pager was passed ($2 = 1), or the content fits within the terminal's
# row count; otherwise pipes it through ${PAGER:-less -R} (raw mode, so
# embedded ANSI color codes render correctly instead of showing as escapes).
_mail_page_output() {
  local content="$1" no_pager="${2:-0}"
  [ -z "$content" ] && return 0

  if [ "$no_pager" -eq 1 ] || [ ! -t 1 ]; then
    printf '%s\n' "$content"
    return 0
  fi

  local line_count rows
  line_count=$(printf '%s\n' "$content" | wc -l | tr -d ' ')
  rows=$(_mail_term_height)
  if [ "$line_count" -gt "$rows" ]; then
    printf '%s\n' "$content" | ${PAGER:-less -R}
  else
    printf '%s\n' "$content"
  fi
}

# Redirect stdout to a temp file so a multi-statement table render (header
# line + per-row prints interleaved with network fetches) can be captured
# as one block and handed to _mail_page_output, without wrapping the block
# in a command-substitution subshell (which would lose any variables it
# sets). Pair with _mail_page_capture_end. Not reentrant — callers don't
# nest these.
_mail_page_capture_start() {
  _mail_page_tmp=$(mktemp "${TMPDIR:-/tmp}/mail-cli-page.XXXXXX")
  exec 4>&1 1>"$_mail_page_tmp"
}

# Restores stdout, then pages (or prints) the captured content and cleans
# up. $1 = no_pager (1 to disable paging even on a long listing).
_mail_page_capture_end() {
  local no_pager="${1:-0}"
  exec 1>&4 4>&-
  local content
  content=$(cat "$_mail_page_tmp")
  rm -f "$_mail_page_tmp"
  _mail_page_output "$content" "$no_pager"
}

# Generate a unique Message-ID
mail_format_message_id() {
  local domain
  domain=$(echo "${MAIL_ACCT_EMAIL}" | sed 's/.*@//')
  local timestamp
  timestamp=$(date +%s)
  local random
  random=$(head -c 8 /dev/urandom | od -A n -t x8 | tr -d ' \n')
  echo "<${timestamp}.${random}@${domain}>"
}

# Compose an RFC 2822 email message → writes to stdout
mail_format_compose() {
  local from="$1" to="$2" subject="$3" body="$4"
  local cc="${5:-}" bcc="${6:-}" in_reply_to="${7:-}" references="${8:-}"

  local msg_id
  msg_id=$(mail_format_message_id)
  local date_str
  date_str=$(date -R 2>/dev/null || date '+%a, %d %b %Y %H:%M:%S %z')

  cat <<EOF
From: ${from}
To: ${to}
Subject: ${subject}
Date: ${date_str}
Message-ID: ${msg_id}
MIME-Version: 1.0
Content-Type: text/plain; charset=UTF-8
Content-Transfer-Encoding: 8bit
EOF

  [ -n "$cc" ] && echo "Cc: ${cc}"
  [ -n "$in_reply_to" ] && echo "In-Reply-To: ${in_reply_to}"
  [ -n "$references" ] && echo "References: ${references}"

  # Blank line separates headers from body
  echo ""
  echo "$body"
}

# Map a filename's extension to a MIME content-type. Unknown extensions
# fall back to application/octet-stream (safe default for any binary).
mail_format_content_type() {
  local filename="$1"
  local ext
  ext=$(printf '%s' "$filename" | sed -n 's/.*\.\([A-Za-z0-9]\{1,10\}\)$/\1/p' | tr '[:upper:]' '[:lower:]')
  case "$ext" in
    txt|log|md)  echo "text/plain" ;;
    csv)         echo "text/csv" ;;
    html|htm)    echo "text/html" ;;
    json)        echo "application/json" ;;
    pdf)         echo "application/pdf" ;;
    png)         echo "image/png" ;;
    jpg|jpeg)    echo "image/jpeg" ;;
    gif)         echo "image/gif" ;;
    zip)         echo "application/zip" ;;
    doc)         echo "application/msword" ;;
    docx)        echo "application/vnd.openxmlformats-officedocument.wordprocessingml.document" ;;
    xls)         echo "application/vnd.ms-excel" ;;
    xlsx)        echo "application/vnd.openxmlformats-officedocument.spreadsheetml.sheet" ;;
    mp3)         echo "audio/mpeg" ;;
    mp4)         echo "video/mp4" ;;
    *)           echo "application/octet-stream" ;;
  esac
}

mail_format_mime_boundary() {
  echo "mailcli-$(date +%s)-$$-${RANDOM}"
}

# Compose a multipart/mixed RFC 2822 message: a text/plain body part plus
# one base64-encoded part per attachment. Attachment paths are passed as a
# newline-separated list (bash 3.x compatible — no array args across the
# 9th positional parameter).
mail_format_compose_multipart() {
  local from="$1" to="$2" subject="$3" body="$4"
  local cc="${5:-}" bcc="${6:-}" in_reply_to="${7:-}" references="${8:-}"
  local attachments="${9:-}"

  local msg_id date_str boundary
  msg_id=$(mail_format_message_id)
  date_str=$(date -R 2>/dev/null || date '+%a, %d %b %Y %H:%M:%S %z')
  boundary=$(mail_format_mime_boundary)

  cat <<EOF
From: ${from}
To: ${to}
Subject: ${subject}
Date: ${date_str}
Message-ID: ${msg_id}
MIME-Version: 1.0
EOF
  [ -n "$cc" ] && echo "Cc: ${cc}"
  [ -n "$in_reply_to" ] && echo "In-Reply-To: ${in_reply_to}"
  [ -n "$references" ] && echo "References: ${references}"
  echo "Content-Type: multipart/mixed; boundary=\"${boundary}\""
  echo ""
  echo "--${boundary}"
  echo "Content-Type: text/plain; charset=UTF-8"
  echo "Content-Transfer-Encoding: 8bit"
  echo ""
  echo "$body"

  local att base ctype
  while IFS= read -r att; do
    [ -z "$att" ] && continue
    base=$(basename "$att")
    ctype=$(mail_format_content_type "$base")
    echo "--${boundary}"
    echo "Content-Type: ${ctype}; name=\"${base}\""
    echo "Content-Transfer-Encoding: base64"
    echo "Content-Disposition: attachment; filename=\"${base}\""
    echo ""
    base64 < "$att"
    echo ""
  done <<< "$attachments"

  echo "--${boundary}--"
}

# Parse headers from raw email → JSON
mail_format_parse_headers() {
  local raw="$1"
  raw=${raw//$'\r'/}

  # Extract headers (everything before first blank line) and unfold
  # multi-line headers (continuation lines start with whitespace), all in
  # bash: three external sed launches cost seconds on Windows/MSYS.
  local headers="" _l _stripped
  case "$raw" in
    $'\n'*) ;;
    *) headers=${raw%%$'\n\n'*} ;;
  esac
  while [ "${headers%$'\n'}" != "$headers" ]; do headers=${headers%$'\n'}; done
  if [ -n "$headers" ]; then
    local _out="" _first=1
    while IFS= read -r _l; do
      case "$_l" in
        [[:space:]]*)
          if [ "$_first" = 1 ]; then _out="$_l"; else
            _stripped=${_l#"${_l%%[![:space:]]*}"}
            _out="${_out} ${_stripped}"
          fi ;;
        *) if [ "$_first" = 1 ]; then _out="$_l"; else _out="${_out}"$'\n'"${_l}"; fi ;;
      esac
      _first=0
    done <<< "$headers"
    headers=$_out
  fi

  # Single in-shell pass: first occurrence of each header, no subprocesses.
  local from="" to="" subject="" date="" msg_id="" reply_to="" references=""
  local _hl _hk _hv _seen=" "
  while IFS= read -r _hl; do
    case "$_hl" in *:*) ;; *) continue ;; esac
    _hk=${_hl%%:*}; _hk=${_hk,,}
    _hv=${_hl#*:}; _hv=${_hv#"${_hv%%[![:space:]]*}"}
    case "$_seen" in *" $_hk "*) continue ;; esac
    case "$_hk" in
      from) from=$_hv ;; to) to=$_hv ;; subject) subject=$_hv ;; date) date=$_hv ;;
      message-id) msg_id=$_hv ;; in-reply-to) reply_to=$_hv ;; references) references=$_hv ;;
      *) continue ;;
    esac
    _seen="$_seen$_hk "
  done <<< "$headers"

  jq -n \
    --arg from "$from" \
    --arg to "$to" \
    --arg subject "$subject" \
    --arg date "$date" \
    --arg msg_id "$msg_id" \
    --arg reply_to "$reply_to" \
    --arg references "$references" \
    '{from: $from, to: $to, subject: $subject, date: $date, message_id: $msg_id, in_reply_to: $reply_to, references: $references}'
}

# Parse body from raw email → plain text
mail_format_parse_body() {
  local raw="$1"
  raw=$(printf "%s" "$raw" | tr -d '\r')

  # Get content after first blank line (body)
  local body
  body=$(echo "$raw" | sed '1,/^$/d')

  # Only the header section declares transfer encoding; body text may contain
  # a line that looks like a header and must remain plain content.
  local encoding
  encoding=$(echo "$raw" | sed '/^$/q' | grep -i '^Content-Transfer-Encoding:' | head -1 | sed 's/.*:[[:space:]]*//' | tr '[:upper:]' '[:lower:]')

  case "$encoding" in
    base64)
      echo "$body" | tr -d '\r\n' | base64 -d 2>/dev/null || echo "$body"
      ;;
    quoted-printable)
      # Basic QP decode: =XX → hex char, =\n → line continuation
      echo "$body" | sed 's/=$//' | perl -pe 's/=([0-9A-Fa-f]{2})/chr(hex($1))/ge' 2>/dev/null || echo "$body"
      ;;
    *)
      echo "$body"
      ;;
  esac
}

# Normalize a subject for thread grouping: strip repeated leading
# Re:/Fwd:/Fw: prefixes (case-insensitive) and surrounding whitespace.
# "Re: Fwd: Hello" and "Hello" both normalize to "Hello".
mail_format_normalize_subject() {
  local subject="$1"
  subject=$(printf '%s' "$subject" | sed 's/^[[:space:]]*//;s/[[:space:]]*$//')
  while :; do
    case "$subject" in
      [Rr][Ee]:*|[Ff][Ww][Dd]:*|[Ff][Ww]:*)
        subject="${subject#*:}"
        subject=$(printf '%s' "$subject" | sed 's/^[[:space:]]*//')
        ;;
      *) break ;;
    esac
  done
  printf '%s' "$subject"
}

# Quote body text for reply (prefix each line with "> ")
mail_format_quote() {
  local body="$1"
  echo "$body" | sed 's/^/> /'
}

# Parse a raw multi-message "FETCH n:m (UID BODY[HEADER] {len})" response
# (as returned by mail_imap_fetch_headers_range) into one TSV line per
# message: "<uid>\t<base64 header block>". Structural parsing only — it
# does NOT trust the literal {len} byte count (unverifiable without a live
# IMAP server), it bounds each header block between one "* n FETCH (UID ..."
# boundary and the next (or a standalone ")" line). Emits nothing if no
# boundary line is found at all, so the caller can detect "unparseable" and
# fall back to the SEARCH-based path.
mail_format_parse_fetch_range() {
  local raw="$1"
  raw=$(printf "%s" "$raw" | tr -d '\r')

  local uid=""
  local -a block=()
  local line

  _flush_block() {
    if [ -n "$uid" ]; then
      local text
      text=$(printf '%s\n' "${block[@]}")
      printf '%s\t%s\n' "$uid" "$(printf '%s' "$text" | base64 | tr -d '\n')"
    fi
    uid=""
    block=()
  }

  while IFS= read -r line; do
    case "$line" in
      "* "*"FETCH ("*"UID "*)
        _flush_block
        uid=$(printf '%s' "$line" | sed -En 's/.*UID[[:space:]]+([0-9]+).*/\1/p')
        ;;
      ")")
        _flush_block
        ;;
      *)
        [ -n "$uid" ] && block+=("$line")
        ;;
    esac
  done <<< "$raw"
  _flush_block
}

# Print a bold table header + separator matching mail_format_summary_line's
# column widths (pass wide=1 to match --wide's untruncated columns — in
# that case just print a plain fixed header since data widths vary per row).
mail_format_table_header() {
  local wide="${1:-0}"
  local from_w subject_w
  if [ "$wide" -eq 1 ]; then
    from_w=30; subject_w=50
  else
    read -r from_w subject_w <<< "$(_mail_col_widths)"
  fi
  printf "${C_BOLD}%-6s   %-${from_w}s %-${subject_w}s %s${C_RESET}\n" "UID" "FROM" "SUBJECT" "DATE"
  printf "%-6s   %-${from_w}s %-${subject_w}s %s\n" "---" "----" "-------" "----"
}

# Format a message summary for table display. Column widths scale with the
# terminal width (min 30/50 for from/subject); pass wide=1 to disable
# truncation entirely (--wide).
mail_format_summary_line() {
  local uid="$1" headers_json="$2" flags="${3:-}" wide="${4:-0}"

  local from subject date_raw date
  from=$(echo "$headers_json" | jq -r '.from')
  subject=$(echo "$headers_json" | jq -r '.subject')
  date_raw=$(echo "$headers_json" | jq -r '.date')
  date=$(mail_format_relative_date "$date_raw")

  local from_w subject_w
  read -r from_w subject_w <<< "$(_mail_col_widths)"
  if [ "$wide" -eq 1 ]; then
    from_w=${#from}
    subject_w=${#subject}
  else
    from=$(_mail_truncate "$from" "$from_w")
    subject=$(_mail_truncate "$subject" "$subject_w")
  fi

  local unread=1 starred=0
  case "$flags" in *Seen*) unread=0 ;; esac
  case "$flags" in *Flagged*) starred=1 ;; esac

  local star_mark="  "
  [ "$starred" -eq 1 ] && star_mark="${C_YELLOW}★${C_RESET} "

  # Pad the PLAIN text to width first, then wrap in color codes — color
  # escapes are zero-width on screen but count toward printf's %-Ns width,
  # which would misalign columns if applied before padding.
  local from_padded subject_padded
  from_padded=$(printf "%-${from_w}s" "$from")
  subject_padded=$(printf "%-${subject_w}s" "$subject")

  local from_c="$from_padded" subject_c="$subject_padded"
  if [ "$unread" -eq 1 ]; then
    from_c="${C_BOLD}${from_padded}${C_RESET}"
    subject_c="${C_BOLD}${subject_padded}${C_RESET}"
  fi

  printf "%-6s %s%s %s ${C_DIM}%s${C_RESET}\n" \
    "$uid" "$star_mark" "$from_c" "$subject_c" "$date"
}
