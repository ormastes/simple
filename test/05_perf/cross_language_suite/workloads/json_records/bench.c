#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif
typedef struct {
  const unsigned char *data;
  size_t len, pos;
} Parser;
static size_t ws(const Parser *p, size_t i) {
  while (i < p->len && (p->data[i] == 32 || p->data[i] == 9 ||
                        p->data[i] == 10 || p->data[i] == 13))
    i++;
  return i;
}
static int token(Parser *p, const char *t) {
  size_t i = ws(p, p->pos), n = strlen(t);
  if (n > p->len - i || memcmp(p->data + i, t, n))
    return 0;
  p->pos = i + n;
  return 1;
}
static int number(Parser *p, int64_t *out) {
  size_t i = ws(p, p->pos), start = i;
  int64_t v = 0;
  while (i < p->len && p->data[i] >= 48 && p->data[i] <= 57) {
    if (i > start && p->data[start] == 48)
      return 0;
    v = v * 10 + p->data[i] - 48;
    if (v > 2147483647)
      return 0;
    i++;
  }
  if (i == start)
    return 0;
  p->pos = i;
  *out = v;
  return 1;
}
static int64_t *parse(const unsigned char *data, size_t len, size_t *used) {
  if (len > 16777216)
    return NULL;
  Parser p = {data, len, 0};
  if (!token(&p, "["))
    return NULL;
  // Each record consumes more input bytes than output cells. This bound is
  // safe.
  int64_t *rows = malloc((len + 1) * sizeof(*rows));
  if (!rows)
    return NULL;
  size_t count = 1;
  rows[0] = 0;
  if (token(&p, "]")) {
    if (ws(&p, p.pos) == len) {
      *used = count;
      return rows;
    }
    goto bad;
  }
  for (;;) {
    int64_t id, v;
    if (rows[0] >= 100000 || !token(&p, "{") || !token(&p, "\"id\"") ||
        !token(&p, ":") || !number(&p, &id) || !token(&p, ",") ||
        !token(&p, "\"name\"") || !token(&p, ":") || !token(&p, "\""))
      goto bad;
    size_t head = count, n = 0;
    if (count + 4 > len + 1)
      goto bad;
    rows[count++] = id;
    rows[count++] = 0;
    rows[count++] = 0;
    rows[count++] = 0;
    while (p.pos < len && data[p.pos] != 34) {
      unsigned char b = data[p.pos];
      if (!((b >= 97 && b <= 122) || (b >= 48 && b <= 57) || b == 95) ||
          n >= 1024 || count >= len + 1)
        goto bad;
      rows[count++] = b;
      p.pos++;
      n++;
    }
    if (p.pos >= len)
      goto bad;
    p.pos++;
    if (!token(&p, ",") || !token(&p, "\"val\"") || !token(&p, ":") ||
        !number(&p, &v) || !token(&p, ",") || !token(&p, "\"ok\"") ||
        !token(&p, ":"))
      goto bad;
    int flag = 0;
    if (token(&p, "true"))
      flag = 1;
    else if (!token(&p, "false"))
      goto bad;
    if (!token(&p, "}"))
      goto bad;
    rows[head + 1] = v;
    rows[head + 2] = flag;
    rows[head + 3] = (int64_t)n;
    rows[0]++;
    if (token(&p, "]")) {
      if (ws(&p, p.pos) == len) {
        *used = count;
        return rows;
      }
      goto bad;
    }
    if (!token(&p, ","))
      goto bad;
  }
bad:
  free(rows);
  return NULL;
}
static int arg_count(const char *s, size_t *out) {
  if (!*s || (*s == '0' && s[1]))
    return 0;
  size_t v = 0;
  for (; *s; s++) {
    if (*s < '0' || *s > '9')
      return 0;
    v = v * 10 + (size_t)(*s - '0');
    if (v > 100000)
      return 0;
  }
  *out = v;
  return 1;
}
int main(int argc, char **argv) {
  unsigned char *owned = NULL;
  const unsigned char *data = NULL;
  size_t len = 0;
  if (argc == 2) {
    size_t n;
    if (!arg_count(argv[1], &n))
      return 2;
    size_t cap = n * 80 + 3;
    owned = malloc(cap);
    if (!owned)
      return 1;
    owned[len++] = '[';
    for (size_t i = 0; i < n; i++) {
      if (i)
        owned[len++] = ',';
      int wrote =
          snprintf((char *)owned + len, cap - len,
                   "{\"id\":%zu,\"name\":\"item_%zu\",\"val\":%zu,\"ok\":%s}",
                   i, i, (i * 37 + 13) % 1000, i % 2 == 0 ? "true" : "false");
      if (wrote < 0 || (size_t)wrote >= cap - len) {
        free(owned);
        return 1;
      }
      len += (size_t)wrote;
    }
    owned[len++] = ']';
    data = owned;
  } else if (argc == 3 && !strcmp(argv[1], "--json")) {
    data = (const unsigned char *)argv[2];
    len = strlen(argv[2]);
  } else
    return 2;
  size_t used = 0;
  int64_t *rows = parse(data, len, &used);
  free(owned);
  if (!rows)
    return 2;
  int64_t digest = 0;
  for (size_t i = 0; i < used; i++)
    digest = (digest * 131 + rows[i] + 1) % 1000000007;
#ifdef _WIN32
  if (_setmode(_fileno(stdout), _O_BINARY) < 0) {
    free(rows);
    return 1;
  }
#endif
  if (argc == 3) {
    printf("json_values=");
    for (size_t i = 0; i < used; i++)
      printf("%s%" PRId64, i ? "," : "", rows[i]);
    printf("\n");
  } else
    printf("json_records=%" PRId64 ",%zu,%" PRId64 "\n", rows[0], used, digest);
  free(rows);
  return 0;
}
