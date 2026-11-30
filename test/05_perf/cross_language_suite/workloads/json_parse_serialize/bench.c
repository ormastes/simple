#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { int64_t id; char name[24]; int64_t val; int ok; } Item;

static const char *skip_ws(const char *p) {
    while (*p == ' ' || *p == '\n' || *p == '\r' || *p == '\t') p++;
    return p;
}
static const char *parse_str(const char *p, char *buf, size_t cap) {
    if (*p != '"') return NULL;
    p++;
    size_t n = 0;
    while (*p && *p != '"') {
        if (*p == '\\' && p[1]) p++;
        if (n + 1 < cap) buf[n++] = *p;
        p++;
    }
    if (*p != '"') return NULL;
    buf[n] = '\0';
    return p + 1;
}
static const char *parse_int64(const char *p, int64_t *out) {
    char *end = NULL;
    *out = strtoll(p, &end, 10);
    return (end == p) ? NULL : end;
}
static int parse_items(const char *src, Item *items, int max_n) {
    const char *p = skip_ws(src);
    if (*p != '[') return -1;
    p = skip_ws(p + 1);
    int n = 0;
    while (*p && *p != ']') {
        if (*p != '{' || n >= max_n) return -1;
        p = skip_ws(p + 1);
        Item it = {0};
        while (*p && *p != '}') {
            char key[32];
            p = parse_str(p, key, sizeof(key));
            if (!p) return -1;
            p = skip_ws(p);
            if (*p != ':') return -1;
            p = skip_ws(p + 1);
            if (strcmp(key, "id") == 0) { p = parse_int64(p, &it.id); }
            else if (strcmp(key, "val") == 0) { p = parse_int64(p, &it.val); }
            else if (strcmp(key, "name") == 0) { p = parse_str(p, it.name, sizeof(it.name)); }
            else if (strcmp(key, "ok") == 0) {
                if (strncmp(p, "true", 4) == 0) { it.ok = 1; p += 4; }
                else if (strncmp(p, "false", 5) == 0) { it.ok = 0; p += 5; }
                else return -1;
            } else return -1;
            if (!p) return -1;
            p = skip_ws(p);
            if (*p == ',') p = skip_ws(p + 1);
        }
        if (*p != '}') return -1;
        items[n++] = it;
        p = skip_ws(p + 1);
        if (*p == ',') p = skip_ws(p + 1);
    }
    return n;
}
int main(void) {
    char *payload = malloc(16384);
    char *out = malloc(16384);
    size_t pos = 0;
    payload[pos++] = '[';
    for (int i = 0; i < 100; i++) {
        if (i > 0) payload[pos++] = ',';
        pos += sprintf(payload + pos, "{\"id\":%d,\"name\":\"item_%d\",\"val\":%d,\"ok\":%s}",
                       i, i, (i * 37 + 13) % 1000, (i % 2 == 0) ? "true" : "false");
    }
    payload[pos++] = ']';
    payload[pos] = '\0';

    int64_t total_bytes = 0, sum_vals = 0;
    Item items[128];
    for (int r = 0; r < 20; r++) {
        int n = parse_items(payload, items, 128);
        size_t opos = 0;
        out[opos++] = '[';
        for (int i = 0; i < n; i++) {
            sum_vals += items[i].id + items[i].val;
            if (i > 0) out[opos++] = ',';
            opos += sprintf(out + opos, "{\"id\":%lld,\"name\":\"%s\",\"val\":%lld,\"ok\":%s}",
                            (long long)items[i].id, items[i].name, (long long)items[i].val,
                            items[i].ok ? "true" : "false");
        }
        out[opos++] = ']';
        out[opos] = '\0';
        total_bytes += (int64_t)opos;
    }
    printf("json_chk=%lld,%lld\n", (long long)total_bytes, (long long)sum_vals);
    free(payload);
    free(out);
    return 0;
}
