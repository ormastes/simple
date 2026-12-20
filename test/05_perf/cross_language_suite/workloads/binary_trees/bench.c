#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct Node { struct Node *l, *r; } Node;
static Node *make_tree(int d) {
    Node *n = (Node *)malloc(sizeof(Node));
    if (d <= 0) { n->l = NULL; n->r = NULL; return n; }
    n->l = make_tree(d - 1);
    n->r = make_tree(d - 1);
    return n;
}
static int64_t item_check(const Node *n) {
    return n->l ? 1 + item_check(n->l) + item_check(n->r) : 1;
}
static void free_tree(Node *n) {
    if (!n) return;
    free_tree(n->l); free_tree(n->r); free(n);
}
int main(void) {
    int min_d = 4, max_d = 12;
    Node *st = make_tree(max_d + 1);
    int64_t total = item_check(st);
    free_tree(st);
    Node *ll = make_tree(max_d);
    for (int d = min_d; d <= max_d; d += 2) {
        int iters = 1 << (max_d - d + min_d);
        int64_t chk = 0;
        for (int i = 0; i < iters; i++) {
            Node *t = make_tree(d); chk += item_check(t); free_tree(t);
        }
        total += chk;
    }
    total += item_check(ll);
    free_tree(ll);
    printf("binary_trees=%lld\n", (long long)total);
    return 0;
}
