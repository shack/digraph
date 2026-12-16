/* Plain C version of bench/Bench.lean: same graph (same PRNG, same layout), same traversals.
   Node record = [header = data << 8 | arity][children ptr][payload], ids = offsets into nodes.

   Optional overheads of the Lean version, to measure their cost (e.g. CFLAGS=-DRTDIV bench/run.sh):
   -DRTDIV  divide by a record size known only at runtime (like `g.recordSize`) instead of the
            constant 3, which the compiler turns into a multiplication
   -DGROW   start the BFS queue and the DFS stack with 1024 entries and double them when full
            (like `NodeArray.empty g 1024` and `push`) instead of allocating them at full size */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifdef RTDIV
static volatile uint64_t rec_init = 3;  /* volatile: the compiler cannot see the value */
static uint64_t rec;
#define REC rec
#else
#define REC 3
#endif

#ifdef GROW
#define WORKLIST_CAP(n) 1024
#define WORKLIST_PUSH(a, cap, len, v) do { \
        if ((len) == (cap)) { (cap) *= 2; (a) = realloc((a), sizeof(uint64_t) * (cap)); } \
        (a)[(len)++] = (v); } while (0)
#else
#define WORKLIST_CAP(n) (n)
#define WORKLIST_PUSH(a, cap, len, v) ((a)[(len)++] = (v))
#endif

static uint64_t *nodes, *children;
static size_t nnodes_words, nchildren;

static inline uint64_t next(uint64_t *s) {
    uint64_t z = (*s += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static double now_ms(void) {
    struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1e3 + t.tv_nsec / 1e6;
}

static void build(size_t n, size_t d) {
    nodes = malloc(sizeof(uint64_t) * REC * n);
    children = malloc(sizeof(uint64_t) * d * n);
    uint64_t s = 42;
    nnodes_words = 0; nchildren = 0;
    for (size_t i = 0; i < n; i++) {
        size_t arity = 0, ptr = nchildren;
        if (i > 0)
            for (size_t j = 0; j < d; j++) {
                uint64_t r = next(&s);
                children[nchildren++] = REC * (r % i);
                arity++;
            }
        uint64_t r = next(&s);
        nodes[nnodes_words++] = ((uint64_t)i << 8) | arity;
        nodes[nnodes_words++] = ptr;
        nodes[nnodes_words++] = r % 1000;
    }
}

typedef struct { size_t count; uint64_t sum; } result;

static result bfs(uint64_t root) {
    size_t n = nnodes_words / REC;
    uint8_t *visited = calloc(n, 1);
    size_t cap = WORKLIST_CAP(n);
    uint64_t *queue = malloc(sizeof(uint64_t) * cap);
    size_t head = 0, tail = 0;
    result res = {0, 0};
    visited[root / REC] = 1; queue[tail++] = root;
    while (head < tail) {
        uint64_t id = queue[head++];
        res.count++; res.sum += nodes[id + 2];
        uint64_t arity = nodes[id] & 0xff, ptr = nodes[id + 1];
        for (uint64_t i = 0; i < arity; i++) {
            uint64_t c = children[ptr + i];
            if (!visited[c / REC]) { visited[c / REC] = 1; WORKLIST_PUSH(queue, cap, tail, c); }
        }
    }
    free(visited); free(queue);
    return res;
}

static result dfs(uint64_t root) {
    size_t n = nnodes_words / REC;
    uint8_t *visited = calloc(n, 1);
    size_t cap = WORKLIST_CAP(n);
    uint64_t *stack = malloc(sizeof(uint64_t) * cap);
    size_t top = 0;
    result res = {0, 0};
    visited[root / REC] = 1; stack[top++] = root;
    while (top > 0) {
        uint64_t id = stack[--top];
        res.count++; res.sum += nodes[id + 2];
        uint64_t arity = nodes[id] & 0xff, ptr = nodes[id + 1];
        for (uint64_t i = 0; i < arity; i++) {
            uint64_t c = children[ptr + i];
            if (!visited[c / REC]) { visited[c / REC] = 1; WORKLIST_PUSH(stack, cap, top, c); }
        }
    }
    free(visited); free(stack);
    return res;
}

static void time_it(const char *name, result (*f)(uint64_t), size_t n, size_t rs) {
    double t0 = now_ms();
    size_t count = 0; uint64_t sum = 0;
    for (size_t k = 0; k < rs; k++) {
        result r = f(REC * (n - 1 - k));
        count += r.count; sum += r.sum;
    }
    double t1 = now_ms();
    printf("%s: %.0f ms  (visited %zu, checksum %llu)\n", name, t1 - t0, count, (unsigned long long)sum);
}

int main(int argc, char **argv) {
#ifdef RTDIV
    rec = rec_init;
#endif
    size_t n = argc > 1 ? strtoull(argv[1], 0, 10) : 1000000;
    size_t d = argc > 2 ? strtoull(argv[2], 0, 10) : 4;
    size_t rs = argc > 3 ? strtoull(argv[3], 0, 10) : 5;
    double t0 = now_ms();
    build(n, d);
    printf("c     graph: %zu nodes, %zu edges\n", (size_t)(nnodes_words / REC), nchildren);
    double t1 = now_ms();
    printf("c     build: %.0f ms\n", t1 - t0);
    time_it("c     bfs         ", bfs, n, rs);
    time_it("c     dfs         ", dfs, n, rs);
    return 0;
}
