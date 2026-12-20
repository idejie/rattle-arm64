// Shared harness for separately linked Rattle and Rust functions.
#include <stdint.h>
#include <stdio.h>
#include <time.h>

extern uint64_t pack(uint32_t, uint32_t);
extern uint64_t flip(uint64_t);

static int valid(uint64_t edge) {
    uint32_t a = edge >> 32, b = edge;
    return pack(a, b) == edge && flip(edge) == (((uint64_t)b << 32) | a)
        && flip(flip(edge)) == edge;
}

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1000000000ULL + t.tv_nsec;
}

int main(void) {
    const uint32_t values[] = {0, 1, 0x7fffffff, 0x80000000, 0xfffffffe, UINT32_MAX};
    for (int i = 0; i < 6; ++i)
        for (int j = 0; j < 6; ++j)
            if (!valid(((uint64_t)values[i] << 32) | values[j])) return 1;

    uint64_t x = 123456789;
    for (int i = 0; i < 1000000; ++i) {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        if (!valid(x)) return 2;
    }

    const unsigned n = 20000000;
    uint64_t sum = 0, start = now();
    for (unsigned i = 0; i < n; ++i)
        sum += pack(i, i ^ 0xabadcafe);
    uint64_t mid = now();
    for (unsigned i = 0; i < n; ++i)
        sum += flip(x + i);
    uint64_t end = now();
    printf("%.6f %.6f %llu\n", (mid-start)/(double)n, (end-mid)/(double)n,
           (unsigned long long)sum);
}
