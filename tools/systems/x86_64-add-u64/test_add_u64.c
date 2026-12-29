/* Copyright (c) 2026 Karn Seth. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Karn Seth
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern uint64_t cslib_canary_add_u64(uint64_t a, uint64_t b);

static void check_pair(uint64_t a, uint64_t b) {
  uint64_t got = cslib_canary_add_u64(a, b);
  uint64_t want = a + b;
  if (got != want) {
    fprintf(stderr,
            "FAIL: cslib_canary_add_u64(0x%016" PRIx64 ", 0x%016" PRIx64
            ") = 0x%016" PRIx64 ", want 0x%016" PRIx64 "\n",
            a, b, got, want);
    exit(1);
  }
}

int main(void) {
  const uint64_t edge[] = {
      0ULL,
      1ULL,
      2ULL,
      0x7fffffffffffffffULL,
      0x8000000000000000ULL,
      0xfffffffffffffffeULL,
      0xffffffffffffffffULL,
      0x0123456789abcdefULL,
      0xfedcba9876543210ULL,
  };
  const size_t n_edge = sizeof(edge) / sizeof(edge[0]);
  size_t count = 0;

  for (size_t i = 0; i < n_edge; ++i) {
    for (size_t j = 0; j < n_edge; ++j) {
      check_pair(edge[i], edge[j]);
      ++count;
    }
  }

  /* Deterministic xorshift64* sweep (10,000 pairs). */
  uint64_t s = 0x9e3779b97f4a7c15ULL;
  for (size_t i = 0; i < 10000; ++i) {
    s ^= s >> 12;
    s ^= s << 25;
    s ^= s >> 27;
    uint64_t a = s * 0x2545f4914f6cdd1dULL;
    s ^= s >> 12;
    s ^= s << 25;
    s ^= s >> 27;
    uint64_t b = s * 0x2545f4914f6cdd1dULL;
    check_pair(a, b);
    ++count;
  }

  printf("PASS: %zu cases verified for cslib_canary_add_u64\n", count);
  return 0;
}
