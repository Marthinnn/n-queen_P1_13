#ifndef NQ_LOW_MEMORY
#define NQ_LOW_MEMORY 0
#endif

#include <cstdint>
#include <string>
#include <utility>
#include <vector>

#include "nqueens.h"

namespace {

typedef uint32_t u32;
const int MAXN = 32;

template <bool Collect, bool Holes>
long search(int n, u32 full, const u32* hole, const u32* dead, bool mirror,
            std::vector<std::vector<int>>* out) {
  u32 cl[MAXN], d1[MAXN], d2[MAXN], av[MAXN];
  int col[MAXN];
  const int last = n - 1;
  long count = 0;

  cl[0] = d1[0] = d2[0] = 0;
  av[0] = ~hole[0] & full;
  int r = 0;
  for (;;) {
    u32 a = av[r];
    if (!a) {
      if (r == 0) break;
      --r;
      continue;
    }
    const u32 p = a & (0u - a);
    av[r] = a ^ p;
    col[r] = __builtin_ctz(p);

    const u32 nc = cl[r] | p;
    const u32 n1 = (d1[r] | p) << 1;
    const u32 n2 = (d2[r] | p) >> 1;

    if (r == last - 1) {
      const u32 rem = ~nc & full;
      if (!(rem & (n1 | n2 | hole[last]))) {
        col[last] = __builtin_ctz(rem);
        if (Collect) {
          out->push_back(std::vector<int>(col, col + n));
          if (mirror) {
            std::vector<int> m(n);
            for (int i = 0; i < n; ++i) m[i] = last - col[i];
            out->push_back(std::move(m));
          }
          NQ_SNAPSHOT(nq::queensOf(std::vector<int>(col, col + n)), "solution " + std::to_string(out->size()));
        } else {
          count += mirror ? 2 : 1;
        }
      }
      continue;
    }

    ++r;
    cl[r] = nc;
    d1[r] = n1;
    d2[r] = n2;
    u32 next = ~(nc | n1 | n2 | hole[r]) & full;
    if (Holes && (~nc & dead[r])) next = 0;
    av[r] = next;
  }
  return count;
}

struct Ctx {
  const u32* hole;
  const u32* dead;
  int col[MAXN];
  long count;
  bool mirror;
  std::vector<std::vector<int>>* out;
};

template <int N, bool Collect>
inline void emitSolution(Ctx& x) {
  if (Collect) {
    x.out->push_back(std::vector<int>(x.col, x.col + N));
    if (x.mirror) {
      std::vector<int> m(N);
      for (int i = 0; i < N; ++i) m[i] = (N - 1) - x.col[i];
      x.out->push_back(std::move(m));
    }
    NQ_SNAPSHOT(nq::queensOf(std::vector<int>(x.col, x.col + N)), "solution " + std::to_string(x.out->size()));
  } else {
    x.count += x.mirror ? 2 : 1;
  }
}

template <int N, int R, bool Collect, bool Holes>
inline void go(Ctx& x, u32 cols, u32 d1, u32 d2) {
  constexpr u32 FULL = (1u << N) - 1;
  if constexpr (R == N - 2) {
    u32 avail = ~(cols | d1 | d2 | x.hole[R]) & FULL;
    while (avail) {
      const u32 p = avail & (0u - avail);
      avail ^= p;
      const u32 rem = ~(cols | p) & FULL;
      if (!(rem & (((d1 | p) << 1) | ((d2 | p) >> 1) | x.hole[N - 1]))) {
        x.col[R] = __builtin_ctz(p);
        x.col[N - 1] = __builtin_ctz(rem);
        emitSolution<N, Collect>(x);
      }
    }
  } else {
    if (Holes && (~cols & x.dead[R])) return;
    u32 avail = ~(cols | d1 | d2 | x.hole[R]) & FULL;
    while (avail) {
      const u32 p = avail & (0u - avail);
      avail ^= p;
      x.col[R] = __builtin_ctz(p);
      go<N, R + 1, Collect, Holes>(x, cols | p, (d1 | p) << 1, (d2 | p) >> 1);
    }
  }
}

template <int N, bool Collect, bool Holes>
long fixedN(const u32* hole, const u32* dead, bool mirror, std::vector<std::vector<int>>* out) {
  Ctx x;
  x.hole = hole;
  x.dead = dead;
  x.count = 0;
  x.mirror = mirror;
  x.out = out;
  go<N, 0, Collect, Holes>(x, 0, 0, 0);
  return x.count;
}

template <bool Collect, bool Holes>
long dispatch(int n, u32 full, const u32* hole, const u32* dead, bool mirror, std::vector<std::vector<int>>* out) {
  switch (n) {
    case 4: return fixedN<4, Collect, Holes>(hole, dead, mirror, out);
    case 5: return fixedN<5, Collect, Holes>(hole, dead, mirror, out);
    case 6: return fixedN<6, Collect, Holes>(hole, dead, mirror, out);
    case 7: return fixedN<7, Collect, Holes>(hole, dead, mirror, out);
    case 8: return fixedN<8, Collect, Holes>(hole, dead, mirror, out);
    case 9: return fixedN<9, Collect, Holes>(hole, dead, mirror, out);
    case 10: return fixedN<10, Collect, Holes>(hole, dead, mirror, out);
    case 11: return fixedN<11, Collect, Holes>(hole, dead, mirror, out);
    case 12: return fixedN<12, Collect, Holes>(hole, dead, mirror, out);
    default: return search<Collect, Holes>(n, full, hole, dead, mirror, out);
  }
}

}  // namespace

std::vector<std::vector<int>> solveHoles(int n, const std::vector<std::string>& grid) {
  std::vector<std::vector<int>> solutions;
  if (n < 1 || n > MAXN) return solutions;
  if (n == 1) {
    if (grid[0][0] != 'H') solutions.push_back(std::vector<int>(1, 0));
    return solutions;
  }
  if (n < 4) return solutions;

  const u32 full = (n == 32) ? 0xFFFFFFFFu : ((1u << n) - 1);

  u32 hole[MAXN];
  bool symmetric = true;
  for (int r = 0; r < n; ++r) {
    u32 m = 0;
    for (int c = 0; c < n; ++c) {
      if (grid[r][c] == 'H') m |= 1u << c;
      if (grid[r][c] != grid[r][n - 1 - c]) symmetric = false;
    }
    if (m == full) return solutions;
    hole[r] = m;
  }

  struct Job {
    u32 allow0, allow1;
    bool mirror;
  };
  Job jobs[2];
  int jobCount = 0;
  const u32 left = (1u << (n / 2)) - 1;
  if (symmetric && !snapshotsEnabled()) {
    jobs[jobCount++] = {left, full, true};
    if (n & 1) jobs[jobCount++] = {1u << (n / 2), left, true};
  } else {
    jobs[jobCount++] = {full, full, false};
  }

  struct Prepared {
    u32 hole[MAXN], dead[MAXN];
    bool feasible, anyDead, mirror;
  } prep[2];

  for (int j = 0; j < jobCount; ++j) {
    Prepared& P = prep[j];
    for (int r = 0; r < n; ++r) P.hole[r] = hole[r];
    P.hole[0] |= ~jobs[j].allow0 & full;
    P.hole[1] |= ~jobs[j].allow1 & full;
    P.mirror = jobs[j].mirror;
    u32 reach = 0;
    P.anyDead = false;
    for (int r = n - 1; r >= 0; --r) {
      reach |= ~P.hole[r] & full;
      P.dead[r] = ~reach & full;
      if (P.dead[r]) P.anyDead = true;
    }
    P.feasible = (reach == full);
    if (P.hole[0] == full || P.hole[1] == full) P.feasible = false;
  }

#if NQ_LOW_MEMORY
  if (!snapshotsEnabled()) {
    long total = 0;
    for (int j = 0; j < jobCount; ++j) {
      if (!prep[j].feasible) continue;
      total += prep[j].anyDead
                   ? dispatch<false, true>(n, full, prep[j].hole, prep[j].dead, prep[j].mirror, nullptr)
                   : dispatch<false, false>(n, full, prep[j].hole, prep[j].dead, prep[j].mirror, nullptr);
    }
    solutions.reserve(static_cast<size_t>(total));
  }
#endif

  for (int j = 0; j < jobCount; ++j) {
    if (!prep[j].feasible) continue;
    if (prep[j].anyDead)
      dispatch<true, true>(n, full, prep[j].hole, prep[j].dead, prep[j].mirror, &solutions);
    else
      dispatch<true, false>(n, full, prep[j].hole, prep[j].dead, prep[j].mirror, &solutions);
  }
  return solutions;
}
```[cite: 1]
