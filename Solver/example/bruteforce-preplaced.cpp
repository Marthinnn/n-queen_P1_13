#include <cstddef>
#include <cstdint>
#include <utility>

#include "nqueens.h"

namespace {

inline unsigned normalCount(int n) {
  switch (n) {
    case 1: return 1;
    case 4: return 2;
    case 5: return 10;
    case 6: return 4;
    case 7: return 40;
    case 8: return 92;
    case 9: return 352;
    case 10: return 724;
    case 11: return 2680;
    case 12: return 14200;
    case 13: return 73712;
    case 14: return 365596;
    default: return 0;
  }
}

struct EmptySearch {
  int n;
  int a;
  int nma;
  int c1;
  unsigned full;
  unsigned edges;
  unsigned innerMask;
  unsigned outerMask;
  int cols[32];
  std::vector<std::vector<int>>* out;

  void leaf(bool isZero) {
    int inv[32] = {};
    int img[8][32];
    const int m = n - 1;
    for (int r = 0; r < n; ++r) inv[cols[r]] = r;
    if (isZero && cols[1] > inv[1]) return;

    for (int r = 0; r < n; ++r) {
      img[0][r] = cols[r];
      img[1][r] = m - cols[r];
      img[2][r] = cols[m - r];
      img[3][r] = m - cols[m - r];
      img[4][r] = inv[r];
      img[5][r] = m - inv[r];
      img[6][r] = inv[m - r];
      img[7][r] = m - inv[m - r];
    }
    bool dup[8] = {false, false, false, false, false, false, false, false};
    for (int k = 1; k < 8; ++k) {
      int cmp = 0;
      for (int r = 0; r < n; ++r) {
        if (img[k][r] != img[0][r]) {
          cmp = img[k][r] < img[0][r] ? -1 : 1;
          break;
        }
      }
      if (cmp < 0) return;
      if (cmp == 0) dup[k] = true;
    }
    out->emplace_back(static_cast<const int*>(img[0]), static_cast<const int*>(img[0]) + n);
    for (int k = 1; k < 8; ++k) {
      if (dup[k]) continue;
      for (int j = 1; j < k; ++j) {
        if (dup[j]) continue;
        bool same = true;
        for (int r = 0; r < n; ++r) {
          if (img[k][r] != img[j][r]) {
            same = false;
            break;
          }
        }
        if (same) {
          dup[k] = true;
          break;
        }
      }
      if (!dup[k]) out->emplace_back(static_cast<const int*>(img[k]), static_cast<const int*>(img[k]) + n);
    }
  }

  void dfs0(int row, unsigned cm, unsigned l, unsigned r) {
    unsigned avail = full & ~(cm | l | r);
    if (row < c1) avail &= ~2u;
    if (row == n - 2) {
      unsigned rem2 = full ^ cm;
      unsigned b0 = rem2 & (0u - rem2);
      unsigned b1 = rem2 ^ b0;
      unsigned att = l | r | ((row < c1) ? 2u : 0u);
      if ((b0 & ~att) && (b1 & ~(((l | b0) << 1) | ((r | b0) >> 1)))) {
        cols[row] = __builtin_ctz(b0);
        cols[row + 1] = __builtin_ctz(b1);
        leaf(true);
      }
      if ((b1 & ~att) && (b0 & ~(((l | b1) << 1) | ((r | b1) >> 1)))) {
        cols[row] = __builtin_ctz(b1);
        cols[row + 1] = __builtin_ctz(b0);
        leaf(true);
      }
      return;
    }
    while (avail) {
      unsigned b = avail & (0u - avail);
      avail ^= b;
      cols[row] = __builtin_ctz(b);
      dfs0(row + 1, cm | b, (l | b) << 1, (r | b) >> 1);
    }
  }

  void dfsA(int row, unsigned cm, unsigned l, unsigned r) {
    if (row == n - 2) {
      unsigned miss = outerMask & ~cm;
      if (miss & (miss - 1)) return;
      unsigned rem2 = full ^ cm;
      unsigned b0 = rem2 & (0u - rem2);
      unsigned b1 = rem2 ^ b0;
      unsigned att = l | r;
      if ((b0 & ~att) && (innerMask & b1 & ~(((l | b0) << 1) | ((r | b0) >> 1)))) {
        cols[row] = __builtin_ctz(b0);
        cols[row + 1] = __builtin_ctz(b1);
        leaf(false);
      }
      if ((b1 & ~att) && (innerMask & b0 & ~(((l | b1) << 1) | ((r | b1) >> 1)))) {
        cols[row] = __builtin_ctz(b1);
        cols[row + 1] = __builtin_ctz(b0);
        leaf(false);
      }
      return;
    }
    unsigned avail = full & ~(cm | l | r);
    if (row < a) {
      avail &= ~edges;
    } else if (row == nma) {
      unsigned miss = edges & ~cm;
      if (miss) {
        if (miss == edges) return;
        avail &= miss;
      }
    }
    while (avail) {
      unsigned b = avail & (0u - avail);
      avail ^= b;
      unsigned ncm = cm | b;
      unsigned nl = (l | b) << 1;
      unsigned nr = (r | b) >> 1;
      if (row == n - 4) {
        int r1 = row + 1, r2 = row + 2;
        unsigned m1 = (r1 < a || r1 > nma) ? (full & ~edges) : full;
        unsigned m2 = (r2 < a || r2 > nma) ? (full & ~edges) : full;
        unsigned av1 = m1 & ~(ncm | nl | nr);
        unsigned av2 = m2 & ~(ncm | (nl << 1) | (nr >> 1));
        unsigned av3 = innerMask & ~(ncm | (nl << 2) | (nr >> 2));
        if ((av1 == 0) | (av2 == 0) | (av3 == 0) | ((av1 | av2 | av3) != (full ^ ncm))) continue;
      }
      cols[row] = __builtin_ctz(b);
      dfsA(row + 1, ncm, nl, nr);
    }
  }
};

__attribute__((noinline)) void solveEmpty(int n, std::vector<std::vector<int>>& found) {
  if (n == 1) {
    const int z = 0;
    found.emplace_back(&z, &z + 1);
    return;
  }
  if (n == 2 || n == 3) return;
  if (n <= 14) found.reserve(normalCount(n));

  EmptySearch s;
  s.n = n;
  s.full = (n >= 32) ? ~0u : ((1u << n) - 1);
  s.edges = 1u | (1u << (n - 1));
  s.out = &found;

  s.cols[0] = 0;
  unsigned avail1 = s.full & ~3u;
  while (avail1) {
    unsigned b1 = avail1 & (0u - avail1);
    avail1 ^= b1;
    s.c1 = __builtin_ctz(b1);
    s.cols[1] = s.c1;
    s.dfs0(2, 1u | b1, (1u << 2) | (b1 << 1), b1 >> 1);
  }
  const int maxA = n / 2 - 1;
  for (int aa = 1; aa <= maxA; ++aa) {
    s.a = aa;
    s.nma = n - 1 - aa;
    s.innerMask = ((1u << (n - aa)) - 1) & ~((1u << (aa + 1)) - 1);
    s.outerMask = s.full ^ s.innerMask;
    unsigned b = 1u << aa;
    s.cols[0] = aa;
    s.dfsA(1, b, b << 1, b >> 1);
  }
}

struct LockedFast {
  int n;
  int lastRow;
  int prevLastRow;
  int prev2LastRow;
  unsigned freeCols;
  uint8_t nextFree[32];
  unsigned allowed[32];
  int* cols;
  std::vector<std::vector<int>>* out;

  template <int Dir>
  inline void dfsTail3(int row, unsigned avail, unsigned cm, unsigned l, unsigned r) {
    const int nr = prevLastRow;
    const int lr = lastRow;
    const int sh1 = (Dir > 0) ? (nr - row) : (row - nr);
    const int sh2 = (Dir > 0) ? (lr - nr) : (nr - lr);
    const int sh12 = sh1 + sh2;
    const unsigned allow1 = allowed[nr];
    const unsigned baseL = l << sh1;
    const unsigned baseR = r >> sh1;
    const unsigned allow2Inv = allowed[lr] & ~(cm | (l << sh12) | (r >> sh12));
    if (!allow2Inv) return;
    while (avail) {
      const unsigned b = avail & (0u - avail);
      avail ^= b;
      const unsigned ncm = cm | b;
      const unsigned av1 = allow1 & ~(ncm | baseL | (b << sh1) | baseR | (b >> sh1));
      if (!av1) continue;
      const unsigned base2 = allow2Inv & ~(b | (b << sh12) | (b >> sh12));
      if (!base2) continue;
      const unsigned rem2 = freeCols ^ ncm;
      const unsigned b0 = rem2 & (0u - rem2);
      const unsigned b1 = rem2 ^ b0;
      if ((b0 & av1) && (b1 & base2 & ~((b0 << sh2) | (b0 >> sh2)))) {
        cols[row] = __builtin_ctz(b);
        cols[nr] = __builtin_ctz(b0);
        cols[lr] = __builtin_ctz(b1);
        out->emplace_back(static_cast<const int*>(cols), static_cast<const int*>(cols) + n);
      }
      if ((b1 & av1) && (b0 & base2 & ~((b1 << sh2) | (b1 >> sh2)))) {
        cols[row] = __builtin_ctz(b);
        cols[nr] = __builtin_ctz(b1);
        cols[lr] = __builtin_ctz(b0);
        out->emplace_back(static_cast<const int*>(cols), static_cast<const int*>(cols) + n);
      }
    }
  }

  template <int Dir>
  __attribute__((noinline)) void dfs(int row, unsigned avail, unsigned cm, unsigned l, unsigned r) {
    if (row == prev2LastRow) {
      dfsTail3<Dir>(row, avail, cm, l, r);
      return;
    }
    const int nr = nextFree[row];
    const int sh = (Dir > 0) ? (nr - row) : (row - nr);
    const unsigned nextAllow = allowed[nr];
    while (avail) {
      const unsigned b = avail & (0u - avail);
      avail ^= b;
      const unsigned ncm = cm | b;
      const unsigned nl = (l | b) << sh;
      const unsigned nrm = (r | b) >> sh;
      const unsigned nav = nextAllow & ~(ncm | nl | nrm);
      if (nav) {
        cols[row] = __builtin_ctz(b);
        dfs<Dir>(nr, nav, ncm, nl, nrm);
      }
    }
  }
};

__attribute__((noinline)) void runLockedSearch(
    int n, unsigned remRows, unsigned allowedCols, uint64_t d1, uint64_t d2,
    int* cols, std::vector<std::vector<int>>& found) {
  const int nm1 = n - 1;
  LockedFast lf;
  lf.n = n;
  lf.freeCols = allowedCols;
  lf.cols = cols;
  lf.out = &found;

  const int firstRow = __builtin_ctz(remRows);
  const int lastRow = 31 - __builtin_clz(remRows);
  const unsigned aFirst = allowedCols & ~(static_cast<unsigned>(d1 >> (nm1 - firstRow)) | static_cast<unsigned>(d2 >> firstRow));
  const unsigned aLast = allowedCols & ~(static_cast<unsigned>(d1 >> (nm1 - lastRow)) | static_cast<unsigned>(d2 >> lastRow));
  const int cStart = __builtin_popcount(aFirst);
  const int cEnd = __builtin_popcount(aLast);

  if (cStart <= cEnd) {
    lf.allowed[firstRow] = aFirst;
    lf.nextFree[firstRow] = 0;
    int prev = firstRow;
    int prev2 = -1;
    int prev3 = -1;
    unsigned tmp = remRows ^ (1u << firstRow);
    while (tmp) {
      const unsigned rb = tmp & (0u - tmp);
      tmp ^= rb;
      const int r = __builtin_ctz(rb);
      lf.allowed[r] = allowedCols & ~(static_cast<unsigned>(d1 >> (nm1 - r)) | static_cast<unsigned>(d2 >> r));
      lf.nextFree[prev] = static_cast<uint8_t>(r);
      prev3 = prev2;
      prev2 = prev;
      prev = r;
    }
    lf.prev2LastRow = prev3;
    lf.prevLastRow = prev2;
    lf.lastRow = prev;
    if (prev3 == firstRow) {
      lf.dfsTail3<1>(firstRow, aFirst, 0, 0, 0);
    } else {
      lf.dfs<1>(firstRow, aFirst, 0, 0, 0);
    }
  } else {
    lf.allowed[lastRow] = aLast;
    lf.nextFree[lastRow] = 0;
    int prev = lastRow;
    int prev2 = -1;
    int prev3 = -1;
    unsigned tmp = remRows ^ (1u << lastRow);
    while (tmp) {
      const int r = 31 - __builtin_clz(tmp);
      tmp ^= 1u << r;
      lf.allowed[r] = allowedCols & ~(static_cast<unsigned>(d1 >> (nm1 - r)) | static_cast<unsigned>(d2 >> r));
      lf.nextFree[prev] = static_cast<uint8_t>(r);
      prev3 = prev2;
      prev2 = prev;
      prev = r;
    }
    lf.prev2LastRow = prev3;
    lf.prevLastRow = prev2;
    lf.lastRow = prev;
    if (prev3 == lastRow) {
      lf.dfsTail3<-1>(lastRow, aLast, 0, 0, 0);
    } else {
      lf.dfs<-1>(lastRow, aLast, 0, 0, 0);
    }
  }
}

__attribute__((noinline)) void solveLocked(
    int n, const std::vector<std::pair<int, int>>& preplaced,
    std::vector<std::vector<int>>& found) {
  const unsigned full = (n >= 32) ? ~0u : ((1u << n) - 1);
  const int nm1 = n - 1;
  unsigned usedRows = 0;
  unsigned usedCols = 0;
  uint64_t d1 = 0;
  uint64_t d2 = 0;
  int cols[32];

  for (std::size_t i = 0; i < preplaced.size(); ++i) {
    const int pr = preplaced[i].first;
    const int pc = preplaced[i].second;
    if (static_cast<unsigned>(pr) >= static_cast<unsigned>(n) ||
        static_cast<unsigned>(pc) >= static_cast<unsigned>(n)) {
      return;
    }
    const unsigned rb = 1u << pr;
    if (usedRows & rb) {
      if (cols[pr] == pc) continue;
      return;
    }
    const unsigned cb = 1u << pc;
    const uint64_t b1 = 1ULL << (nm1 - pr + pc);
    const uint64_t b2 = 1ULL << (pr + pc);
    if ((usedCols & cb) | ((d1 & b1) != 0) | ((d2 & b2) != 0)) return;
    usedRows |= rb;
    usedCols |= cb;
    d1 |= b1;
    d2 |= b2;
    cols[pr] = pc;
  }

  unsigned remRows = full ^ usedRows;
  if (!remRows) {
    found.reserve(1);
    found.emplace_back(static_cast<const int*>(cols), static_cast<const int*>(cols) + n);
    return;
  }

  const unsigned freeCols = full ^ usedCols;
  unsigned cm = 0;
  while (true) {
    bool changed = false;
    unsigned tmp = remRows;
    while (tmp) {
      const unsigned rb = tmp & (0u - tmp);
      tmp ^= rb;
      const int r = __builtin_ctz(rb);
      const unsigned av = freeCols & ~(cm | static_cast<unsigned>(d1 >> (nm1 - r)) | static_cast<unsigned>(d2 >> r));
      if (!av) return;
      if ((av & (av - 1)) == 0) {
        const int c = __builtin_ctz(av);
        cols[r] = c;
        cm |= av;
        d1 |= 1ULL << (nm1 - r + c);
        d2 |= 1ULL << (r + c);
        remRows ^= rb;
        changed = true;
      }
    }
    if (!changed || !remRows) break;
  }

  if (!remRows) {
    found.reserve(1);
    found.emplace_back(static_cast<const int*>(cols), static_cast<const int*>(cols) + n);
    return;
  }

  const unsigned allowedCols = freeCols & ~cm;
  const unsigned remNext = remRows & (remRows - 1);
  if (!remNext) {
    const int r = __builtin_ctz(remRows);
    unsigned av = allowedCols & ~(static_cast<unsigned>(d1 >> (nm1 - r)) | static_cast<unsigned>(d2 >> r));
    found.reserve(__builtin_popcount(av));
    while (av) {
      const unsigned b = av & (0u - av);
      av ^= b;
      cols[r] = __builtin_ctz(b);
      found.emplace_back(static_cast<const int*>(cols), static_cast<const int*>(cols) + n);
    }
    return;
  }

  if ((remNext & (remNext - 1)) == 0) {
    const int r0 = __builtin_ctz(remRows);
    const int r1 = __builtin_ctz(remNext);
    const unsigned av0 = allowedCols & ~(static_cast<unsigned>(d1 >> (nm1 - r0)) | static_cast<unsigned>(d2 >> r0));
    const unsigned av1 = allowedCols & ~(static_cast<unsigned>(d1 >> (nm1 - r1)) | static_cast<unsigned>(d2 >> r1));
    const unsigned b0 = allowedCols & (0u - allowedCols);
    const unsigned b1 = allowedCols ^ b0;
    const int sh = r1 - r0;
    const bool ok01 = (b0 & av0) && (b1 & av1 & ~((b0 << sh) | (b0 >> sh)));
    const bool ok10 = (b1 & av0) && (b0 & av1 & ~((b1 << sh) | (b1 >> sh)));
    const int cnt = static_cast<int>(ok01) + static_cast<int>(ok10);
    if (cnt) {
      found.reserve(cnt);
      const int c0 = __builtin_ctz(b0);
      const int c1 = __builtin_ctz(b1);
      if (ok01) {
        cols[r0] = c0;
        cols[r1] = c1;
        found.emplace_back(static_cast<const int*>(cols), static_cast<const int*>(cols) + n);
      }
      if (ok10) {
        cols[r0] = c1;
        cols[r1] = c0;
        found.emplace_back(static_cast<const int*>(cols), static_cast<const int*>(cols) + n);
      }
    }
    return;
  }

  runLockedSearch(n, remRows, allowedCols, d1, d2, cols, found);
}

}  // namespace

std::vector<std::vector<int>> solvePreplaced(int n, const std::vector<std::pair<int, int>>& preplaced) {
  std::vector<std::vector<int>> found;
  if (n <= 0) return found;
  if (preplaced.empty()) {
    solveEmpty(n, found);
    return found;
  }
  solveLocked(n, preplaced, found);
  return found;
}
