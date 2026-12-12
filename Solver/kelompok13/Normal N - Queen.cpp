#include <cstdint>
#include <utility>

#include "nqueens.h"

#if defined(__GNUC__) && !defined(__clang__)
#pragma GCC optimize("O3")
#endif

namespace {

inline unsigned expectedCount(int n) {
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
    case 15: return 2279184;
    case 16: return 14772512;
    default: return 0;
  }
}

template <int N>
__attribute__((noinline)) void emit8(
    std::vector<std::vector<int>>& out, const int* cols, const int* inv) {
  int img[6][N];
  constexpr int m = N - 1;
  for (int r = 0; r < N; ++r) {
    int c = cols[r];
    int iv = inv[r];
    int cr = cols[m - r];
    int ivr = inv[m - r];
    img[0][r] = m - c;
    img[1][r] = cr;
    img[2][r] = m - cr;
    img[3][r] = m - iv;
    img[4][r] = ivr;
    img[5][r] = m - ivr;
  }
  out.emplace_back(cols, cols + N);
  out.emplace_back(inv, inv + N);
  for (int k = 0; k < 6; ++k) {
    out.emplace_back(img[k], img[k] + N);
  }
}

template <int N>
__attribute__((noinline)) void leaf0(std::vector<std::vector<int>>& out, uint64_t path) {
  int cols[N], inv[N];
  constexpr int m = N - 1;
  for (int r = 0; r < N; ++r) {
    int c = static_cast<int>((path >> (r * 4)) & 15u);
    cols[r] = c;
    inv[c] = r;
  }

  if (cols[1] == inv[1]) {
    int cmp = 0;
    for (int r = 2; r < N; ++r) {
      if (inv[r] != cols[r]) {
        cmp = inv[r] < cols[r] ? -1 : 1;
        break;
      }
    }
    if (cmp < 0) return;
    if (cmp == 0) {
      int img[3][N];
      for (int r = 0; r < N; ++r) {
        int c = cols[r];
        int cr = cols[m - r];
        img[0][r] = m - c;
        img[1][r] = cr;
        img[2][r] = m - cr;
      }
      out.emplace_back(cols, cols + N);
      for (int k = 0; k < 3; ++k) out.emplace_back(img[k], img[k] + N);
      return;
    }
  }
  emit8<N>(out, cols, inv);
}

template <int N>
__attribute__((noinline)) void leafA(std::vector<std::vector<int>>& out, uint64_t path) {
  int cols[N], inv[N];
  constexpr int m = N - 1;
  for (int r = 0; r < N; ++r) {
    int c = static_cast<int>((path >> (r * 4)) & 15u);
    cols[r] = c;
    inv[c] = r;
  }
  int A = cols[0];
  int NMA = m - A;
  int lc = cols[m];

  if (__builtin_expect(
          lc != NMA && inv[0] != A && inv[0] != NMA && inv[m] != A && inv[m] != NMA, 1)) {
    emit8<N>(out, cols, inv);
    return;
  }

  unsigned dup = 0;
  if (lc == NMA) {
    int cmp = 0;
    for (int r = 1; r < N; ++r) {
      int v = m - cols[m - r];
      if (v != cols[r]) { cmp = v < cols[r] ? -1 : 1; break; }
    }
    if (cmp < 0) return;
    if (cmp == 0) dup |= 1u << 3;
  }
  if (inv[0] == A) {
    int cmp = 0;
    for (int r = 1; r < N; ++r) {
      if (inv[r] != cols[r]) { cmp = inv[r] < cols[r] ? -1 : 1; break; }
    }
    if (cmp < 0) return;
    if (cmp == 0) dup |= 1u << 4;
  }
  if (inv[0] == NMA) {
    int cmp = 0;
    for (int r = 1; r < N; ++r) {
      int v = m - inv[r];
      if (v != cols[r]) { cmp = v < cols[r] ? -1 : 1; break; }
    }
    if (cmp < 0) return;
    if (cmp == 0) dup |= 1u << 5;
  }
  if (inv[m] == A) {
    int cmp = 0;
    for (int r = 1; r < N; ++r) {
      int v = inv[m - r];
      if (v != cols[r]) { cmp = v < cols[r] ? -1 : 1; break; }
    }
    if (cmp < 0) return;
    if (cmp == 0) dup |= 1u << 6;
  }
  if (inv[m] == NMA) {
    int cmp = 0;
    for (int r = 1; r < N; ++r) {
      int v = m - inv[m - r];
      if (v != cols[r]) { cmp = v < cols[r] ? -1 : 1; break; }
    }
    if (cmp < 0) return;
    if (cmp == 0) dup |= 1u << 7;
  }

  if (dup == 0) {
    emit8<N>(out, cols, inv);
    return;
  }

  int img[8][N];
  for (int r = 0; r < N; ++r) {
    int c = cols[r];
    int iv = inv[r];
    int cr = cols[m - r];
    int ivr = inv[m - r];
    img[0][r] = c;
    img[1][r] = m - c;
    img[2][r] = cr;
    img[3][r] = m - cr;
    img[4][r] = iv;
    img[5][r] = m - iv;
    img[6][r] = ivr;
    img[7][r] = m - ivr;
  }
  out.emplace_back(img[0], img[0] + N);
  for (int k = 1; k < 8; ++k) {
    if (dup & (1u << k)) continue;
    bool seen = false;
    for (int j = 1; j < k; ++j) {
      if (dup & (1u << j)) continue;
      bool same = true;
      for (int r = 0; r < N; ++r) {
        if (img[k][r] != img[j][r]) { same = false; break; }
      }
      if (same) { seen = true; break; }
    }
    if (!seen) out.emplace_back(img[k], img[k] + N);
  }
}

template <int N, int Row>
__attribute__((noinline)) void dfs0_n4(
    std::vector<std::vector<int>>& out, unsigned cm, unsigned l, unsigned r, int c1, uint64_t path) {
  constexpr unsigned full = (1u << N) - 1;
  unsigned avail = full & ~(cm | l | r);
  if (Row < c1) avail &= ~2u;
  while (avail) {
    unsigned b = avail & (0u - avail);
    avail ^= b;
    unsigned ncm = cm | b;
    unsigned nl = (l | b) << 1;
    unsigned nr = (r | b) >> 1;
    unsigned av1 = full & ~(ncm | nl | nr);
    if (Row + 1 < c1) av1 &= ~2u;
    unsigned f2 = (Row + 2 < c1) ? 2u : 0u;
    unsigned av2 = full & ~(ncm | (nl << 1) | (nr >> 1) | f2);
    unsigned av3 = full & ~(ncm | (nl << 2) | (nr >> 2));
    if ((av1 == 0) | (av2 == 0) | (av3 == 0) | ((av1 | av2 | av3) != (full ^ ncm))) continue;

    uint64_t p1 = path | (static_cast<uint64_t>(__builtin_ctz(b)) << (Row * 4));
    while (av1) {
      unsigned b1 = av1 & (0u - av1);
      av1 ^= b1;
      unsigned ncm2 = ncm | b1;
      unsigned nl2 = (nl | b1) << 1;
      unsigned nr2 = (nr | b1) >> 1;
      unsigned rem2 = full ^ ncm2;
      unsigned x0 = rem2 & (0u - rem2);
      unsigned x1 = rem2 ^ x0;
      unsigned att = nl2 | nr2 | f2;
      if ((x0 & ~att) && (x1 & ~(((nl2 | x0) << 1) | ((nr2 | x0) >> 1)))) {
        uint64_t p2 = p1 | (static_cast<uint64_t>(__builtin_ctz(b1)) << ((Row + 1) * 4))
                         | (static_cast<uint64_t>(__builtin_ctz(x0)) << ((Row + 2) * 4))
                         | (static_cast<uint64_t>(__builtin_ctz(x1)) << ((Row + 3) * 4));
        leaf0<N>(out, p2);
      }
      if ((x1 & ~att) && (x0 & ~(((nl2 | x1) << 1) | ((nr2 | x1) >> 1)))) {
        uint64_t p2 = p1 | (static_cast<uint64_t>(__builtin_ctz(b1)) << ((Row + 1) * 4))
                         | (static_cast<uint64_t>(__builtin_ctz(x1)) << ((Row + 2) * 4))
                         | (static_cast<uint64_t>(__builtin_ctz(x0)) << ((Row + 3) * 4));
        leaf0<N>(out, p2);
      }
    }
  }
}

template <int N, int Row>
__attribute__((noinline)) void dfs0(
    std::vector<std::vector<int>>& out, unsigned cm, unsigned l, unsigned r, int c1, uint64_t path) {
  constexpr unsigned full = (1u << N) - 1;
  if constexpr (Row == N - 4) {
    dfs0_n4<N, Row>(out, cm, l, r, c1, path);
  } else if constexpr (Row == N - 3) {
    unsigned avail = full & ~(cm | l | r);
    if (Row < c1) avail &= ~2u;
    unsigned f2 = (Row + 1 < c1) ? 2u : 0u;
    while (avail) {
      unsigned b = avail & (0u - avail);
      avail ^= b;
      unsigned ncm = cm | b;
      unsigned nl = (l | b) << 1;
      unsigned nr = (r | b) >> 1;
      unsigned rem2 = full ^ ncm;
      unsigned b0 = rem2 & (0u - rem2);
      unsigned b1 = rem2 ^ b0;
      unsigned att = nl | nr | f2;
      if ((b0 & ~att) && (b1 & ~(((nl | b0) << 1) | ((nr | b0) >> 1)))) {
        uint64_t p = path | (static_cast<uint64_t>(__builtin_ctz(b)) << (Row * 4))
                          | (static_cast<uint64_t>(__builtin_ctz(b0)) << ((Row + 1) * 4))
                          | (static_cast<uint64_t>(__builtin_ctz(b1)) << ((Row + 2) * 4));
        leaf0<N>(out, p);
      }
      if ((b1 & ~att) && (b0 & ~(((nl | b1) << 1) | ((nr | b1) >> 1)))) {
        uint64_t p = path | (static_cast<uint64_t>(__builtin_ctz(b)) << (Row * 4))
                          | (static_cast<uint64_t>(__builtin_ctz(b1)) << ((Row + 1) * 4))
                          | (static_cast<uint64_t>(__builtin_ctz(b0)) << ((Row + 2) * 4));
        leaf0<N>(out, p);
      }
    }
  } else if constexpr (Row == N - 2) {
    unsigned rem2 = full ^ cm;
    unsigned b0 = rem2 & (0u - rem2);
    unsigned b1 = rem2 ^ b0;
    unsigned att = l | r | ((Row < c1) ? 2u : 0u);
    if ((b0 & ~att) && (b1 & ~(((l | b0) << 1) | ((r | b0) >> 1)))) {
      uint64_t p = path | (static_cast<uint64_t>(__builtin_ctz(b0)) << (Row * 4))
                        | (static_cast<uint64_t>(__builtin_ctz(b1)) << ((Row + 1) * 4));
      leaf0<N>(out, p);
    }
    if ((b1 & ~att) && (b0 & ~(((l | b1) << 1) | ((r | b1) >> 1)))) {
      uint64_t p = path | (static_cast<uint64_t>(__builtin_ctz(b1)) << (Row * 4))
                        | (static_cast<uint64_t>(__builtin_ctz(b0)) << ((Row + 1) * 4));
      leaf0<N>(out, p);
    }
  } else if constexpr (Row < N - 4 && ((N - 4 - Row) & 1) == 0) {
    unsigned av0 = full & ~(cm | l | r);
    if (Row < c1) av0 &= ~2u;
    while (av0) {
      unsigned b0 = av0 & (0u - av0);
      av0 ^= b0;
      unsigned cm1 = cm | b0;
      unsigned l1 = (l | b0) << 1;
      unsigned r1 = (r | b0) >> 1;
      unsigned av1 = full & ~(cm1 | l1 | r1);
      if (Row + 1 < c1) av1 &= ~2u;
      if (!av1) continue;
      uint64_t p1 = path | (static_cast<uint64_t>(__builtin_ctz(b0)) << (Row * 4));
      while (av1) {
        unsigned b1 = av1 & (0u - av1);
        av1 ^= b1;
        unsigned ncm = cm1 | b1;
        unsigned nl = (l1 | b1) << 1;
        unsigned nr = (r1 | b1) >> 1;
        if constexpr (Row + 1 == N - 5) {
          unsigned h1 = full & ~(ncm | nl | nr);
          if (Row + 2 < c1) h1 &= ~2u;
          unsigned h2 = full & ~(ncm | (nl << 1) | (nr >> 1));
          if (Row + 3 < c1) h2 &= ~2u;
          unsigned h3 = full & ~(ncm | (nl << 2) | (nr >> 2));
          if (Row + 4 < c1) h3 &= ~2u;
          unsigned h4 = full & ~(ncm | (nl << 3) | (nr >> 3));
          if ((h1 == 0) | (h2 == 0) | (h3 == 0) | (h4 == 0) | ((h1 | h2 | h3 | h4) != (full ^ ncm))) continue;
        }
        dfs0<N, Row + 2>(out, ncm, nl, nr, c1,
                         p1 | (static_cast<uint64_t>(__builtin_ctz(b1)) << ((Row + 1) * 4)));
      }
    }
  } else {
    unsigned avail = full & ~(cm | l | r);
    if (Row < c1) avail &= ~2u;
    while (avail) {
      unsigned b = avail & (0u - avail);
      avail ^= b;
      dfs0<N, Row + 1>(out, cm | b, (l | b) << 1, (r | b) >> 1, c1,
                       path | (static_cast<uint64_t>(__builtin_ctz(b)) << (Row * 4)));
    }
  }
}

template <int N, int A, int Row>
__attribute__((noinline)) void dfsA_n4(
    std::vector<std::vector<int>>& out, unsigned cm, unsigned l, unsigned r, uint64_t path) {
  constexpr unsigned full = (1u << N) - 1;
  constexpr unsigned edges = 1u | (1u << (N - 1));
  constexpr unsigned innerMask = ((1u << (N - A)) - 1) & ~((1u << (A + 1)) - 1);
  constexpr int NMA = N - 1 - A;

  unsigned avail = full & ~(cm | l | r);
  if constexpr (Row < A) avail &= ~edges;
  else if constexpr (Row == NMA) {
    unsigned miss = edges & ~cm;
    if (miss) { if (miss == edges) return; avail &= miss; }
  }
  while (avail) {
    unsigned b = avail & (0u - avail);
    avail ^= b;
    unsigned ncm = cm | b;
    unsigned nl = (l | b) << 1;
    unsigned nr = (r | b) >> 1;
    constexpr int R1 = Row + 1;
    constexpr int R2 = Row + 2;
    constexpr unsigned m1 = (R1 < A || R1 > NMA) ? (full & ~edges) : full;
    constexpr unsigned m2 = (R2 < A || R2 > NMA) ? (full & ~edges) : full;
    unsigned av1 = m1 & ~(ncm | nl | nr);
    if constexpr (R1 == NMA) {
      unsigned missE = edges & ~ncm;
      if (missE) { if (missE == edges) continue; av1 &= missE; }
    }
    unsigned av2 = m2 & ~(ncm | (nl << 1) | (nr >> 1));
    unsigned av3 = innerMask & ~(ncm | (nl << 2) | (nr >> 2));
    if ((av1 == 0) | (av2 == 0) | (av3 == 0) | ((av1 | av2 | av3) != (full ^ ncm))) continue;

    uint64_t p1 = path | (static_cast<uint64_t>(__builtin_ctz(b)) << (Row * 4));
    while (av1) {
      unsigned b1 = av1 & (0u - av1);
      av1 ^= b1;
      unsigned ncm2 = ncm | b1;
      unsigned nl2 = (nl | b1) << 1;
      unsigned nr2 = (nr | b1) >> 1;
      unsigned rem2 = full ^ ncm2;
      unsigned x0 = rem2 & (0u - rem2);
      unsigned x1 = rem2 ^ x0;
      unsigned att = nl2 | nr2 | (full ^ m2);
      if ((x0 & ~att) && (innerMask & x1 & ~(((nl2 | x0) << 1) | ((nr2 | x0) >> 1)))) {
        uint64_t p2 = p1 | (static_cast<uint64_t>(__builtin_ctz(b1)) << (R1 * 4))
                         | (static_cast<uint64_t>(__builtin_ctz(x0)) << (R2 * 4))
                         | (static_cast<uint64_t>(__builtin_ctz(x1)) << ((R2 + 1) * 4));
        leafA<N>(out, p2);
      }
      if ((x1 & ~att) && (innerMask & x0 & ~(((nl2 | x1) << 1) | ((nr2 | x1) >> 1)))) {
        uint64_t p2 = p1 | (static_cast<uint64_t>(__builtin_ctz(b1)) << (R1 * 4))
                         | (static_cast<uint64_t>(__builtin_ctz(x1)) << (R2 * 4))
                         | (static_cast<uint64_t>(__builtin_ctz(x0)) << ((R2 + 1) * 4));
        leafA<N>(out, p2);
      }
    }
  }
}

template <int N, int A, int Row>
__attribute__((noinline)) void dfsA(
    std::vector<std::vector<int>>& out, unsigned cm, unsigned l, unsigned r, uint64_t path) {
  constexpr unsigned full = (1u << N) - 1;
  constexpr unsigned edges = 1u | (1u << (N - 1));
  constexpr unsigned innerMask = ((1u << (N - A)) - 1) & ~((1u << (A + 1)) - 1);
  constexpr unsigned outerMask = full ^ innerMask;
  constexpr int NMA = N - 1 - A;

  if constexpr (Row == N - 4) {
    dfsA_n4<N, A, Row>(out, cm, l, r, path);
  } else if constexpr (Row == N - 3) {
    unsigned avail = full & ~(cm | l | r);
    if constexpr (Row < A) avail &= ~edges;
    else if constexpr (Row == NMA) {
      unsigned miss = edges & ~cm;
      if (miss) { if (miss == edges) return; avail &= miss; }
    }
    constexpr unsigned m2 = (Row + 1 < A || Row + 1 > NMA) ? (full & ~edges) : full;
    while (avail) {
      unsigned b = avail & (0u - avail);
      avail ^= b;
      unsigned ncm = cm | b;
      unsigned nl = (l | b) << 1;
      unsigned nr = (r | b) >> 1;
      unsigned rem2 = full ^ ncm;
      unsigned b0 = rem2 & (0u - rem2);
      unsigned b1 = rem2 ^ b0;
      unsigned att = nl | nr | (full ^ m2);
      if ((b0 & ~att) && (innerMask & b1 & ~(((nl | b0) << 1) | ((nr | b0) >> 1)))) {
        uint64_t p = path | (static_cast<uint64_t>(__builtin_ctz(b)) << (Row * 4))
                          | (static_cast<uint64_t>(__builtin_ctz(b0)) << ((Row + 1) * 4))
                          | (static_cast<uint64_t>(__builtin_ctz(b1)) << ((Row + 2) * 4));
        leafA<N>(out, p);
      }
      if ((b1 & ~att) && (innerMask & b0 & ~(((nl | b1) << 1) | ((nr | b1) >> 1)))) {
        uint64_t p = path | (static_cast<uint64_t>(__builtin_ctz(b)) << (Row * 4))
                          | (static_cast<uint64_t>(__builtin_ctz(b1)) << ((Row + 1) * 4))
                          | (static_cast<uint64_t>(__builtin_ctz(b0)) << ((Row + 2) * 4));
        leafA<N>(out, p);
      }
    }
  } else if constexpr (Row == N - 2) {
    unsigned miss = outerMask & ~cm;
    if (miss & (miss - 1)) return;
    unsigned rem2 = full ^ cm;
    unsigned b0 = rem2 & (0u - rem2);
    unsigned b1 = rem2 ^ b0;
    unsigned att = l | r;
    if ((b0 & ~att) && (innerMask & b1 & ~(((l | b0) << 1) | ((r | b0) >> 1)))) {
      uint64_t p = path | (static_cast<uint64_t>(__builtin_ctz(b0)) << (Row * 4))
                        | (static_cast<uint64_t>(__builtin_ctz(b1)) << ((Row + 1) * 4));
      leafA<N>(out, p);
    }
    if ((b1 & ~att) && (innerMask & b0 & ~(((l | b1) << 1) | ((r | b1) >> 1)))) {
      uint64_t p = path | (static_cast<uint64_t>(__builtin_ctz(b1)) << (Row * 4))
                        | (static_cast<uint64_t>(__builtin_ctz(b0)) << ((Row + 1) * 4));
      leafA<N>(out, p);
    }
  } else if constexpr (Row < N - 4 && ((N - 4 - Row) & 1) == 0) {
    unsigned av0 = full & ~(cm | l | r);
    if constexpr (Row < A) av0 &= ~edges;
    else if constexpr (Row == NMA) {
      unsigned miss = edges & ~cm;
      if (miss) { if (miss == edges) return; av0 &= miss; }
    }
    while (av0) {
      unsigned b0 = av0 & (0u - av0);
      av0 ^= b0;
      unsigned cm1 = cm | b0;
      unsigned l1 = (l | b0) << 1;
      unsigned r1 = (r | b0) >> 1;
      unsigned av1 = full & ~(cm1 | l1 | r1);
      if constexpr (Row + 1 < A) av1 &= ~edges;
      else if constexpr (Row + 1 == NMA) {
        unsigned miss = edges & ~cm1;
        if (miss) { if (miss == edges) continue; av1 &= miss; }
      }
      if (!av1) continue;
      uint64_t p1 = path | (static_cast<uint64_t>(__builtin_ctz(b0)) << (Row * 4));
      while (av1) {
        unsigned b1 = av1 & (0u - av1);
        av1 ^= b1;
        unsigned ncm = cm1 | b1;
        unsigned nl = (l1 | b1) << 1;
        unsigned nr = (r1 | b1) >> 1;
        if constexpr (Row + 1 == N - 5) {
          constexpr int R1 = Row + 2, R2 = Row + 3, R3 = Row + 4;
          constexpr unsigned m1 = (R1 < A || R1 > NMA) ? (full & ~edges) : full;
          constexpr unsigned m2 = (R2 < A || R2 > NMA) ? (full & ~edges) : full;
          constexpr unsigned m3 = (R3 < A || R3 > NMA) ? (full & ~edges) : full;
          unsigned h1 = m1 & ~(ncm | nl | nr);
          unsigned h2 = m2 & ~(ncm | (nl << 1) | (nr >> 1));
          unsigned h3 = m3 & ~(ncm | (nl << 2) | (nr >> 2));
          unsigned h4 = innerMask & ~(ncm | (nl << 3) | (nr >> 3));
          if ((h1 == 0) | (h2 == 0) | (h3 == 0) | (h4 == 0) | ((h1 | h2 | h3 | h4) != (full ^ ncm))) continue;
        }
        dfsA<N, A, Row + 2>(out, ncm, nl, nr,
                            p1 | (static_cast<uint64_t>(__builtin_ctz(b1)) << ((Row + 1) * 4)));
      }
    }
  } else {
    unsigned avail = full & ~(cm | l | r);
    if constexpr (Row < A) avail &= ~edges;
    else if constexpr (Row == NMA) {
      unsigned miss = edges & ~cm;
      if (miss) { if (miss == edges) return; avail &= miss; }
    }
    while (avail) {
      unsigned b = avail & (0u - avail);
      avail ^= b;
      dfsA<N, A, Row + 1>(out, cm | b, (l | b) << 1, (r | b) >> 1,
                          path | (static_cast<uint64_t>(__builtin_ctz(b)) << (Row * 4)));
    }
  }
}

template <int N, int A>
void runA_loop(std::vector<std::vector<int>>& out) {
  if constexpr (A <= N / 2 - 1) {
    constexpr unsigned b = 1u << A;
    if constexpr (N >= 6 && ((N - 5) & 1) != 0) {
      constexpr unsigned full = (1u << N) - 1;
      constexpr unsigned edges = 1u | (1u << (N - 1));
      unsigned avail = full & ~(b | (b << 1) | (b >> 1));
      if constexpr (1 < A) avail &= ~edges;
      while (avail) {
        unsigned b1 = avail & (0u - avail);
        avail ^= b1;
        dfsA<N, A, 2>(out, b | b1, ((b << 1) | b1) << 1, ((b >> 1) | b1) >> 1,
                      static_cast<uint64_t>(A) | (static_cast<uint64_t>(__builtin_ctz(b1)) << 4));
      }
    } else {
      dfsA<N, A, 1>(out, b, b << 1, b >> 1, static_cast<uint64_t>(A));
    }
    runA_loop<N, A + 1>(out);
  }
}

template <int N>
void runN(std::vector<std::vector<int>>& out) {
  constexpr unsigned full = (1u << N) - 1;
  {
    unsigned avail1 = full & ~3u;
    while (avail1) {
      unsigned b1 = avail1 & (0u - avail1);
      avail1 ^= b1;
      int c1 = __builtin_ctz(b1);
      dfs0<N, 2>(out, 1u | b1, (1u << 2) | (b1 << 1), b1 >> 1, c1,
                 static_cast<uint64_t>(c1) << 4);
    }
  }
  runA_loop<N, 1>(out);
}

struct DynSearch {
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

  void leafDyn(bool isZero) {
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
    out->emplace_back(img[0], img[0] + n);
    for (int k = 1; k < 8; ++k) {
      if (dup[k]) continue;
      for (int j = 1; j < k; ++j) {
        if (dup[j]) continue;
        bool same = true;
        for (int r = 0; r < n; ++r) {
          if (img[k][r] != img[j][r]) { same = false; break; }
        }
        if (same) { dup[k] = true; break; }
      }
      if (!dup[k]) out->emplace_back(img[k], img[k] + n);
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
        leafDyn(true);
      }
      if ((b1 & ~att) && (b0 & ~(((l | b1) << 1) | ((r | b1) >> 1)))) {
        cols[row] = __builtin_ctz(b1);
        cols[row + 1] = __builtin_ctz(b0);
        leafDyn(true);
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
        leafDyn(false);
      }
      if ((b1 & ~att) && (innerMask & b0 & ~(((l | b1) << 1) | ((r | b1) >> 1)))) {
        cols[row] = __builtin_ctz(b1);
        cols[row + 1] = __builtin_ctz(b0);
        leafDyn(false);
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

  void run() {
    cols[0] = 0;
    unsigned avail1 = full & ~3u;
    while (avail1) {
      unsigned b1 = avail1 & (0u - avail1);
      avail1 ^= b1;
      c1 = __builtin_ctz(b1);
      cols[1] = c1;
      dfs0(2, 1u | b1, (1u << 2) | (b1 << 1), b1 >> 1);
    }
    const int maxA = n / 2 - 1;
    for (int aa = 1; aa <= maxA; ++aa) {
      a = aa;
      nma = n - 1 - aa;
      innerMask = ((1u << (n - aa)) - 1) & ~((1u << (aa + 1)) - 1);
      outerMask = full ^ innerMask;
      unsigned b = 1u << aa;
      cols[0] = aa;
      dfsA(1, b, b << 1, b >> 1);
    }
  }
};

}  // namespace

std::vector<std::vector<int>> solveNQueens(int n) {
  std::vector<std::vector<int>> found;
  if (n <= 0) return found;
  if (n == 1) {
    found.emplace_back(1, 0);
    return found;
  }
  if (n == 2 || n == 3) return found;

  found.reserve(expectedCount(n));

  switch (n) {
    case 4: runN<4>(found); break;
    case 5: runN<5>(found); break;
    case 6: runN<6>(found); break;
    case 7: runN<7>(found); break;
    case 8: runN<8>(found); break;
    case 9: runN<9>(found); break;
    case 10: runN<10>(found); break;
    case 11: runN<11>(found); break;
    case 12: runN<12>(found); break;
    default: {
      DynSearch s;
      s.n = n;
      s.full = (n >= 32) ? ~0u : ((1u << n) - 1);
      s.edges = 1u | (1u << (n - 1));
      s.out = &found;
      s.run();
      break;
    }
  }
  return found;
}