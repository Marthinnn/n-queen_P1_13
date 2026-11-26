#include <utility>

#include "nqueens.h"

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
    default: return 0;
  }
}

struct Search {
  int n;
  unsigned full;
  unsigned rowMask[32];  
  int cols[32];
  std::vector<std::vector<int>>* out;

  void leaf() {
    int img[8][32];
    int inv[32];
    for (int r = 0; r < n; ++r) inv[cols[r]] = r;
    for (int r = 0; r < n; ++r) {
      img[0][r] = cols[r];
      img[1][r] = n - 1 - cols[r];
      img[2][r] = cols[n - 1 - r];
      img[3][r] = n - 1 - cols[n - 1 - r];
      img[4][r] = inv[r];
      img[5][r] = n - 1 - inv[r];
      img[6][r] = inv[n - 1 - r];
      img[7][r] = n - 1 - inv[n - 1 - r];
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
    out->push_back(std::vector<int>(img[0], img[0] + n));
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
      if (!dup[k]) out->push_back(std::vector<int>(img[k], img[k] + n));
    }
  }

  void dfs(int row, unsigned cm, unsigned l, unsigned r) {
    unsigned avail = rowMask[row] & ~(cm | l | r);
    if (row == n - 1) {  
      if (avail) {
        cols[row] = __builtin_ctz(avail);
        leaf();
      }
      return;
    }
    while (avail) {
      unsigned b = avail & (0u - avail);
      avail ^= b;
      cols[row] = __builtin_ctz(b);
      dfs(row + 1, cm | b, (l | b) << 1, (r | b) >> 1);
    }
  }
};

} 

std::vector<std::vector<int>> solveNQueens(int n) {
  std::vector<std::vector<int>> found;
  if (n <= 0) return found;
  if (n == 1) {
    found.push_back(std::vector<int>(1, 0));
    return found;
  }

  Search s;
  s.n = n;
  s.full = (1u << n) - 1;
  s.out = &found;
  found.reserve(expectedCount(n));

  const unsigned edges = 1u | (1u << (n - 1));
  for (int a = 0; a <= (n - 1) / 2; ++a) {  
    for (int r = 0; r < n; ++r) {
      s.rowMask[r] = s.full;
      if (a > 0 && (r < a || r > n - 1 - a)) s.rowMask[r] &= ~edges;  
    }
    if (a > 0) s.rowMask[n - 1] &= ((1u << (n - a)) - 1) & ~((1u << a) - 1); 
    unsigned b = 1u << a;
    s.cols[0] = a;
    s.dfs(1, b, b << 1, b >> 1);
  }
  return found;
}
