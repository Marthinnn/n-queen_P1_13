// Normal case: bitmask backtracking + left-right mirror symmetry + exact-size result allocation.
//
// Speed : only the solutions whose row-0 queen is in the left half are searched; each one is mirrored
//         (col -> n-1-col) to get its twin. That halves the search. For odd n the middle column of row 0
//         maps onto itself, so it is searched in full and not mirrored.
// Memory: the returned solutions are the bulk of the heap, so the outer vector is reserved to the exact
//         known count (no regrowth copies) and each inner vector is built with exactly n ints.
#include <utility>

#include "nqueens.h"

namespace {

// Number of solutions for n = 0..14 (OEIS A000170). Only used to reserve the right size.
const unsigned KNOWN[] = {1, 1, 0, 0, 2, 10, 4, 40, 92, 352, 724, 2680, 14200, 73712, 365596};

int N;
unsigned FULL;
int cols[32];
std::vector<std::vector<int>>* out;

inline void emit(bool mirror) {
  std::vector<int> a(cols, cols + N);
  if (mirror) {
    std::vector<int> b(N);
    for (int i = 0; i < N; ++i) b[i] = N - 1 - cols[i];
    out->push_back(std::move(b));
  }
  out->push_back(std::move(a));
}

// cm = used columns, l / r = diagonals shifted to the current row.
void dfs(int row, unsigned cm, unsigned l, unsigned r, bool mirror) {
  unsigned avail = FULL & ~(cm | l | r);
  if (row == N - 1) {  // only one column is left in the last row, so avail has at most one bit
    if (avail) {
      cols[row] = __builtin_ctz(avail);
      emit(mirror);
    }
    return;
  }
  while (avail) {
    unsigned b = avail & (0u - avail);
    avail ^= b;
    cols[row] = __builtin_ctz(b);
    dfs(row + 1, cm | b, (l | b) << 1, (r | b) >> 1, mirror);
  }
}

}  // namespace

std::vector<std::vector<int>> solveNQueens(int n) {
  std::vector<std::vector<int>> found;
  if (n <= 0) return found;
  if (n == 1) {
    found.push_back(std::vector<int>(1, 0));
    return found;
  }

  N = n;
  FULL = (1u << n) - 1;
  out = &found;
  if (n < static_cast<int>(sizeof(KNOWN) / sizeof(KNOWN[0]))) found.reserve(KNOWN[n]);

  const int half = n / 2;
  for (int c = 0; c < half; ++c) {  // left half of row 0, each result is mirrored
    unsigned b = 1u << c;
    cols[0] = c;
    dfs(1, b, b << 1, b >> 1, true);
  }
  if (n & 1) {  // middle column of row 0 for odd n: its own mirror image, so no mirroring
    unsigned b = 1u << half;
    cols[0] = half;
    dfs(1, b, b << 1, b >> 1, false);
  }
  return found;
}
