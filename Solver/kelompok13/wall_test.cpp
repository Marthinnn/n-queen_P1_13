#include <vector>
#include <string>
#include <utility>
#include <cstdint>
#include <algorithm>
#include "nqueens.h"

using namespace std;

struct BitBoard256 {
    uint64_t b[4] = {0, 0, 0, 0};

    void set(int idx) {
        b[idx >> 6] |= (1ULL << (idx & 63));
    }

    bool test(int idx) const {
        return (b[idx >> 6] >> (idx & 63)) & 1ULL;
    }

    void mergeWith(const BitBoard256& other) {
        b[0] |= other.b[0];
        b[1] |= other.b[1];
        b[2] |= other.b[2];
        b[3] |= other.b[3];
    }
};

struct WalledSolver {
    int n;
    vector<BitBoard256> attackMask;
    vector<vector<int>> segments;
    int bestCount = 0;
    vector<vector<pair<int, int>>> bestBoards;
    vector<pair<int, int>> currentQueens;

    void dfs(int segIdx, const BitBoard256& blocked) {
        int remainingSegs = (int)segments.size() - segIdx;
        if ((int)currentQueens.size() + remainingSegs < bestCount) {
            return;
        }

        if (segIdx == (int)segments.size()) {
            int cnt = (int)currentQueens.size();
            if (cnt > bestCount) {
                bestCount = cnt;
                bestBoards.clear();
                bestBoards.push_back(currentQueens);
            } else if (cnt == bestCount && cnt > 0) {
                bestBoards.push_back(currentQueens);
            }
            return;
        }

        for (int cell : segments[segIdx]) {
            if (!blocked.test(cell)) {
                BitBoard256 nextBlocked = blocked;
                nextBlocked.set(cell);
                nextBlocked.mergeWith(attackMask[cell]);

                currentQueens.push_back({cell / n, cell % n});
                dfs(segIdx + 1, nextBlocked);
                currentQueens.pop_back();
            }
        }

        if ((int)currentQueens.size() + (remainingSegs - 1) >= bestCount) {
            dfs(segIdx + 1, blocked);
        }
    }
};

vector<vector<pair<int, int>>> solveWalled(int n, const vector<string>& grid) {
    WalledSolver solver;
    solver.n = n;
    int totalCells = n * n;
    solver.attackMask.assign(totalCells, BitBoard256{});

    const int dr[8] = {-1, -1, -1, 0, 0, 1, 1, 1};
    const int dc[8] = {-1, 0, 1, -1, 1, -1, 0, 1};

    for (int r = 0; r < n; ++r) {
        for (int c = 0; c < n; ++c) {
            if (grid[r][c] != '.') continue;
            int u = r * n + c;
            for (int d = 0; d < 8; ++d) {
                int nr = r + dr[d], nc = c + dc[d];
                while (nr >= 0 && nr < n && nc >= 0 && nc < n && grid[nr][nc] == '.') {
                    solver.attackMask[u].set(nr * n + nc);
                    nr += dr[d];
                    nc += dc[d];
                }
            }
        }
    }

    for (int r = 0; r < n; ++r) {
        vector<int> seg;
        for (int c = 0; c < n; ++c) {
            if (grid[r][c] != '.') {
                if (!seg.empty()) {
                    solver.segments.push_back(seg);
                    seg.clear();
                }
            } else {
                seg.push_back(r * n + c);
            }
        }
        if (!seg.empty()) {
            solver.segments.push_back(seg);
        }
    }

    if (solver.segments.empty()) {
        return {{}};
    }

    sort(solver.segments.begin(), solver.segments.end(),
         [](const vector<int>& a, const vector<int>& b) {
             return a.size() < b.size();
         });

    solver.currentQueens.reserve(solver.segments.size());
    solver.dfs(0, BitBoard256{});

    if (solver.bestCount == 0) {
        return {{}};
    }
    return solver.bestBoards;
}