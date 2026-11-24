// Solver N-Queens Holes: backtracking per baris + bitmask.
//
// Aturan masalah (sama seperti contoh brute force):
//   - Ratu tidak boleh berdiri di lubang 'H'.
//   - Serangan MENEMBUS lubang, jadi lubang tidak memutus baris/kolom/diagonal.
//   - Harus ada N ratu di papan N x N, jadi tepat satu ratu per baris dan per kolom.
//
// Ide:
//   Ratu ditaruh baris demi baris. Untuk baris r, kita hitung SEKALIGUS (dengan operasi bit)
//   semua kolom yang aman. Cabang yang pasti gagal langsung dipangkas, tidak seperti
//   brute force yang mencoba semua n! permutasi.
//
//   Tiga mask menyimpan kolom yang sudah "diserang" oleh ratu di baris-baris atas:
//     cols : kolom yang sudah dipakai
//     d1   : diagonal yang menurun ke kanan  (bergeser 1 bit ke kiri tiap turun 1 baris)
//     d2   : diagonal yang menurun ke kiri   (bergeser 1 bit ke kanan tiap turun 1 baris)
//   Satu mask tambahan, hole[r], menandai kolom yang berupa lubang di baris r.
//   Karena serangan menembus lubang, lubang cukup di-OR ke daftar larangan; mask diagonal
//   tidak perlu diubah sama sekali.
//
// Kompleksitas:
//   Waktu  : jauh di bawah O(n!) karena pemangkasan; cek konflik O(1) per kandidat (operasi bit).
//   Memori : O(n) untuk rekursi + ruang untuk menyimpan solusi yang ditemukan.
//
// Batasan: n <= 64 (satu mask = satu unsigned long long). Untuk n > 64 backtracking juga
// sudah tidak praktis untuk menghitung semua solusi.
#include <cstdint>
#include <string>
#include <vector>

#include "nqueens.h"

namespace {

typedef unsigned long long u64;

struct Solver {
  int n;                                 // ukuran papan
  u64 full;                              // n bit bernilai 1: semua kolom yang ada di papan
  std::vector<u64> hole;                 // hole[r] = mask kolom yang berupa lubang di baris r
  std::vector<int> cur;                  // cur[r] = kolom ratu di baris r (solusi sementara)
  std::vector<std::vector<int>>* out;    // tempat menyimpan semua solusi

  // r    : baris yang sedang diisi
  // cols : kolom yang sudah dipakai ratu di atas
  // d1,d2: kolom yang diserang secara diagonal pada baris r (sudah digeser sesuai baris)
  void dfs(int r, u64 cols, u64 d1, u64 d2) {
    if (r == n) {  // semua baris terisi tanpa konflik: ini solusi
      out->push_back(cur);
      NQ_SNAPSHOT(nq::queensOf(cur), "solution " + std::to_string(out->size()));
      return;
    }

    // Kolom yang boleh dipakai di baris r = bukan kolom terpakai, bukan diserang diagonal,
    // dan bukan lubang. "& full" membuang bit di luar papan akibat operasi NOT.
    u64 avail = ~(cols | d1 | d2 | hole[r]) & full;

    // Jika avail == 0 loop tidak jalan dan fungsi kembali: inilah pemangkasan (backtrack).
    while (avail) {
      u64 p = avail & (~avail + 1);  // ambil bit terendah (kolom paling kiri yang tersedia)
      avail ^= p;                    // hapus bit itu agar iterasi berikutnya ke bit berikutnya
      cur[r] = __builtin_ctzll(p);   // indeks bit = nomor kolom

      // Turun ke baris r+1:
      //  - kolom p ditambahkan ke cols
      //  - diagonal bergeser: d1 ke kiri, d2 ke kanan (d1 dipotong dengan full agar tetap di papan)
      dfs(r + 1, cols | p, ((d1 | p) << 1) & full, (d2 | p) >> 1);
    }
    // Karena kolom diambil dari bit terendah ke tertinggi, solusi keluar dalam urutan
    // leksikografis, sama dengan urutan next_permutation pada brute force.
  }
};

}  // namespace

std::vector<std::vector<int>> solveHoles(int n, const std::vector<std::string>& grid) {
  std::vector<std::vector<int>> solutions;

  Solver s;
  s.n = n;
  s.full = (n >= 64) ? ~0ULL : ((1ULL << n) - 1);
  s.hole.assign(n, 0);
  s.cur.assign(n, 0);
  s.out = &solutions;

  // Ubah grid karakter menjadi mask bit per baris.
  for (int r = 0; r < n; ++r) {
    for (int c = 0; c < n; ++c) {
      if (grid[r][c] == 'H') s.hole[r] |= (1ULL << c);
    }
    // Pengecekan awal: kalau satu baris penuh lubang, tidak mungkin ada N ratu.
    // Jawaban benar adalah daftar kosong, dan kita tidak perlu mencari sama sekali.
    if (s.hole[r] == s.full && n > 0) return solutions;
  }

  s.dfs(0, 0, 0, 0);
  return solutions;
}
