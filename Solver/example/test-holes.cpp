// Solver N-Queens Holes v2: backtracking per baris + bitmask + pemangkasan kolom mati
// + baris terakhir tanpa rekursi + simetri cermin (bila pola lubang simetris).
//
// Aturan (sama dengan contoh brute force):
//   - Ratu tidak boleh berdiri di lubang 'H', tetapi serangan MENEMBUS lubang.
//   - Tepat satu ratu per baris dan per kolom, jadi solusi = permutasi kolom.
//
// Representasi: satu bilangan 64-bit = himpunan kolom (bit c = kolom c). Batas n <= 64.
//   cols : kolom yang sudah dipakai ratu di baris atas
//   d1   : kolom yang diserang diagonal (turun ke kanan), sudah digeser sesuai baris sekarang
//   d2   : kolom yang diserang diagonal (turun ke kiri),  sudah digeser sesuai baris sekarang
//   hole[r]  : kolom yang berupa lubang di baris r
//   reach[r] : gabungan kolom NON-lubang di baris r, r+1, ..., n-1
//              (kolom di luar reach[r] tidak akan pernah bisa diisi ratu dari baris r ke bawah)
//
// Memori: selama pencarian TIDAK ada alokasi. Satu-satunya alokasi adalah vector solusi yang
// memang dikembalikan (satu vector<int> berukuran n per solusi), jadi tidak ada yang bisa dihemat lagi.
#include <cstdint>
#include <string>
#include <utility>
#include <vector>

#include "nqueens.h"

namespace {

typedef unsigned long long u64;

struct Solver {
  int n;
  u64 full;       // n bit bernilai 1
  u64 firstMask;  // kolom yang boleh dipakai di baris 0 (dipakai untuk simetri)
  bool mirror;    // true: tiap solusi yang ditemukan dicatat bersama bayangan cerminnya
  std::vector<u64> hole;
  std::vector<u64> reach;
  std::vector<int> cur;                // cur[r] = kolom ratu di baris r
  std::vector<std::vector<int>>* out;  // hasil

  // Mencatat solusi yang sudah lengkap di cur.
  void emit() {
    out->push_back(cur);
    if (mirror) {
      // Papan simetri kiri-kanan: mencerminkan kolom (c -> n-1-c) menghasilkan solusi sah lain,
      // dan tidak pernah sama dengan aslinya (untuk n >= 2). Jadi tidak perlu dicari lagi.
      std::vector<int> m(n);
      for (int i = 0; i < n; ++i) m[i] = n - 1 - cur[i];
      out->push_back(std::move(m));
    }
    NQ_SNAPSHOT(nq::queensOf(cur), "solution " + std::to_string(out->size()));
  }

  void dfs(int r, u64 cols, u64 d1, u64 d2) {
    if (r == n) {  // hanya tercapai jika n == 0 (baris terakhir ditangani di bawah)
      emit();
      return;
    }

    // PEMANGKASAN KOLOM MATI: kolom yang belum terpakai, tetapi di baris r..n-1 semuanya lubang,
    // tidak akan pernah mendapat ratu. Berarti cabang ini pasti gagal. Biaya: 1 operasi bit.
    if ((~cols & full) & ~reach[r]) return;

    // Kolom yang boleh dipakai di baris r: bukan kolom terpakai, bukan diserang diagonal, bukan lubang.
    u64 avail = ~(cols | d1 | d2 | hole[r]) & full;
    if (r == 0) avail &= firstMask;

    // BARIS TERAKHIR: hanya satu kolom tersisa, jadi avail berisi paling banyak satu bit.
    // Tidak perlu rekursi lagi, langsung catat.
    if (r == n - 1) {
      if (avail) {
        cur[r] = __builtin_ctzll(avail);
        emit();
      }
      return;
    }

    while (avail) {
      u64 p = avail & (~avail + 1);  // bit terendah = kolom terkecil yang tersedia
      avail ^= p;
      cur[r] = __builtin_ctzll(p);
      // d1 bergeser ke kiri, d2 ke kanan setiap turun satu baris.
      dfs(r + 1, cols | p, ((d1 | p) << 1) & full, (d2 | p) >> 1);
    }
  }
};

}  // namespace

std::vector<std::vector<int>> solveHoles(int n, const std::vector<std::string>& grid) {
  std::vector<std::vector<int>> solutions;

  Solver s;
  s.n = n;
  s.full = (n >= 64) ? ~0ULL : ((1ULL << n) - 1);
  s.firstMask = s.full;
  s.mirror = false;
  s.hole.assign(n, 0);
  s.reach.assign(n + 1, 0);
  s.cur.assign(n, 0);
  s.out = &solutions;

  // Ubah grid menjadi mask lubang per baris, sekaligus cek apakah pola lubang simetris kiri-kanan.
  bool symmetric = true;
  for (int r = 0; r < n; ++r) {
    for (int c = 0; c < n; ++c) {
      if (grid[r][c] == 'H') s.hole[r] |= (1ULL << c);
      if (grid[r][c] != grid[r][n - 1 - c]) symmetric = false;
    }
    // Satu baris penuh lubang: tidak mungkin ada N ratu.
    if (s.hole[r] == s.full && n > 0) return solutions;
  }

  // reach[r] dari bawah ke atas. Kolom yang seluruhnya lubang membuat reach[0] != full: tidak ada solusi.
  for (int r = n - 1; r >= 0; --r) s.reach[r] = s.reach[r + 1] | (~s.hole[r] & s.full);
  if (s.reach[0] != s.full) return solutions;

  // Simetri dimatikan pada Debug run supaya snapshot menampilkan setiap solusi apa adanya.
  if (n >= 2 && symmetric && !snapshotsEnabled()) {
    // Cari hanya solusi dengan ratu baris 0 di separuh kiri, lalu cerminkan.
    s.mirror = true;
    s.firstMask = (1ULL << (n / 2)) - 1;
    s.dfs(0, 0, 0, 0);
    if (n & 1) {
      // n ganjil: kolom tengah bayangannya dirinya sendiri di baris 0, jadi cari penuh tanpa cermin.
      s.mirror = false;
      s.firstMask = 1ULL << (n / 2);
      s.dfs(0, 0, 0, 0);
    }
  } else {
    s.dfs(0, 0, 0, 0);
  }
  return solutions;
}
