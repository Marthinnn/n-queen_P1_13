#include <cstdint>
#include <string>
#include <utility>
#include <vector>

#include "nqueens.h"

namespace {

typedef uint32_t u32;
const int maks_n = 32;

template <bool kumpul, bool ada_hole>
long cari_umum(int n, u32 penuh, const u32* hole, const u32* mati, bool cermin,
               std::vector<std::vector<int>>* keluar) {
  u32 kolom_pakai[maks_n], diag1[maks_n], diag2[maks_n], tersedia[maks_n];
  int kolom_ratu[maks_n];
  const int terakhir = n - 1;
  long hitung = 0;

  kolom_pakai[0] = diag1[0] = diag2[0] = 0;
  tersedia[0] = ~hole[0] & penuh;
  int r = 0;
  for (;;) {
    u32 sisa = tersedia[r];
    if (!sisa) {
      if (r == 0) break;
      --r;
      continue;
    }
    const u32 bit = sisa & (0u - sisa);
    tersedia[r] = sisa ^ bit;
    kolom_ratu[r] = __builtin_ctz(bit);

    const u32 kolom_baru = kolom_pakai[r] | bit;
    const u32 diag1_baru = (diag1[r] | bit) << 1;
    const u32 diag2_baru = (diag2[r] | bit) >> 1;

    if (r == terakhir - 1) {
      const u32 sisa_kolom = ~kolom_baru & penuh;
      if (!(sisa_kolom & (diag1_baru | diag2_baru | hole[terakhir]))) {
        kolom_ratu[terakhir] = __builtin_ctz(sisa_kolom);
        if (kumpul) {
          keluar->push_back(std::vector<int>(kolom_ratu, kolom_ratu + n));
          if (cermin) {
            std::vector<int> bayangan(n);
            for (int i = 0; i < n; ++i) bayangan[i] = terakhir - kolom_ratu[i];
            keluar->push_back(std::move(bayangan));
          }
          NQ_SNAPSHOT(nq::queensOf(std::vector<int>(kolom_ratu, kolom_ratu + n)), "solution " + std::to_string(keluar->size()));
        } else {
          hitung += cermin ? 2 : 1;
        }
      }
      continue;
    }

    ++r;
    kolom_pakai[r] = kolom_baru;
    diag1[r] = diag1_baru;
    diag2[r] = diag2_baru;
    u32 berikut = ~(kolom_baru | diag1_baru | diag2_baru | hole[r]) & penuh;
    if (ada_hole && (~kolom_baru & mati[r])) berikut = 0;
    tersedia[r] = berikut;
  }
  return hitung;
}

struct konteks {
  const u32* hole;
  const u32* mati;
  int kolom_ratu[maks_n];
  long hitung;
  bool cermin;
  std::vector<std::vector<int>>* keluar;
};

template <int n, bool kumpul>
inline void catat_solusi(konteks& k) {
  if (kumpul) {
    k.keluar->push_back(std::vector<int>(k.kolom_ratu, k.kolom_ratu + n));
    if (k.cermin) {
      std::vector<int> bayangan(n);
      for (int i = 0; i < n; ++i) bayangan[i] = (n - 1) - k.kolom_ratu[i];
      k.keluar->push_back(std::move(bayangan));
    }
    NQ_SNAPSHOT(nq::queensOf(std::vector<int>(k.kolom_ratu, k.kolom_ratu + n)), "solution " + std::to_string(k.keluar->size()));
  } else {
    k.hitung += k.cermin ? 2 : 1;
  }
}

template <int n, int r, bool kumpul, bool ada_hole>
inline void telusuri(konteks& k, u32 kolom_pakai, u32 diag1, u32 diag2) {
  constexpr u32 penuh = (1u << n) - 1;

  if constexpr (r == n - 2) {
    u32 tersedia = ~(kolom_pakai | diag1 | diag2 | k.hole[r]) & penuh;
    while (tersedia) {
      const u32 bit = tersedia & (0u - tersedia);
      tersedia ^= bit;
      const u32 sisa_kolom = ~(kolom_pakai | bit) & penuh;
      if (!(sisa_kolom & (((diag1 | bit) << 1) | ((diag2 | bit) >> 1) | k.hole[n - 1]))) {
        k.kolom_ratu[r] = __builtin_ctz(bit);
        k.kolom_ratu[n - 1] = __builtin_ctz(sisa_kolom);
        catat_solusi<n, kumpul>(k);
      }
    }
  } else {
    if (ada_hole && (~kolom_pakai & k.mati[r])) return;
    u32 tersedia = ~(kolom_pakai | diag1 | diag2 | k.hole[r]) & penuh;
    while (tersedia) {
      const u32 bit = tersedia & (0u - tersedia);
      tersedia ^= bit;
      k.kolom_ratu[r] = __builtin_ctz(bit);
      telusuri<n, r + 1, kumpul, ada_hole>(k, kolom_pakai | bit, (diag1 | bit) << 1, (diag2 | bit) >> 1);
    }
  }
}

template <int n, bool kumpul, bool ada_hole>
long ukuran_tetap(const u32* hole, const u32* mati, bool cermin, std::vector<std::vector<int>>* keluar) {
  konteks k;
  k.hole = hole;
  k.mati = mati;
  k.hitung = 0;
  k.cermin = cermin;
  k.keluar = keluar;
  telusuri<n, 0, kumpul, ada_hole>(k, 0, 0, 0);
  return k.hitung;
}

template <bool kumpul, bool ada_hole>
long pilih_ukuran(int n, u32 penuh, const u32* hole, const u32* mati, bool cermin, std::vector<std::vector<int>>* keluar) {
  switch (n) {
    case 4: return ukuran_tetap<4, kumpul, ada_hole>(hole, mati, cermin, keluar);
    case 5: return ukuran_tetap<5, kumpul, ada_hole>(hole, mati, cermin, keluar);
    case 6: return ukuran_tetap<6, kumpul, ada_hole>(hole, mati, cermin, keluar);
    case 7: return ukuran_tetap<7, kumpul, ada_hole>(hole, mati, cermin, keluar);
    case 8: return ukuran_tetap<8, kumpul, ada_hole>(hole, mati, cermin, keluar);
    case 9: return ukuran_tetap<9, kumpul, ada_hole>(hole, mati, cermin, keluar);
    case 10: return ukuran_tetap<10, kumpul, ada_hole>(hole, mati, cermin, keluar);
    case 11: return ukuran_tetap<11, kumpul, ada_hole>(hole, mati, cermin, keluar);
    case 12: return ukuran_tetap<12, kumpul, ada_hole>(hole, mati, cermin, keluar);
    default: return cari_umum<kumpul, ada_hole>(n, penuh, hole, mati, cermin, keluar);
  }
}

}

std::vector<std::vector<int>> solveHoles(int n, const std::vector<std::string>& grid) {
  std::vector<std::vector<int>> solusi;
  if (n < 1 || n > maks_n) return solusi;
  if (n == 1) {
    if (grid[0][0] != 'H') solusi.push_back(std::vector<int>(1, 0));
    return solusi;
  }
  if (n < 4) return solusi;

  const u32 penuh = (n == 32) ? 0xFFFFFFFFu : ((1u << n) - 1);

  u32 hole[maks_n];
  bool simetris = true;
  for (int r = 0; r < n; ++r) {
    u32 m = 0;
    for (int c = 0; c < n; ++c) {
      if (grid[r][c] == 'H') m |= 1u << c;
      if (grid[r][c] != grid[r][n - 1 - c]) simetris = false;
    }
    if (m == penuh) return solusi;
    hole[r] = m;
  }

  struct tugas {
    u32 boleh0, boleh1;
    bool cermin;
  };
  tugas daftar_tugas[2];
  int jumlah_tugas = 0;
  const u32 kiri = (1u << (n / 2)) - 1;
  if (simetris && !snapshotsEnabled()) {
    daftar_tugas[jumlah_tugas++] = {kiri, penuh, true};
    if (n & 1) daftar_tugas[jumlah_tugas++] = {1u << (n / 2), kiri, true};
  } else {
    daftar_tugas[jumlah_tugas++] = {penuh, penuh, false};
  }

  struct persiapan {
    u32 hole[maks_n], mati[maks_n];
    bool layak, ada_mati, cermin;
  } siap[2];

  for (int j = 0; j < jumlah_tugas; ++j) {
    persiapan& pp = siap[j];
    for (int r = 0; r < n; ++r) pp.hole[r] = hole[r];
    pp.hole[0] |= ~daftar_tugas[j].boleh0 & penuh;
    pp.hole[1] |= ~daftar_tugas[j].boleh1 & penuh;
    pp.cermin = daftar_tugas[j].cermin;

    u32 terjangkau = 0;
    pp.ada_mati = false;
    for (int r = n - 1; r >= 0; --r) {
      terjangkau |= ~pp.hole[r] & penuh;
      pp.mati[r] = ~terjangkau & penuh;
      if (pp.mati[r]) pp.ada_mati = true;
    }
    pp.layak = (terjangkau == penuh);
    if (pp.hole[0] == penuh || pp.hole[1] == penuh) pp.layak = false;
  }

  for (int j = 0; j < jumlah_tugas; ++j) {
    if (!siap[j].layak) continue;
    if (siap[j].ada_mati)
      pilih_ukuran<true, true>(n, penuh, siap[j].hole, siap[j].mati, siap[j].cermin, &solusi);
    else
      pilih_ukuran<true, false>(n, penuh, siap[j].hole, siap[j].mati, siap[j].cermin, &solusi);
  }
  return solusi;
}
