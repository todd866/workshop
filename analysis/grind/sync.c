// Synchronisation of a record with three directions, carried by three modes with frequencies f0, f1, f2.
// With the record's own step chosen so that direction 0 advances by a whole number of turns over the count q, directions 1 and 2
// must advance by whole numbers too, to within the reading: || q * a || and || q * b || below c / q, where a = f1/f0, b = f2/f0.
// Exact in 128-bit fixed point: a and b come in as 128-bit fractions (hi lo, in hex), and q * a mod 1 is kept by adding, with no drift.
// ./sync AHI ALO AINT BHI BLO BINT N  ->  counts for c = 0.25 0.5 1 2 of q <= N with both below c/q (three directions), and of q with
// || q a || below c/q (two directions); the least q ||qa|| ||qb|| (Littlewood) and the least sqrt(q) max(||qa||, ||qb||) (Dirichlet).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef unsigned __int128 W;
static double dist(W x){ double f = (double)(x >> 64) / 18446744073709551616.0; return f < 0.5 ? f : 1 - f; }
int main(int c, char **v){
  W a = ((W)strtoull(v[1],0,16) << 64) | strtoull(v[2],0,16), b = ((W)strtoull(v[4],0,16) << 64) | strtoull(v[5],0,16);
  unsigned long long N = strtoull(v[7],0,10); double C[4] = {0.25, 0.5, 1, 2}; unsigned long long k3[4] = {0}, k2[4] = {0};
  W x = 0, y = 0; double lw = 1e9, dr = 1e9; unsigned long long lq = 0, dq = 0, last3 = 0;
  for (unsigned long long q = 1; q <= N; q++) {
    x += a; y += b; double e1 = dist(x), e2 = dist(y), m = e1 > e2 ? e1 : e2, qd = (double)q;
    for (int i = 0; i < 4; i++) { double t = C[i] / qd; if (e1 < t) { k2[i]++; if (e2 < t) { k3[i]++; if (i == 2) last3 = q; } } }
    double L = qd * e1 * e2; if (L < lw && q > 1) { lw = L; lq = q; }
    double D = sqrt(qd) * m; if (D < dr && q > 1) { dr = D; dq = q; }
  }
  printf("three %llu %llu %llu %llu two %llu %llu %llu %llu littlewood %.4g %llu dirichlet %.4g %llu last_three_c1 %llu\n",
         k3[0], k3[1], k3[2], k3[3], k2[0], k2[1], k2[2], k2[3], lw, lq, dr, dq, last3);
}
