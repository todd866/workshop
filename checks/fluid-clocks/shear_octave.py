"""Octave sampling checks. Python 3.10+, no third-party dependencies.

The exact control is not the PDE. integrate() is a separate finite-grid
test on the actual equations of the shear, including the transport term.
"""
from fractions import Fraction as Q
from math import exp, isqrt, sqrt

from shear_peak import integrate, score


def control(K, L):
    # For H(z) = -z, the endpoints i,j can share a snapshot iff
    # (j-i)^2 <= 2L(i+j). Pick the farthest feasible right endpoint.
    p, q = L.numerator, L.denominator
    i, shots = K, 0
    while i <= 2*K:
        width = (p + isqrt(p*p + 4*p*q*i)) // q
        assert q*width**2 <= 2*p*(2*i+width)
        assert q*(width+1)**2 > 2*p*(2*i+width+1)
        i += width+1
        shots += 1
    return shots


def exact_check():
    cases = 0
    for K in range(1, 33):
        for L in (Q(1), Q(1, 13), Q(3, 4*K), Q(1, 20*K), Q(1, K*K)):
            # Independently optimise all possible consecutive partitions.
            best = {K-1: 0}
            for j in range(K, 2*K+1):
                candidates = []
                for i in range(K, j+1):
                    z = Q(i+j, 2)
                    x, y = (i-z)**2/z, (j-z)**2/z
                    assert x == y == Q((j-i)**2, 2*(i+j))
                    if max(x, y) <= L:
                        candidates.append(best[i-1]+1)
                    cases += 1
                best[j] = min(candidates)
            assert control(K, L) == best[2*K]
    print(cases, "exact endpoint cases, 160 independent partition optima")
    for K in (100, 10000, 1000000):
        wide = control(K, Q(1))
        critical = control(K, Q(3, 4*K))
        narrow = control(K, Q(1, K*K))
        assert narrow == K+1
        print(f"affine K={K}: L=1 {wide}, leading {(sqrt(2)-1)*sqrt(K):.4f}, "
              f"L=3/(4K) {critical}, fraction {critical/K:.7f}, L=1/K² {narrow}")


def minimum(log_rows, modes, L):
    # Each mode is checked to have one contiguous set of qualifying
    # grid rows in this numerical test. No such assumption in the proof.
    intervals = []
    for k in modes:
        values = [row[k] for row in log_rows]
        peak = max(values)
        assert peak > max(values[0], values[-1])
        keep = [i for i, v in enumerate(values) if peak-v <= L]
        assert len(keep) == keep[-1]-keep[0]+1
        intervals.append((keep[-1], keep[0]))
    shots = []
    for right, left in sorted(intervals):
        if not shots or shots[-1] < left:
            shots.append(right)
    # Each shot starts from an interval disjoint from all previous
    # triggering intervals, so there is also a matching lower bound.
    assert all(any(lo <= s <= hi for s in shots) for hi, lo in intervals)
    return shots


def contest():
    checks = 0
    for N in (5, 13, 25):
        for shots in range(1, N+1):
            b = Q(3, 4)
            d = Q(N-shots, 4*N)
            for h in (Q(1, 10), Q(1, 2), Q(3, 4)):
                team = [b+d-h]+[b+d]*(N-1)
                assert sum(team)/N == b+d-h/N
                for count in range(1, 11):
                    f = Q(count, 10)
                    total = count*sum(team)+(10-count)*N*b
                    for r in (Q(0), Q(4, 5), Q(77, 96), Q(9, 10), Q(1)):
                        copies = count*(r*sum(team)/N+(1-r)*team[0])
                        margin = (1-f)*(d-h/N)-(1-r)*(1-Q(1, N))*h
                        assert copies/total-Q(count, 10*N) == count*margin/total
                        if (N, shots, h, count) == (25, 4, Q(1, 2), 5):
                            assert (copies/total > Q(count, 10*N)) == (r > Q(77, 96))
                        checks += 1
    print(checks, "exact team accounting comparisons")


def pde(n, shear):
    modes = tuple(range(12, 49))
    actual = [v for _, v in integrate(n, shear, modes)]
    # Retrospective scheduling from two reference modes, no times.
    proxy = [{k: score(k, row[1], row[2]) for k in modes} for row in actual]
    for K in (12, 24):
        band = range(K, 2*K+1)
        peaks = {k: max(row[k] for row in actual) for k in band}
        for L in (0.1, 0.01, 0.001):
            optimum = minimum(actual, band, L)
            schedule = minimum(proxy, band, L)
            loss = max(peaks[k]-max(actual[i][k] for i in schedule) for k in band)
            assert loss >= 0
            assert loss <= L and len(optimum) == len(schedule), (n, K, L, loss)
            single = min(max(peaks[k]-row[k] for k in band) for row in actual)
            hits = max(sum(peaks[k]-row[k] <= L for k in band) for row in actual)
            assert single > L
            print(f"n={n} λ/ν={shear} K={K} L={L} true={len(optimum)} "
                  f"proxy={len(schedule)} worst_loss={loss:.8f} "
                  f"min_kept={exp(-loss):.7f} best_single={exp(-single):.6f} "
                  f"one_shot_hits={hits}")


if __name__ == "__main__":
    exact_check()
    contest()
    for points in (192, 288):
        pde(points, 8)
