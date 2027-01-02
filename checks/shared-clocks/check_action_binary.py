"""Numerical controls for ACTION_BINARY.md. Standard library only."""
from cmath import exp
from math import pi, sin, cos, sqrt, comb


def model(g, L):
    a = (g + 2 - L) // 2
    x = [sqrt(2 / L) * sin((i + 1) * pi / L) for i in range(L - 1)]
    v = 2 / g * sum(x[i] * x[i+1] * sqrt((g-a-i)*(a+i+1))
                    for i in range(L - 2))
    axes = [exp(1j*(-pi/2 + (2*j+1)*pi/L)) for j in range(L)]
    return a, x, v, axes


def direct(g, L):
    a, x, v, axes = model(g, L)
    fixed = 0
    for j, z in enumerate(axes):
        u = []
        for y in range(2**g):
            k = y.bit_count()
            i = k-a
            u.append(x[i]*z**i/sqrt(comb(g, k)) if 0 <= i < L-1 else 0j)
        assert abs(sum(abs(t)**2 for t in u)-1) < 1e-11
        c = 2*sum(p.conjugate()*q for p, q in zip(u[::2], u[1::2]))
        assert abs(c-v*z) < 1e-11
        sign = 1 if j < L//2 else -1
        assert abs(sign*(c*axes[j % (L//2)].conjugate()).real-v) < 1e-11
        fixed += sign*c.real/L
    assert abs(fixed-v*2/(L*sin(pi/L))) < 1e-11
    assert fixed <= (1+1/g)*2/L*cos(pi/L)/sin(pi/L)+1e-12


def partitions(z, sums=()):
    if not z:
        yield sums
        return
    for i, s in enumerate(sums):
        yield from partitions(z[1:], sums[:i]+(s+z[0],)+sums[i+1:])
    yield from partitions(z[1:], sums+(z[0],))


if __name__ == "__main__":
    for g in range(2, 11, 2):
        for L in range(4, g+3, 2):
            direct(g, L)
    g, L = 10**6, 16
    _, _, v, axes = model(g, L)
    best = [0.0]*9
    for count, sums in enumerate(partitions(axes[:8]), 1):
        p = (1+v*sum(map(abs, sums))/8)/2
        best[len(sums)] = max(best[len(sums)], p)
    cap = (1+(1+1/g)*2/L*cos(pi/L)/sin(pi/L))/2
    assert count == 4140 and max(best[:8]) < .99 < best[8]
    assert best[1] <= cap and abs(best[8]-(1+v)/2) < 1e-12
    print("partitions", count, "fixed ceiling", cap, "bias", v)
    print("best by message count", best[1:])
