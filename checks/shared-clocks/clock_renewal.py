"""Check each finite quantum circuit in canonical coordinates, using fractions."""
from fractions import Fraction as F
from math import erf, sqrt
from random import Random


def add(*terms):
    out = {}
    for scale, vector in terms:
        for key, value in vector.items():
            out[key] = out.get(key, 0) + scale*value
    return {key: value for key, value in out.items() if value}


def omega(a, b):
    # Keys 2j, 2j+1 are the two coordinates of canonical mode j.
    return sum((1 if k % 2 == 0 else -1)*v*b.get(k ^ 1, 0) for k, v in a.items())


def variance(a):
    return sum(v*v for v in a.values()) * F(1, 2)


def pull(a, gates):
    # Direct Heisenberg pullback of a linear observable through
    # exp(i h C D), with [C,D]=0, in reverse circuit order.
    for h, c, d in reversed(gates):
        assert omega(c, d) == 0
        a = add((1, a), (h*omega(c, a), d), (h*omega(d, a), c))
    return a


def run(r):
    n = len(r)
    source = {1: -1}
    field, ptr, gates = [], [], []
    for j in range(n):
        x = {0: 1, 2+6*j: 1}
        x.update({3+6*k: 1 for k in range(j)})
        b = {**x, 3+6*j: 1, 4+6*j: 1}
        field.extend([x, b])
        q, p = {6+6*j: 1}, {7+6*j: 1}
        ptr.append(q)
        gates.extend([(-1, p, x), (r[j]-1, q, b)])
    assert all(omega(source, f) == 1 for f in field)
    assert all(omega(f, g) == 1 for i, f in enumerate(field) for g in field[i+1:])
    out = [pull(q, gates) for q in ptr]
    assert all(omega(x, y) == 0 for x in out for y in out)
    gain, series, info, cost = F(1), F(0), F(0), F(0)
    result = []
    for j, y in enumerate(out):
        assert omega(source, y) == gain
        norm = variance(y) / gain**2
        assert norm == F(1, 2)+1/gain**2+series
        info += 1/gain**2
        cost += gain**2
        assert info-F(1, 2) <= norm <= F(1, 2)+6*info
        assert cost*info >= (j+1)**2
        if j:
            expected = add((r[j-1], out[j-1]), (1, field[2*j]), (-1, field[2*j-2]),
                           (1, ptr[j]), (-1, ptr[j-1]), (-1, {7+6*(j-1): 1}))
            assert expected == y
        if all(a == -2 for a in r):
            assert norm == F(23, 6)-F(7, 3)/4**j
            assert variance(y)/2 == F(23, 12)*4**j-F(7, 6)
        result.append((gain, norm, variance(y)/2))
        prev, gain = gain, gain*r[j]
        series += (1/prev-1/gain)**2+1/gain**2
    return result


if __name__ == "__main__":
    rng = Random(2734)
    circuits = [[F(rng.choice([-3, -2, -1, 1, 2, 3]), rng.randint(1, 3))
                 for _ in range(8)] for _ in range(32)]
    circuits += [[F(g)]*16 for g in (-2, -1, 1, 2)]
    rows = [run(r) for r in circuits]
    print(len(rows), "canonical circuits,", sum(map(len, rows)), "output quadratures")
    print("Exact ordering, commutation, impulse gain, variance and cost checks passed.")
    print("r=-2, s=+/-2, equal priors; j=0 is the first reading.")
    print(" j       gain     noise variance     sign success    pointer Var(Q)/2")
    for j, (gain, v, energy) in enumerate(rows[-4]):
        if j in (0, 1, 2, 4, 8, 15):
            success = (1+erf(2/sqrt(2*v)))/2
            print(f"{j:2d} {int(gain):10d} {float(v):17.8f} {success:16.8f} {float(energy):19.4f}")
    print("Limit sign success:", round((1+erf(2/sqrt(2*23/6)))/2, 9))
    print("Gain controls at j=15, normalized noise:")
    for g, row in zip((-2, -1, 1, 2), rows[-4:]):
        print(f"r={g:2d}  {float(row[-1][1]):.8f}")
