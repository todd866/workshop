"""RayPort. Python 3.10+, standard library only. Exact except the optional pilot illustration."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, sin

TRIPLES = tuple(permutations(range(3)))
TAGS = ((1, 2, 0), (2, 0, 1), (0, 1, 2))
B = (Q(4105, 100), Q(4145, 100), Q(4185, 100))
POT = 14560 * 31  # squared amplitudes in units of 1 / 31^2


def rates(row):
    return tuple(i+j for i, j in enumerate(row))


def hits(row):
    return sum(a == b for a, b in combinations(rates(row), 2))


def pilot(row):
    # Illustration only. The threshold proof uses the rational envelope.
    diff = (9*(a-b) for a, b in combinations(rates(row), 2))
    return 1-sum((sin(x)/x)**2 if x else 1 for x in diff)/3


def swaps():
    assert sorted(rates(TAGS[0])) == sorted(rates(TAGS[1]))
    for row in TAGS:
        assert hits(row) == 0
        hist = []
        for i, j in combinations(range(3), 2):
            q = list(row)
            q[i], q[j] = q[j], q[i]
            hist.append(hits(q))
        assert sorted(hist) == [1, 1, 3]
        print("Swap counts", row, hist)
    for row in TRIPLES:
        assert 1-hits(row)/3-1/81 <= pilot(row) <= 1-hits(row)/3 + 1e-14


def classify():
    # Account for a possible 0.03 unit bank error in either direction.
    for tag, (row, price) in enumerate(zip(TAGS, B)):
        donor = 182 + rates(row)[2]
        assert donor == 184+tag
        assert Q(575, 100) <= price-Q(donor**2, 31**2) <= Q(588, 100)
    hist = {}
    for rows in product(TRIPLES, repeat=6):
        c = sum(map(hits, rows))
        hist[c] = hist.get(c, 0)+1
    assert sum(hist.values()) == 6**6 and hist[0] == 3**6
    for c in hist:
        for target, price in enumerate(B):
            for tag in range(3):
                work = Q((184+tag)**2, 31**2)+6-Q(c, 3)
                low, high = work-Q(2, 27)-Q(3, 100), work+Q(3, 100)
                if tag < target or (tag == target and c > 0):
                    assert high < price
                if tag >= target and c == 0 or tag > target and c == 1:
                    assert low > price
    print("Active configurations", sum(hist.values()), "clear", hist[0])


def energy():
    # Reconstruct the entire two-load allocation directly, without the loss formula.
    result = []
    for j, tag in enumerate(TAGS):
        scores = []
        for rows in product(TAGS, repeat=6):
            p = [3*i+a for i, row in enumerate(rows) for a in row]
            p += list(range(18, 29))+[29+a for a in tag]
            assert sorted(p) == list(range(32))
            r = [124+i+x for i, x in enumerate(p)]
            assert len(set(r)) == 32 and r[-1] == 184+j
            scores.append(sum(x*x for x in r[:-1]))
            k = sum(row != TAGS[2] for row in rows)+(j != 2)
            assert scores[-1] == 2*(POT-64*31**2-3*k)-(184+j)**2
        result.append((min(scores), max(scores)))
    return result


def returns(limit):
    # Count all closed words by parity characters. Remove shorter initial returns.
    a = [sum(comb(6, j)*(6-2*j)**n for j in range(7))//64 for n in range(limit+1)]
    first = [0]
    prob = [Q(0)]
    for n in range(1, limit+1):
        count = a[n]-sum(first[k]*a[n-k] for k in range(1, n))
        assert count >= 0 and (n % 2 == 0 or count == 0)
        first.append(count)
        prob.append(prob[-1]+count*Q(99, 600)**n)
    # Also enumerate the surviving parity vectors directly at every horizon.
    live = [1]+[0]*63
    paid = 0
    for n in range(1, limit+1):
        live = [99*sum(live[i ^ (1 << j)] for j in range(6)) for i in range(64)]
        paid, live[0] = 600*paid+live[0], 0
        assert Q(paid, 600**n) == prob[n]
    return prob


def main():
    swaps()
    classify()
    prob = returns(160)
    for j, (low, high) in enumerate(energy()):
        cutoff = next(n for n, p in enumerate(prob) if p*low > POT)
        assert cutoff == (118, 120, 120)[j]
        assert prob[cutoff-1]*high < POT
        assert Q(98, 100)*prob[160]*low > POT
        f, h, z = Q(62379, 100000), Q(80886, 100000), Q(978, 1000)
        assert prob[160] > f and Q(98, 100)*low/(2*POT) > h
        assert 1-f+f*(1-h+h*z)**2 < z
        # Exact hitting probability for the lower comparison chain at 100 sites.
        q = (1-f+f*(1-h)**2)/(f*h**2)
        assert 0 < q < z and (1-q)/(1-q**100) > Q(22, 1000)
        print("Donor", 184+j, "minimum", cutoff, "mean birth bounds")
        for n in (116, 118, 120, 160):
            print(n, *(round(float(prob[n]*v/POT), 9) for v in (low, high)))


if __name__ == "__main__":
    main()
