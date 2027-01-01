"""Integer certificates conditional on the two displayed decimal accuracies."""
from itertools import combinations_with_replacement
from math import comb

B = 10**16
S, H = 8351067411416554, 8115825274744592
G = 4*(S-H)
D = B-S-G  # both net amounts in units of 1/(4B)
F, J = B-S, B-H


def margin(rows, den):
    return 9*sum(max(0, (G-D)*p-G*q) for p, q in rows)-D*den


def iid(n):
    return [(comb(n, i)*F**i*S**(n-i), comb(n, i)*J**i*H**(n-i))
            for i in range(n+1)]


def law(f, high, dilution=0):
    # Common denominator 100 B^3. Mix in the iid law by percentage.
    t = (100-dilution)*high*f*f*B+dilution*f**3
    return counts(f, t)


def counts(f, t):
    a = 100*(B**3-3*f*B*B+3*f*f*B)-t
    b = 100*(f*B*B-2*f*f*B)+t
    c = 100*f*f*B-t
    assert (a+b, b+c, c+t) == (100*B*(B-f)**2, 100*B*f*(B-f), 100*B*f*f)
    assert min(a, b, c, t) >= 0
    return a, 3*b, 3*c, t


def evaluate(blocks, extra=0, dilution=0, pooled=False):
    rows = iid(extra)
    den = B**extra
    for i, j in blocks:
        probs = list(zip(law(F, i, dilution), law(J, j, dilution)))
        if pooled:
            arr = [(0, 0)]*(len(rows)+3)
            for k, (x, y) in enumerate(rows):
                for l, (p, q) in enumerate(probs):
                    a, b = arr[k+l]
                    arr[k+l] = a+x*p, b+y*q
            rows = arr
        else:
            rows = [(x*p, y*q) for x, y in rows for p, q in probs]
        den *= 100*B**3
    assert sum(x for x, y in rows) == sum(y for x, y in rows) == den
    return margin(rows, den)/ (D*den)


# A fixed one-bit detector, without searching over alternative payment rules.
def any_double(n, d):
    den = 100*B**3
    p = den**n-(den-law(F, 0, d)[2])**n
    q = den**n-(den-law(J, 1, d)[2])**n
    return 9*((G-D)*p-G*q)-D*den**n


if __name__ == "__main__":
    assert margin(iid(810), B**810) < 0 < margin(iid(811), B**811)
    ends = [(0, 0), (0, 1), (1, 0), (1, 1)]
    # Pad every shorter independent-block design with more observations.
    for n in (4, 5):
        extra = 2 if n == 4 else 0
        best, choice = max((evaluate(c, extra), c)
                           for c in combinations_with_replacement(ends, n))
        print(n, extra, best, choice)
        assert (best < 0 if n == 4 else best > 0)
    blocks = [(0, 1)]*5
    event = 1-(1-3*(F/B)**2)**5
    print('marker', event, 'pooled', evaluate(blocks, pooled=True))
    assert 9*(G-D)*(B**10-(B*B-3*F*F)**5) > D*B**10
    for d in (0, 1, 5, 10, 50, 100):
        print('iid percent', d, 'margin/D', evaluate(blocks, dilution=d))

    assert evaluate(blocks, pooled=True) == -1
    assert evaluate(blocks, dilution=1) < 0
    assert any_double(6, 1) > 0 and any_double(10, 5) > 0
    print('one-bit detector viable at six triples with 1% dilution and ten with 5%')
