"""Unlabelled training under a shared assignment of the two copies."""
from itertools import product, combinations
from collections import Counter
from math import fsum
import unittest

DEN = 13**4
WORDS = list(product((0,1), repeat=3))


def law(x):
    return {w: (x, 468-x, 78+x, 559-x)[sum(w)] for w in WORDS}


def counts(x, reset=False):
    out = Counter()
    for w, mass in law(x).items():
        for label, ref, extra in product((0,1), repeat=3):
            if not reset and extra:
                continue
            signs = tuple(bit ^ label for bit in w)
            out[signs + (ref ^ label ^ extra,)] += mass*(6+ref)
    return out


def project(c, inds):
    out = Counter()
    for w, m in c.items():
        out[tuple(w[i] for i in inds)] += m
    return out


def success(x):
    p = law(x)
    return tuple(sum(m for w, m in p.items() if f(sum(w))) / 2197
                 for f in (lambda s:s % 2, lambda s:s >= 2, lambda s:1-s % 2))


def learn(n, x):
    # Relative binomial mass at the mode, then adjacent probability ratios.
    a = 15145-4*x
    b = DEN-a
    mode = (n+1)*a//DEN
    v = [0.]*(n+1)
    v[mode] = 1.
    for j in range(mode, 0, -1):
        v[j-1] = v[j]*(j*b)/((n-j+1)*a)
    for j in range(mode, n):
        v[j+1] = v[j]*((n-j)*a)/((j+1)*b)
    lo = 14027*n//DEN + 1
    hi = (14365*n+DEN-1)//DEN
    probs = [fsum(v[hi:]), fsum(v[lo:hi]), fsum(v[:lo])]
    return sum(p*q for p,q in zip(probs, success(x)))/fsum(v)


def raw_learn(n, x):
    # Use complementary words as one context. A reference vote for a
    # representative has weight 7*p(w)+6*p(complement), the reverse
    # has weight 6*p(w)+7*p(complement). No parity or majority feature.
    p = law(x)
    value = 0.
    for w in WORDS[:4]:
        a, b = p[w], p[tuple(1-j for j in w)]
        u, d = 7*a+6*b, 6*a+7*b
        z = DEN-u-d
        # Exact distribution in the limit of real arithmetic. Keep
        # probabilities normalised to avoid overflowing integer counts.
        old, central, advantage = 0., 1., 0.
        for i in range(n):
            advantage += (u-d)*central/DEN
            nxt = ((2*i+1)*(z/DEN)*central-i*((z*z-4*u*d)/DEN**2)*old)/(i+1)
            old, central = central, nxt
        value += ((a+b)+(a-b)*advantage)/(2*2197)
    return value


class Triple(unittest.TestCase):
    def test_marginals(self):
        ref = counts(216)
        for x in range(469):
            c = counts(x)
            self.assertEqual(sum(c.values()), 2*DEN)
            for i in combinations(range(4), 3):
                self.assertEqual(project(c,i), project(ref,i))
            self.assertEqual(sum(m for w,m in c.items() if sum(w)%2==0), 2*(15145-4*x))
            self.assertEqual(counts(x, True), counts(216, True))

    def test_raw(self):
        for x in (0,195,216,279,468):
            p = law(x)
            for w in WORDS:
                v = tuple(1-j for j in w)
                c = counts(x)
                self.assertEqual(c[w+(1,)]-c[w+(0,)], p[w]-p[v])
            self.assertEqual(raw_learn(0,x), 0.5)
            self.assertLessEqual(raw_learn(1000,x), max(success(x))+1e-12)

    def test_training(self):
        # Independent forward probability distribution of each context's
        # vote balance. Averaging across contexts needs no independence
        # assumption between their counters.
        for x in [0, 195, 216, 279, 468]:
            c = counts(x)
            p = law(x)
            expected = 0
            for w in WORDS[:4]:
                v = tuple(1-j for j in w)
                plus = (c[w+(1,)]+c[v+(0,)])/(2*DEN)
                minus = (c[w+(0,)]+c[v+(1,)])/(2*DEN)
                prob = [1.]
                for _ in range(100):
                    s = [0., 0.] + prob + [0., 0.]
                    prob = [plus*a+(1-plus-minus)*b+minus*d
                            for a,b,d in zip(s,s[1:],s[2:])]
                q = fsum(prob[101:]) + 0.5*prob[100]
                expected += (p[w]*q+p[v]*(1-q))/2197
            self.assertAlmostEqual(raw_learn(100,x), expected, places=12)
        self.assertAlmostEqual(raw_learn(10000,0), .89184, places=5)
        self.assertLess(raw_learn(10000,216), 7/13)

    def test_readers(self):
        floor = [4394]*256
        for x in range(469):
            p = law(x)
            vals = [sum(p[w] if f[i] else p[tuple(1-j for j in w)]
                        for i,w in enumerate(WORDS)) for f in product((0,1),repeat=8)]
            self.assertEqual(max(vals), round(4394*max(success(x))))
            floor = list(map(min, floor, vals))
        self.assertEqual(max(floor),2366)


if __name__ == '__main__':
    for x in [0, 195, 216, 279, 468]:
        print(x,[round(raw_learn(n,x),5) for n in (100,1000,10000,100000)],
              [round(learn(n,x),5) for n in (100,1000,10000,100000)])
    unittest.main()
