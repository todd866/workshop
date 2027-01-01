"""Exact angular controls for CLOCK_RESOLUTION.md. Python 3, standard library."""
from fractions import Fraction as F
from math import comb, exp, factorial, fsum


def permutations(n, m, delta):
    # H counts slots exchanged in a uniform permutation.
    return sum(comb(n,h)*comb(m,h)*(1-delta)**h
               for h in range(min(n,m)+1))/F(comb(n+m,n))


def species(n, m, delta):
    # Resolve the number of species-two particles before symmetrising.
    return sum(F(comb(m,j)**2,comb(n+m,j))*delta**j*(1-delta)**(m-j)
               for j in range(m+1))


def controls():
    comparisons = 0
    for n in range(17):
        for m in range(17):
            for j in range(11):
                d = F(j,10)
                p = permutations(n,m,d)
                assert p == species(n,m,d)
                assert p <= (1-d/2)**min(n,m)
                if j==10:
                    assert p == F(1,comb(n+m,n))
                if j==0:
                    assert p == 1
                comparisons += 1
    print(comparisons, "exact comparisons of sector probabilities and bounds")


def projection():
    # Four coherent carrier modes +2,-1,-2,+1 at unit intensity. Truncate
    # only for this finite control. The proof uses no occupation cutoff.
    cap = 16
    states = []
    for n in range(cap+1):
        for m in range(cap+1-n):
            for r in range(cap+1-n-m):
                s = m+2*r-2*n
                if 0 <= s <= cap-n-m-r:
                    weight=F(1,factorial(n)*factorial(m)*factorial(r)*factorial(s))
                    states.append((n,m,r,s,weight))
    z = sum(x[-1] for x in states)
    en = sum((m+s)*p for n,m,r,s,p in states)/z
    assert en <= 2
    for j in range(21):
        c = F(j,20)
        delta = 1-c*c
        ov = sum(c**(m+s)*p for n,m,r,s,p in states)/z
        miss = sum(p*permutations(n,m,delta) for n,m,r,s,p in states)/z
        assert ov >= c**2
        assert ov**2 <= miss <= 1
    print(len(states), "projected occupations, 21 overlap and miss checks")


def crossover():
    # Representative fixed sectors in the critical window, n=m=N,
    # delta=2/N. Distinct from averaging over a projected coherent state.
    print("N   miss for delta=2/N    limit")
    for n in (4,16,64,256,1024):
        d=2/n
        norm=comb(2*n,n)
        p=fsum((comb(n,h)**2/norm)*(1-d)**h for h in range(n+1))
        print(n, f"{p:.9f}",f"{exp(-1):.9f}")


if __name__ == "__main__":
    controls()
    projection()
    crossover()
