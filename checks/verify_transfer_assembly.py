"""Random triples without replacement and two retention controls."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product


def chance(n,a,b,c):
    assert n>=6 and n%3==0 and a+b+c<=n
    mean = Q(2*a*b*c,(n-1)*(n-2))
    pairs = mean*Q(2*(a-1)*(b-1)*(c-1),(n-4)*(n-5))
    lower = mean**2/(mean+pairs) if mean else Q(0)
    # Successive terms are E[choose(K,j)] for K complete triples.
    term,hit = Q(1),Q(0)
    for j in range(min(a,b,c)):
        term *= Q(2*(a-j)*(b-j)*(c-j),(j+1)*(n-3*j-1)*(n-3*j-2))
        hit += (-1)**j*term
    assert lower<=hit<=min(1,mean)
    return mean,pairs,lower,hit


def check():
    cases = 0
    for n in (6,9):
        hist = Counter()
        for w in product(range(4),repeat=n):
            key = tuple(w.count(i) for i in range(3))
            count = sum(set(w[j:j+3])=={0,1,2} for j in range(0,n,3))
            hist[key,count] += 1
        for key in {k for k,_ in hist}:
            weights = [hist[key,i] for i in range(n//3+1)]
            mean,pairs,_,hit = chance(n,*key)
            assert sum(weights)*hit==sum(weights[1:])
            assert sum(weights)*mean==sum(i*w for i,w in enumerate(weights))
            assert sum(weights)*pairs==sum(i*(i-1)*w for i,w in enumerate(weights))
            cases += 1
    print("inventories",cases)
    for key in ((200,200,200),(20,290,290),(0,300,300)):
        print(key,*(float(x) for x in chance(3000,*key)))
    q,s,rho = Q(729,1000),Q(1,7),Q(1,2)
    cost = 1+Q(12,1000)*q
    Z = rho*q*s/(1-rho*q*(1-s*s))
    h = Q(999,1000)
    assert cost/h<Q(101,100)
    assert h**3*(1+s*Z)<cost
    print("effective costs",float(cost/h-1),float(cost/h**3-1),"upper gain",float(s*Z))


if __name__ == "__main__":
    check()
