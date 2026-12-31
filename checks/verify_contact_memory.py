"""Exact bit-history enumeration and certified entropy comparisons."""
from collections import Counter
from itertools import product
from math import log2

def below(k,n,r,u):
    # H2(k/n) < r/u, after exponentiating and clearing denominators.
    return n**(u*n) < 2**(r*n)*k**(u*k)*(n-k)**(u*(n-k))

def check(n):
    for length in range(1,9):
        histories=Counter()
        for bits in product((0,1),repeat=length+1):
            slips=tuple(a^b for a,b in zip(bits,bits[1:]))
            key=(bits[-1],slips)
            histories[key]+=(n-1)**(length-sum(slips))
            restored=[bits[-1]]
            for flip in reversed(slips):
                restored.append(restored[-1]^flip)
            assert restored[::-1]==list(bits)
        assert len(histories)==2**(length+1)
        assert sum(histories.values())==2*n**length
        for (latest,flips),weight in histories.items():
            assert weight==(n-1)**flips.count(0)
    h=log2(n)-(n-1)*log2(n-1)/n
    print(n,'bits',round(h,7),'ideal net',round(1-12/n-h,7))

for n in (22,18,17,16):
    check(n)
assert not below(1,22,1,4) and below(1,22,3,11)
assert not below(1,16,1,3)
assert below(1,18,1,3) and not below(1,17,5,17)
# Strict bracket for the zero of 1 - 12e - H2(e). Bisection uses
# integers only. The margin is decreasing on [0, 1/2].
lo,hi,n=0,5000,60000
while hi-lo>1:
    k=(lo+hi)//2
    if n**n < 2**(n-12*k)*k**k*(n-k)**(n-k):
        lo=k
    else:
        hi=k
print('critical slip lies in',lo,hi,'over',n)
assert below(1,18,1,3) and 3333 < lo < hi < 3530
