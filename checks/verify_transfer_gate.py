"""Compare every binary gate with both free actions by exact enumeration."""
from fractions import Fraction as Q
from itertools import product
from verify_transfer_ration import distribution, kernels


def check():
    p,n = distribution(kernels(),(0,0),12,0,1,252)
    assert sum(p)==n
    b = 36
    def F(z):
        return Q(sum(p[:max(0,z)+1]),n)
    count = 0
    for a in range(1,b+1):
        blind = max(F(b),(F(b+a)+F(b-a))/2)
        for k in range(b+1):
            t = b-k
            U,D,C = F(t+a)-F(t),F(t)-F(t-a),F(b)-F(t)
            B = 2*(blind-F(b))
            cut = (U-2*C-B)/(U+D) if U+D else None
            for e in {Q(0),Q(1,10),Q(1,4),Q(1,2),cut}:
                if e is None or not 0<=e<=Q(1,2):
                    continue
                def payoff(rule):
                    value = Q(0)
                    for sign,flip in product((0,1),repeat=2):
                        z = t+(2*sign-1)*a*rule[sign^flip]
                        value += (e if flip else 1-e)*F(z)/2
                    return value
                best = max(map(payoff,product((0,1),repeat=2)))
                assert (best>blind)==(e*(U+D)+2*C+B<U)
                assert best<=(F(b+a)+F(b))/2
                if e==cut:
                    assert best==blind
                if a==12 and k in (0,1,2,3,4,6) and e==Q(1,10):
                    print(k,float(cut),float(best-blind),float(blind))
                count += 1
    print(count,"comparisons")


if __name__ == "__main__":
    check()
