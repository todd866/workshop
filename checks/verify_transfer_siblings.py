"""Backward survival with parental funding, common flips and common pools."""
from fractions import Fraction as Q
from math import comb
from verify_transfer_founder import branch,scale


def estimate(n,k,shared=True):
    # k=0 denotes a fresh funding decision per family.
    h = Q(3,4) if shared else Q(1)
    cost = 1+Q(12,1000)*Q(729,1000)
    rates = [Q(i,7)*Q(999,1000)/cost/h for i in (8,6)]
    # For k>0 count live pools. All-dead histories contribute zero.
    states = [(h,1)] if k==0 else [
        (Q(j,k),comb(k,j)*3**j) for j in range(1,k+1)]

    def visit(t,u,v,up):
        if not t:
            return u+v
        total = 0
        for i,j,w in ((u,v,3),(v,u,1)):
            x = branch(i,j,rates[0],up)
            y = branch(j,i,rates[1],up)
            for f,m in states:
                def thin(z):
                    return (z*f.numerator+(f.denominator-1 if up else 0))//f.denominator
                total += w*m*visit(t-1,thin(x),thin(y),up)
        return total

    den = 2*scale*4**((k+1)*n)
    lo,hi = (Q(visit(n,scale,scale,up),den) for up in (False,True))
    assert 0<=lo<=hi<=1 and hi-lo<Q(1,10**15)
    return lo,hi


def check():
    for n in (5,12):
        free = estimate(n,0,False)
        private = estimate(n,0)
        common = estimate(n,1)
        assert free[1]*Q(3,4)<=private[0]<private[1]<free[0]
        assert common[1]<private[0] and common[1]<=Q(3,4)**n
        print(n,"separate slots, family, one pool",*(float(x[0]) for x in (free,private,common)))
        if n==5:
            two,four = estimate(n,2),estimate(n,4)
            assert common[1]<two[0]<two[1]<four[0]<four[1]<private[0]
            print("two, four",float(two[0]),float(four[0]))
    for j in range(1,6):
        n = 4**j
        for k in (j,2*j):
            b = Q(1,4**k)
            assert 1-n*b<=(1-b)**n<=1/(1+n*b)


if __name__ == "__main__":
    check()
