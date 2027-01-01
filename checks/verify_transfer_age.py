"""Two ages of an equally full pool. Exact release-count decisions."""
from fractions import Fraction as Q
from math import comb


def score(n,a,b,d):
    """p_recent=a/d, p_old=b/d. Correct decision pays one."""
    early = [comb(n,k)*a**k*(d-a)**(n-k) for k in range(n+1)]
    late = [comb(n,k)*b**k*(d-b)**(n-k) for k in range(n+1)]
    assert sum(early)==sum(late)==d**n
    cutoff = next((k for k in range(n+1) if late[k]>early[k]),n+1)
    correct = sum(early[:cutoff])+sum(late[cutoff:])
    assert correct == sum(map(max,early,late))
    return Q(correct,2*d**n),cutoff,Q(n*(a+b),2*d)


def model(n,t,s,low=1,high=8):
    return score(n,high*s*s-(high-low)*s*t,high*s*s-(high-low)*t*t,16*s*s)


if __name__ == "__main__":
    for t in range(65):
        assert model(8,t,64,8,8)[0] == Q(1,2)
        a,_,_ = model(1,t,64)
        assert a == Q(1,2)+Q(7*t*(64-t),32*64**2)

    for n in (1,4,16,64,128):
        p,k,r = model(n,1,2)
        print("half",n,k,float(p),float(r))


def shared(n,t,s):
    fresh = [comb(n,k)*15**(n-k) for k in range(n+1)]
    mature = [comb(n,k)*8**n for k in range(n+1)]
    recent = [s*t*f+(s*s-s*t)*m for f,m in zip(fresh,mature)]
    older = [t*t*f+(s*s-t*t)*m for f,m in zip(fresh,mature)]
    return Q(sum(map(max,recent,older)),2*s*s*16**n)


if __name__ == "__main__":
    grid = []
    for t in range(65):
        for n in range(1,129):
            p,k,r = model(n,t,64)
            coupled = shared(n,t,64)
            assert coupled <= Q(5,8)
            if n==1:
                assert coupled==p
            if n==128 and t==32:
                print("shared at half",float(coupled))
            grid.append((p,n,t,k,r))

    for fee in (Q(0),Q(1,1000),Q(1,100),Q(1,10),Q(1)):
        best = (Q(1,2),0,0,0,Q(0))
        for p,n,t,k,r in grid:
            if p-fee*r>best[0]:
                best = (p-fee*r,n,t,k,r)
        net,n,t,k,r = best
        print("fee, n, t/64 numerator, cutoff, expected released, net",
              fee,n,t,k,float(r),float(net),flush=True)
