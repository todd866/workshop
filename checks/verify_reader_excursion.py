"""One altered environment, one accepted edit, then the original task."""
from verify_reader_paths import Q,ps,qs,den,landscape,terminal
from verify_resource_window import mul

seed = 1<<15
target = 38504
base = Q(1,100)


def poly(m):
    p,q = Q(ps[m],den),Q(qs[m],den)
    a,b = Q(ps[seed],den),Q(qs[seed],den)
    A,B,C = (1-a)*(1-b), a+b-2*a*b, a*b
    U,V = [A-C,-2*C,-C],[2*A+B,2*B,B]
    fixed = mul(V,[1,p+q,p*q])
    rate = mul(U,[0,2-p-q,p+q-2*p*q])
    return [x+y for x,y in zip(fixed,rate,strict=True)]


def check():
    data,score,home = landscape(base,target)
    ends = terminal(home,False)
    assert ends(seed)=={seed}
    assert score(target)[0] > score(seed)[1] and score(seed)[0] > score(target+1)[1]
    cuts = {1:499999766604,8:39483897701,32:46994060639,64:39483897701,
            512:39483897701,1024:46994060639,4096:39483897701}
    moves = [seed^(1<<i) for i in range(16)]
    assert {z-seed for z in moves if data(z)[0]>0} == set(cuts)
    a,b = Q(ps[seed],den),Q(qs[seed],den)
    assert (1-a)*(1-b)*(1-2*base) > data(seed)[3]*20911**2
    for s,lo in cuts.items():
        z = seed+s
        assert data(z)[0]==2*data(seed)[0]
        coeff = [2*x-y for x,y in zip(poly(seed),poly(z),strict=True)]
        assert [x>0 for x in coeff]==[True,True,False,False,False] and all(coeff)
        for j in (lo,lo+1):
            h = Q(j,10**12)
            env,_,improves = landscape(h,target)
            _,A,_,C = env(seed)
            assert A>C and improves(seed,z,False)==(j>lo)
        assert ends(z)==({target+1} if s==1 else {target})
        # At h=1/2 the fixed-duration comparison is affine in L-1.
        p,q = Q(ps[z],den),Q(qs[z],den)
        assert (p+q-2*(a+b))*20910 > 2
        print(s,lo,lo+1,ends(z))


if __name__ == '__main__':
    check()
