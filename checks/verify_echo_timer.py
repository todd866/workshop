"""Exhaustive one-bit timer comparison with no prescribed action entries."""
from verify_echo_reopen import events,Q
from math import lcm


def balance(i, cost, initial=0):
    clock = i>>10
    state = initial
    val=0
    for tick,t in enumerate([Q(1,256),Q(625,4096)],1):
        state = clock*((i>>(8+state))&1)
        for (h,x,u),p in events(t):
            a = (i>>(4*state+2*u+x))&1
            val+=p*(24-Q(1+x+u,4)-10*((1-h)+int(h!=a))-cost*clock)/2
    return val


def certify(den, pay):
    scale=lcm(*(p.denominator for p in pay))
    w=[int(p*scale) for p in pay]
    assert scale == 4096 and min(w) > 0
    target={1446} if den==10000 else set(range(1024))
    bound,peak,count=share_bound(den,w,target,11)
    assert count == (1 if den==10000 else 64)
    assert bound > (Q(95,100) if den==10000 else Q(92,100))
    print(den,peak,scale,count,float(bound))


def share_bound(den,w,target,bits):
    """Exact lower bound for a positive landscape with single bit edits."""
    assert den>bits and len(w)==1<<bits and min(w)>0
    links=[[i^(1<<j) for j in range(bits)] for i in range(len(w))]
    peak=max(w[i] for i in target)
    core={i for i in target if w[i]==peak}
    low=peak*min(den-bits+sum(j in core for j in links[i]) for i in core)
    # The witness is checked against every column before returning.
    h=[0]*len(w)
    S=10**18
    for _ in range(100):
        for i in range(len(w)):
            if i in core:continue
            gap=low-w[i]*(den-bits)
            assert gap>0
            h[i]=((0 if i in target else 101*S//100)+w[i]*sum(h[j] for j in links[i]))//gap+1
        r=[low*h[i]-w[i]*((den-bits)*h[i]+sum(h[j] for j in links[i])) for i in range(len(w))]
        if all(i in target or a>=S for i,a in enumerate(r)):
            assert min(h)>=0 and min(r)<=0
            bound=Q(S,S-min(r))
            return bound,peak,len(core)
    raise AssertionError()


if __name__ == '__main__':
    pay=[balance(i,Q(1,4)) for i in range(2048)]
    assert max(pay[:1024]) == Q(65792,4096)
    assert max(pay) == Q(65898,4096)
    assert [i for i,x in enumerate(pay) if x == max(pay)] == [1446]
    assert 1446 == 1024+256+0b10100110
    fair=[(pay[i]+balance(i,Q(1,4),1))/2 for i in range(1024,2048)]
    assert max(fair) == max(pay[:1024])-Q(1,4)
    certify(10000,pay)
    certify(1000,pay)
