"""Exact unilateral improvement graph for one direction of a two-reader exchange."""
from verify_reader_overlap import Q, moments

z = moments(exact_pair=True)


def law(s):
    x,y = z[(1,0),s],z[(2,0),s]
    return y,x-y,x-y,1-2*x+y


p,t = law(0),law(1)
assert min(p+t) > 0 and sum(p) == sum(t) == 1
partner = z[(1,0),0]-z[(1,0),1]
rate = (p[1]+p[3]+t[1]+t[3])/2


def bit(mask,i):
    return (mask >> i) & 1


def reading(leak,s,r,send,listen,law0=p,law1=t):
    # The reader uses its own flag first, then the other member's message.
    contrast = 0
    for i in range(4):
        a,b = divmod(i,2)
        m = 1 if bit(s,b) else b*leak
        contrast += (law1[i]-law0[i])*((1-m)*bit(r,2*a)+m*bit(r,2*a+1))
    value = contrast*partner/4
    cost = send*((1-rate)*bit(s,0)+rate*bit(s,1))
    return value,cost,listen*(r not in (0,3,12,15))


def game(leak,share,send=Q(1,10**8),listen=Q(4,10**13)):
    def pay(s,r):
        value,cost,charge = reading(leak,s,r,send,listen)
        return share*value-cost,(1-share)*value-charge

    scores = {(s,r):pay(s,r) for s in range(4) for r in range(16)}
    def edges(k):
        s,r = k
        return [(i,j) for i,j in scores if
                (j == r and scores[i,j][0] > scores[k][0]) or
                (i == s and scores[i,j][1] > scores[k][1])]
    seen = set()
    todo = [(0,12)]
    while todo:
        k = todo.pop()
        if k not in seen:
            seen.add(k)
            todo.extend(edges(k))
    ends = sorted(k for k in seen if not edges(k))
    stable = sorted(k for k in scores if not edges(k))
    if share:
        # A strict improvement in one role must increase this potential.
        # Check acyclicity directly as an independent control.
        left = set(scores)
        while left:
            terminal = {k for k in left if left.isdisjoint(edges(k))}
            assert terminal
            left -= terminal
    print(leak,share,len(seen),ends,stable)
    return ends,stable


if __name__ == '__main__':
    gain = (t[1]-p[1])*partner/4
    low = Q(4,10**13)/(Q(3,4)*gain)
    high = 1-rate*Q(1,10**8)/(Q(1,4)*gain)
    print(float(rate),float(gain),float(low),float(high))
    assert 0 < low < Q(1,2) < high < 1
    silent,cue,active = (0,12),(0,14),(2,14)
    assert game(Q(0),Q(1,4)) == ([silent],[silent,active])
    assert game(Q(1,2),Q(1,4)) == ([active],[active])
    assert game(Q(1),Q(1,4)) == ([cue],[cue])
    assert game(Q(1,2),Q(0)) == ([cue],[cue])
    assert game(Q(1,2),Q(1,2)) == ([silent],[silent,active])
