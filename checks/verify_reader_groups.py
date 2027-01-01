"""Conditional independence, equal group size and a single any-hit report."""
from verify_reader_founder import Q, seed, edited, empty_flags, scale
from verify_shared_reader import power, scale as unit


def check(n,h,L,g):
    def pair(rule):
        for last in empty_flags(rule,h,L,n):
            pass
        return last
    x,y = pair(seed)
    u,v = pair(edited)
    assert 0 < v < v+n < u < u+n < y < y+n < x < x+n < scale
    assert (v+n)*(x+n) < u*y
    assert u-v-n > x-y+n  # uniform spokesperson favours every replacement

    def product(a,b,j):
        return (power(a,g-j,scale)[0]*power(b,j,scale)[0],
                power(a+n,g-j,scale)[1]*power(b+n,j,scale)[1])

    def contrast(j):
        a,b = product(x,u,j)
        c,d = product(y,v,j)
        assert a > d
        return a-d,b-c

    values = [contrast(j) for j in range(g+1)]
    best = max(range(g+1), key=lambda j: values[j][0])
    for j in range(g):
        a,b = (j,j+1) if j < best else (j+1,j)
        assert values[a][1] < values[b][0]
    assert values[0][1] < values[g][0] or values[g][1] < values[0][0]
    # A fixed all-resident partner pool. Each member receives the decision payoff.
    # Charge the entire edit price to the new adopter, without sharing costs.
    if n == 100 and g in (1,10):
        a,b = values[0]
        for (l,r),(s,t) in zip(values,values[1:]):
            if g == 1:
                assert b*(t-l)*10**12 < 2*4*unit**4
            else:
                assert a*(s-r)*10**12 > 10*4*unit**4
    if n == 100 and g == 50:
        assert values[0][1]*(values[50][1]-values[49][0])*10**12 < 8*4*unit**4
    print(h,n,g,best,*(round(values[j][0]/unit**2,12) for j in (0,best,g)))
    return best


if __name__ == '__main__':
    for n,rows in [(100,{1:1,2:2,5:5,10:10,50:50,100:3,200:0,1000:0}),
                   (10000,{1:1,2:0,5:0,10:0,20:0})]:
        for g,winner in rows.items():
            assert check(n,Q(1,25),Q(10130496,1000),g) == winner
