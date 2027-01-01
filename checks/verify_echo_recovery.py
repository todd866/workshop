"""Matched supply shocks and a separate two-event timing control."""
from fractions import Fraction as Q
from verify_defensive_echo import step


def update(m,b,scarce):
    f = step(Q(9,10),m)
    x = f/2 if scarce else 0
    return f-x,2*(1-x)*b*(6+3*b-4*b*b)/13


def paired():
    for g in range(4):
        m,b = Q(7,8),Q(1,2)
        schedule = [1]+[0]*g+[1]+[0]*(3-g)
        for j,scarce in enumerate(schedule):
            m,b = update(m,b,scarce)
            if j == g+1:
                post = b
        assert post != Q(1,4) and b != Q(1,4)
        assert (b > Q(1,4)) == (post > Q(1,4)) == (g>=3)
        print('gap, immediate, common endpoint',g,float(post),float(b))


def train(h):
    ml = mh = Q(7,8)
    bl = bh = Q(1,2)
    scale = 10**30
    for i in range(64):
        scarce = i%(2*h)<h
        # More activity reduces phase bias during a scarce round.
        l,upper = update(ml,bh,scarce)
        u,lower = update(mh,bl,scarce)
        ml,bl = (Q(v*scale//1,scale) for v in (l,lower))
        mh,bh = (Q(-(-v*scale//1),scale) for v in (u,upper))
        assert 0 <= ml <= mh <= 1 and 0 <= bl <= bh <= 1
    return bl,bh


def rates(h,p):
    q = (1-p)**h
    v = h*p*(1-p)**(h-1)
    return (1-q)**2/(2*h),(1-q)*(1-q-v)/(2*h)


def peaks(periods,p):
    return tuple(max(periods,key=lambda h: rates(h,p)[i]) for i in (0,1))


if __name__ == '__main__':
    paired()
    grid = [1,2,4,8,16,32]
    scores = [train(h) for h in grid]
    print('supply only',*[float(x[0]) for x in scores])
    assert all(a[0]>b[1] for a,b in zip(scores,scores[1:]))
    for p in (Q(1,4),Q(27,100),Q(3,10)):
        print(p,peaks(grid,p),peaks(range(1,65),p))
        assert peaks(grid,p) == (4,8)
    for h in grid:
        print(2*h,*map(float,rates(h,Q(1,4))))
    matches = [i for i in range(1,100) if peaks(grid,Q(i,100)) == (4,8)]
    print('matching grid',matches)
