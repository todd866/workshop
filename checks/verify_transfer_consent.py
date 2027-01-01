"""Independent claim-wise verification of bilateral participation incentives."""
from fractions import Fraction as Q
from verify_transfer_ration import distribution, kernels


def table(p,n,b):
    assert sum(p)==n
    # P keeps private stock, T always joins, F joins only in the middle band.
    def offer(x):
        return (False,True,b<x<=2*b)
    out = [[0]*3 for _ in range(3)]
    for x,u in enumerate(p):
        if not u:
            continue
        for y,v in enumerate(p):
            if not v:
                continue
            pay = int(x<=2*b)+int(x<=2*b-(y if y<=2*b else 0))
            for i,a in enumerate(offer(x)):
                for j,d in enumerate(offer(y)):
                    out[i][j] += u*v*(pay if a and d else 2*int(x<=b))
    out = [[Q(w,2*n*n) for w in row] for row in out]
    s = Q(sum(p[:b+1]),n)
    m = Q(sum(p[b+1:2*b+1]),n)
    r = Q(sum(p[x]*sum(p[b+1:2*b-x+1]) for x in range(min(b+1,len(p)))),n*n)
    h = m*m/2
    loss = (s*m-r)/2
    g = h+m*(1-s-m)+r
    assert out == [[s]*3,[s,s+g,s+h-loss],[s,s+g+loss,s+h]]
    return s,m,g,h,loss


def trajectory(s,m,g,h,l,c):
    # Order P,T,F. Bound each positive product before normalising.
    pay = [[s]*3, [s-c,s+g-c,s+h-l-c], [s-c*m,s+g+l-c*m,s+h-c*m]]
    assert all(0 < w <= 1 for row in pay for w in row)
    scale = 10**400
    low = high = [scale//100,98*scale//100,scale//100]
    for t in range(401):
        if t in (0,10,20,30,50,100,200,400):
            assert max(b-a for a,b in zip(low,high))*10**10 < scale
            print(t,*(round(float(Q(x,scale)),7) for x in low))
        def mass(v):
            return [x*sum(w*y for w,y in zip(row,v)) for x,row in zip(v,pay)]
        a,b = mass(low),mass(high)
        low = [scale*x//sum(b) for x in a]
        high = [-(-scale*x//sum(a)) for x in b]


def check():
    rows = kernels()
    p,n = distribution(rows,(0,0),12,0,1,252)
    for b in (9,18,27,36,45,54,72,90):
        s,m,g,h,l = table(p,n,b)
        print(b,*(round(float(x),8) for x in (s,m,s+g,s+h,l,g,m/2)))
    s,m,g,h,l = table(p,n,36)
    c = Q(23,100)
    assert m/2 < c < g and s > c and 0 < g+l-h
    assert h-c*m+(g+l-h)/100 < -Q(1,500)
    assert c*(1-m)>Q(128,1000)
    trajectory(s,m,g,h,l,c)
    for c in (Q(1,100), Q(1,10),c):
        print("cost",c,*(float(x) for x in (c/g,2*c/m,l+c*(1-m),s+g-c,s+h-c*m)))


if __name__ == "__main__":
    check()
