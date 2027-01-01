"""Recheck every equation of a killed Markov walk with integer residuals."""
from fractions import Fraction as F
from kit_harvest import matrix

SCALE = 10**20


def certificate(n, q, h):
    """Eliminate each leaf before its parent. Round only on back substitution."""
    b = 2*n+2
    rows = matrix(n,q)
    diag = {s:b+h*(b-r[s]) for s,r in rows.items()}
    rhs = {s:F(b*(s[0]-1+s[1]),n) for s in rows}
    parent = {(m,i): ((m,i-1) if i else (m-1,0))
              for m,i in rows if (m,i) != (1,0)}
    for s in reversed(parent):
        p = parent[s]
        assert diag[s] > 0
        factor = F(h*rows[p][s],diag[s])
        diag[p] -= factor*h*rows[s][p]
        rhs[p] += factor*rhs[s]
    root = (1,0)
    assert diag[root] > 0
    y = {root:int(SCALE*rhs[root]/diag[root])}
    for s,p in parent.items():
        y[s] = int((SCALE*rhs[s]+h*rows[s][p]*y[p])/diag[s])
    return y


def verify(n, q, h, y):
    """Build the neighbours again. A largest error is bounded by max residual/B."""
    b = 2*n+2
    worst = 0
    for m in range(1,n+1):
        for i in range(m+2):
            u = y[m,i]
            lap = 0
            if i < m+1:
                lap += q*(u-y[m,i+1])
            if i:
                lap += u-y[m,i-1]
            elif m > 1:
                lap += u-y[m-1,0]
            if i == 0 and m < n:
                lap += q*(n-m)*(u-y[m+1,0])
            residual = n*(b*u+h*lap)-b*SCALE*(m-1+i)
            worst = max(worst,abs(residual))
    err = F(worst,n*b*SCALE)
    mid = F(y[1,0],SCALE)
    return mid-err, mid+err


def check():
    n = 48
    for h, lower, upper in [(1,-1,30), (n,99,101), (n**3,42,45), (n**5,113,116)]:
        plain, tag = (verify(n,q,h,certificate(n,q,h)) for q in (1,2))
        lo, hi = tag[0]-plain[1], tag[1]-plain[0]
        assert F(lower,1000) < lo <= hi < F(upper,1000)
        left, right = F(99,100)*lo-F(9,100), F(99,100)*hi-F(5,100)
        if h in (n,n**5):
            assert left > F(1,200)
        else:
            assert right < -F(1,200)
        print(h, *(f'{float(v):.9f}' for v in [plain[0],tag[0],lo,hi,left,right]))
        broken = certificate(3,1,h)
        broken[1,0] += SCALE
        assert verify(3,1,h,broken)[1]-verify(3,1,h,broken)[0] >= 2
    print('four uniform signs and four damaged certificates checked')


if __name__ == '__main__':
    check()
