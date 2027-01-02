"""Independent exact solution of the 21 transient first-step equations."""
from fractions import Fraction as F


def scores(a,b,c,d,k):
    m = 840*a+40*(b+c-a)*(k-1)+(d-2*b)*(k-1)*(k-2)
    s = 40*(c-a)*k+(d-2*b)*k*(k-1)
    return m,s


def solve(params,L,E):
    # Solve f[k] = up*f[k+1] + stay*f[k] + down*f[k-1].
    # Eliminate from the zero boundary to get f[k] = factor[k]*f[k+1].
    factor = [F(0)]
    rates = []
    for k in range(1,22):
        m,s = scores(*params,k)
        odds = F(2)**(L*(m-s))
        move = F(k*(22-k),22**2)
        down = move/(1+odds)
        up = move-down
        stay = 1-move
        assert min(up,down,stay)>0
        rates.append((up,down,stay))
        factor.append(up/(1-stay-down*factor[-1]))
    f = [F(0)]*22+[F(1)]
    for k in range(21,0,-1):
        f[k] = factor[k]*f[k+1]
    for k,(up,down,stay) in enumerate(rates,1):
        assert f[k]==up*f[k+1]+down*f[k-1]+stay*f[k]
        assert 0<f[k]<1
    w = scores(*params,22)[0]
    actual = F(2)**(E*w)*f[1]/(1-f[21])
    a,b,_,_ = params
    assert actual==F(2)**(L*840*(22*a+11*b)+(E-L)*w)
    return actual,f[1]


assert solve((0,0,0,0),1,1)==(1,F(1,22))
for case in [(0,1,-2,0),(1,-2,1,-1),(-1,1,0,2),(0,-1,3,1)]:
    for l,e in [(1,1),(1,2),(2,1)]:
        solve(case,l,e)
case = (0,1,-12,0)
assert solve(case,1,1)[0]>1>solve(case,1,2)[0]
print("15 exact tridiagonal solves passed")
