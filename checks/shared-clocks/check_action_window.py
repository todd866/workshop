"""Layer calculation checked against explicit bit amplitudes for small clocks."""
from math import comb, exp, fsum, lgamma, log, pi, sin, sqrt


def model(g,m):
    assert 1 <= m <= g+1 and (g+1-m)%2 == 0
    a = (g+1-m)//2
    x = [sqrt(2/(m+1))*sin((i+1)*pi/(m+1)) for i in range(m)]
    assert abs(fsum(t*t for t in x)-1) < 1e-12
    bias = 2*fsum(sqrt((g-a-i)*(a+i+1))*x[i]*x[i+1] for i in range(m-1))/g
    def weight(k):
        return exp(lgamma(g+1)-lgamma(k+1)-lgamma(g-k+1)-g*log(2))
    joint = fsum(t*sqrt(weight(a+i)) for i,t in enumerate(x))**2
    if g <= 12:
        def amp(y):
            k = y.bit_count()
            return x[k-a]/sqrt(comb(g,k)) if a <= k < a+m else 0
        for j in (0,1):
            u = [amp(y)*(-1)**(j*y.bit_count()) for y in range(1<<g)]
            for b in range(g):
                observed = (-1)**j*fsum(t*u[y^(1<<b)] for y,t in enumerate(u))
                assert abs(observed-bias)<1e-12
            full = fsum(t*(-1)**(j*y.bit_count()) for y,t in enumerate(u))**2/(1<<g)
            assert abs(full-joint)<1e-12
    if g%2 == 0:
        assert joint <= m/sqrt(g+1)+1e-10
    return (1+bias)/2, joint


if __name__ == "__main__":
    for g in range(1,13):
        for m in range(g+1,0,-2):
            model(g,m)
    for g in (100,10000,1000000):
        print(g,model(g,15))
    p,q = model(1000000,15)
    assert p > .99 and q < .015
