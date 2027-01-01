"""Expected total net accuracy under uniform matching and fixed entry prices."""
from verify_echo_report_window import Q, eta, p, m
from itertools import product

A, B, G, fee = 225605619, 778567680, 1022633676, 900000000
K = G+A-B
J = A+B-fee
baseline = 50*(B-fee-A)+2500*Q(G+A,99)
eps = Q(1,50000)
H = 1+eps
T = 20000


def score_check():
    # Direct sampling without replacement for each focal type.
    def direct(counts):
        return sum(counts[i]*(counts[j]-int(i==j))*m[i][j]
                   for i,j in product(range(4),repeat=2))/99
    for x in range(101):
        for n,d in product({0,100-x},{0,x}):
            score = (baseline+J*(x-50)-Q(G+A,99)*(x-50)**2
                     +(G-B)*d+(A-Q(K*x,99))*n)
            assert score == direct((n,100-x-n,x-d,d))


def fixed(k):
    a = Q(100-k,100)
    b = a*a-a/100
    mean = (100*eps+Q(50,T))/(1-a)
    variance = (25*a+b*(101*100*eps+Q(45,10))+Q(2500,T))/(1-b)
    passive = (eta+Q(100,T))/(1-a*H)
    return -J*mean-Q(G+A,99)*variance-(Q(100*K,99)-A)*passive


def adaptive():
    a = Q(94,100)
    b = a*a-a/100
    joint = eta/(1-Q(98,100)*H)
    passive = (eta+Q(100,T))/(1-Q(98,100)*H)
    assert 10*(1-p)*joint < Q(33,1000)
    mean = (100*eps+2*Q(33,1000))/(1-a)
    variance = (25*a-b*100*100*eps-Q(2500,T))/(1-b)
    return J*mean-Q(G+A,99)*variance+(G-B)*joint+A*passive


if __name__ == "__main__":
    score_check()
    assert J > 0 and G>B and 100*K > 99*A
    assert max(Q(3,10)*abs(m[i][j]-m[j][i])/(2**44+fee)
               for i,j in product(range(4),repeat=2)) < eps
    upper = adaptive()
    assert upper < -2148*10**6
    assert fixed(8) > -2118*10**6 and fixed(2) > -7513*10**6
    for k,price in ((8,10**7),(2,1400*10**6)):
        assert fixed(k)-k*price > upper-Q(5868,1000)*price
        print("fixed", k, "lower above narrow copier", float(baseline+fixed(k)))
    print("adaptive upper above narrow copier", float(baseline+upper))
