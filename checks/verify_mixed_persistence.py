"""Uniform bounds on the frequency-dependent four-neighbour patch map."""
from math import comb, isqrt
from verify_local_contest import setup, col, other, Q

a,b = Q(1,2**26),Q(1,2)
P,S,T,cost = setup(Q(2,10000000),Q(25,10000000))
C = tuple(p-25*c for p,c in zip(P,cost))


def split(n,p,i):
    return comb(n,i)*p**i*(1-p)**(n-i)


def flow(j):
    # j contributing families out of five, count each cross-pair once.
    return sum((split(j,a,i)*split(5-j,b,h)*Q(2*i*h,2*(i+h)-1)
               for i in range(1,j+1) for h in range(1,6-j)),Q(0))


def patch(payer,others,k,model=(C,S,T)):
    C,S,T = model
    j = others+int(payer)
    t = -flow(j)/j if payer else flow(j)/(5-j)
    x = C if payer else S
    D = [(j*col(C,i)+(5-j)*col(S,i))/5 for i in range(2)]
    return tuple((v+t*T[i])/(1+k*D[i%2]) for i,v in enumerate(x))


def weights(m):
    x,y,z,w = m
    d = (x-w)**2+4*y*z
    root = Q(isqrt(d*10**80 // 1),10**40)
    return (Q(1),(w-x+root)/(2*z))


def certificate(payer,k):
    # l is the count of neighbours of the rare type in either comparison.
    def bounds(focal):
        ms = [patch(focal,l if payer else 4-l,k) for l in range(5)]
        w = weights(ms[0])
        assert min(w) >= Q(9,10) and max(w) <= Q(11,10)
        assert all(min(m) >= Q(1,100000) and all(Q(9,10) <= col(m,i) <= 2 for i in range(2))
                   for m in ms)
        return [[(m[i]+w[1]*m[i+2])/w[i] for i in range(2)] for m in ms]
    X,Y = bounds(payer),bounds(not payer)
    low,high = min(X[0]),max(Y[0])
    gap = low-high
    loss = low-min(map(min,X))+max(map(max,Y))-high
    assert gap > 0 and loss > 0
    p = min(Q(1),gap/(8*loss))
    assert 8*p*loss <= gap
    floor = p/4000000
    assert floor > (Q(3,10**9) if k == Q(1,100) else Q(5,10**14))
    print("payer" if payer else "rival",float(k),"gap",float(gap),
          "eventual frequency floor",float(floor))


if __name__ == '__main__':
    assert flow(1) == a*other(4,b) and flow(4) == b*other(4,a)
    for k in (Q(149,10**6),Q(1,100),Q(33560,10**6)):
        for payer in (True,False):
            certificate(payer,k)
