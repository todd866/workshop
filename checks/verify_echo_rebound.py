"""State count for a shared centred correction on the 48-minute data."""
import sys
from itertools import product
from verify_echo_portability import observations, Q


def ray(y, lam):
    a,b,c = y
    return b+c-2*a+lam*(2*c-a-b)


def response(kernel, read):
    probs = (Q(1),Q(0),Q(0))
    ys, noise = [], Q(0)
    for _ in range(3):
        m = sum(p*x for p,x in zip(probs,read))
        ys.append(m)
        noise += sum(p*(x-m)**2 for p,x in zip(probs,read))
        probs = tuple(sum(p*w for p,w in zip(probs,col)) for col in zip(*kernel))
    return ys, noise


def check(fig,supp):
    data = {(e,j):y for (e,p,j),y in observations(fig,supp).items() if p==48}
    assert len(data)==8
    ids = [('11',0),('11',2),('47',3)]
    for i in range(3):
        a,b = data[ids[i]],data[ids[(i+1)%3]]
        determinants = [ray(a[:3],x)*ray(b[3:],y)-ray(a[3:],y)*ray(b[:3],x)
                        for x,y in product((-1,1),repeat=2)]
        assert min(determinants)>0
        print('minimum determinant',float(min(determinants)))
    kernel = [[Q(k,24) for k in row] for row in ((13,7,4),(7,13,4),(4,4,16))]
    assert all(sum(row)==1 and min(row)>0 for row in kernel)
    assert kernel==list(map(list,zip(*kernel)))
    a,v = response(kernel,(0,-160,244))
    b,w = response(kernel,(-2,14,-12))
    assert a+b==[0,-6,6,-2,1,1]
    assert sum(a)==sum(b)==0
    norm = sum(x*x for x in a+b)
    cross = min(2*sum(x*t for x,t in zip(y,a+b)) for y in data.values())
    variance = v+w
    step = Q(1,200)
    def gain(n,s):
        return s*cross-s*s*(norm+variance/n)
    cutoff = variance/(cross/step-norm)
    size = int(cutoff)+1
    assert gain(size-1,step)<=0<gain(size,step)
    best = cross/(2*(norm+variance))
    assert gain(1,best)>0
    dense_cutoff = cutoff
    assert size==3063
    for k in range(1,100):
        r = Q(k,100)
        P = ((0,1,0),(r,0,1-r),(0,1,0))
        mass = (r/2,Q(1,2),(1-r)/2)
        assert all(mass[i]*P[i][j]==mass[j]*P[j][i] for i,j in product(range(3),repeat=2))
        for i,j in product(range(3),repeat=2):
            if P[i][j]:
                assert abs(j-i)==1 and i+(2-i)==j+(2-j)
        m1,n1 = response(P,(0,-6,6/(1-r)))
        m2,n2 = response(P,(-2,1,(1+2*r)/(1-r)))
        assert m1+m2==a+b and n1+n2==45*r/(1-r)
        cutoff = (n1+n2)/(cross/step-norm)
        def wins(rule):
            return sum(mass[i]*P[i][j] for i,j in product(range(3),repeat=2)
                       if rule[i]==(j>i))
        rules = list(product((False,True),repeat=3))
        fixed = max(wins(u) for u in rules if u[0]==u[1]==u[2])
        phase = max(wins(u) for u in rules if u[0]==u[2])
        stock = max(wins(u) for u in rules)
        assert fixed==Q(1,2)
        assert stock-fixed==max(r,1-r)/2
        assert stock-phase==min(r,1-r)/2
        for e in (Q(0),Q(1,10),Q(1,4),Q(1,2)):
            noisy = max(sum(mass[i]*P[i][j]*(
                (1-e)*(u[i]==(j>i))+e*(u[2-i]==(j>i)))
                for i,j in product(range(3),repeat=2)) for u in rules)
            assert noisy-phase == max(Q(0),min(r,1-r)-e)/2
        if k in (10,50,90):
            print('return, copies, stock, phase',r,int(cutoff)+1,stock,phase)
    print('variance',variance,'cutoff',float(dense_cutoff),'size',size,
          'single optimum',float(best),'worst mean gain',float(gain(1,best)/6))


if __name__ == '__main__':
    check(*sys.argv[1:])
