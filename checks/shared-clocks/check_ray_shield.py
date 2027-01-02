"""Exact sign-channel decision and energy checks, standard library Python 3."""
from fractions import Fraction as Q
from math import comb
from itertools import product

def err(m,p):
    return sum(comb(m,j)*p**j*(1-p)**(m-j)*
               (1 if 2*j>m else Q(1,2) if 2*j==m else 0)
               for j in range(m+1))

def gain(r,p):
    return comb(2*r+1,r)*(p*(1-p))**(r+1)*(1-2*p)

def check(m):
    # Uniform source and p=1/4. Joint weights of each signed word.
    optimal=correct=0
    power=0
    for z in product((-1,1),repeat=m):
        pos=(m+sum(z))//2
        a,b=3**pos,3**(m-pos)
        optimal+=max(a,b)
        correct+=a if sum(z)>=0 else b
        c=Q(sum(z),m)
        assert (1+c)**2/2>Q(1,2) if c>0 else (1+c)**2/2<=Q(1,2)
        assert c*c + 4*Q(pos*(m-pos),m*m)==1
        power+=a*(1+c)**2/2+b*(1-c)**2/2
    assert Q(optimal,2*4**m)==Q(correct,2*4**m)==1-err(m,Q(1,4))
    assert power/(2*4**m)==(1+Q(1,4)+Q(3,4*m)+1)/2

def pool():
    # Two primary paths each, one shared spare, independent fair arbitration.
    for x,y in product((-1,1),repeat=2):
        bad=[0,0]
        for z in product((-1,1),repeat=5):
            w=3**z.count(1)
            requests=[i for i in range(2) if z[2*i]!=z[2*i+1]]
            for coin in (0,1):
                use=requests[0] if len(requests)==1 else coin if requests else None
                for i,s in enumerate((x,y)):
                    out=s*(z[4] if i==use else z[2*i])
                    bad[i]+=w*(out!=s)
        assert all(Q(t,2*4**5)==Q(1,4)-Q(39,512) for t in bad)
    print("pooled routing checked")

def main():
    pool()
    for m in range(1,14):
        check(m)
    for p in [Q(1,10),Q(1,4),Q(49,100)]:
        for r in range(32):
            m=2*r+1
            assert err(m,p)==err(m+1,p)
            assert err(m,p)-err(m+2,p)==gain(r,p)
            assert gain(r+1,p)<gain(r,p)
    for q,winner in [(Q(0),7),(Q(1,4),3),(Q(1,3),1),(Q(1,2),1)]:
        def pay(m):
            return 1-q-(1-2*q)*err(m,Q(1,4))-Q(m,64)
        top=max(map(pay,range(1,65)))
        best=[m for m in range(1,65) if pay(m)==top]
        print(q,best,top)
        assert best==([1,3] if q==Q(1,3) else [winner])
    print("all exact checks passed")

if __name__=="__main__":
    main()
