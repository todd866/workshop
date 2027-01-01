"""Quadratic coefficients of the full frequency-dependent update."""
from verify_echo_sponsor import game,Q


class Jet:
    """Exact arithmetic modulo e^3, coefficients in increasing order."""
    def __init__(self,a=0,b=0,c=0):
        self.a,self.b,self.c=map(Q,(a,b,c))

    def __add__(self,y):
        if not isinstance(y,Jet):
            y=Jet(y)
        return Jet(self.a+y.a,self.b+y.b,self.c+y.c)

    __radd__=__add__

    def __mul__(self,y):
        if not isinstance(y,Jet):
            y=Jet(y)
        return Jet(self.a*y.a,self.a*y.b+self.b*y.a,
                   self.a*y.c+self.b*y.b+self.c*y.a)

    __rmul__=__mul__

    def inverse(self):
        a,b,c=self.a,self.b,self.c
        return Jet(1/a,-b/a**2,b*b/a**3-c/a**2)


def update(x,m,W,r):
    weights=[f*(W+sum(y*g for y,g in zip(x,row))) for f,row in zip(x,m)]
    normal=sum(weights).inverse()
    a,b,c,d=[w*normal for w in weights]
    # Sample gate and memory traits from the two parent marginals.
    y=[(1-r)*f+r*g for f,g in zip((a,b,c,d),
       ((a+b)*(a+c),(a+b)*(b+d),(c+d)*(a+c),(c+d)*(b+d)))]
    s=sum(y)
    assert (s.a,s.b,s.c)==(1,0,0)
    return y


if __name__ == "__main__":
    W=2**44-3378606768128
    for cost in (800000000,900000000,1000000000):
        m=game(cost)
        b,c,d=[(W+m[i][0])/W for i in (1,2,3)]
        assert 0<b<1 and 0<c<1<d
        limit=1-1/d
        print(cost,limit,float(limit))
        for r in (0,limit/2,limit,2*limit,Q(1,2),1):
            u,v=b*c,(1-r)*d
            assert (v>1)==(r<limit)
            x=[Jet(1,-2),Jet(0,1),Jet(0,1),Jet()]
            z=0
            for n in range(1,13):
                x=update(x,m,W,r)
                z=v*z+r*u**n
                assert (x[1].b,x[2].b)==(b**n,c**n)
                assert (x[3].a,x[3].b,x[3].c)==(0,0,z)
                assert (v-u)*z==r*u*(v**n-u**n)
                assert (z>0)==(r>0)

def check_long():
    W=2**44-3378606768128
    m=game(900000000)
    A,B,G=float(-m[1][0]/W),float(m[0][2]/W),float((m[3][0]+900000000)/W)
    P,S=float(1+m[2][0]/W),float(1+m[3][0]/W)
    finals=[]
    for r in (0,(1-1/S)/2,2*(1-1/S)):
        b,c,d=0.01,0.01,0.
        for t in range(1,3000001):
            x=c+d
            a=(1-b-x)*(1+B*x)
            b*=1-A+(A+G)*x
            c*=P
            d*=S
            z=a+b+c+d
            shift=r*(b*c-a*d)/(z*z)
            b,c,d=b/z-shift,c/z-shift,d/z+shift
            if t in (100000,1000000,3000000):
                assert min(b,c,d,1-b-c-d)>=0
                print(r,t,d,c+d)
        finals.append(d)
    assert finals[0]==0 and 0.071<finals[1]<0.072 and finals[2]<1e-12


if __name__ == "__main__":
    check_long()
