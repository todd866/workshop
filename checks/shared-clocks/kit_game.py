"""Exact time-average certificates for individual and collective rewards."""
from fractions import Fraction as F
from itertools import product

def step(x,i,strict):
    j=(i+1)%3
    a,b=x[i]<1,x[j]>-1
    u=int(a and (b or not strict[i]))
    v=int(b and (a or not strict[j]))
    y=list(x)
    y[i]+=u
    y[j]-=v
    row=[0]*12
    for k,t in ((i,u),(j,v)):
        row[4*k:4*k+4]=[t,int(u+v==2),int(t and u+v==1),int(not t and u+v==1)]
    return tuple(y),row

def certificate(strict, transition=step, initial=(0,0,0)):
    states=[initial]
    for x in states:
        for i in range(3):
            y,_=transition(x,i,strict)
            if y not in states:
                states.append(y)
    n=len(states)
    # Unknowns: gain and the biases (empty state fixed at zero).
    mat=[]
    for k,x in enumerate(states):
        row=[0]*(n+12)
        row[k]=3
        row[0]=3
        for i in range(3):
            y,r=transition(x,i,strict)
            j=states.index(y)
            if j:
                row[j]-=1
            for l,t in enumerate(r):
                row[n+l]+=t
        mat.append(list(map(F,row)))
    original=mat[:]
    for i in range(n):
        j=next(j for j in range(i,n) if mat[j][i])
        mat[i],mat[j]=mat[j],mat[i]
        mat[i]=[a/mat[i][i] for a in mat[i]]
        for j in range(n):
            if i!=j and mat[j][i]:
                mat[j]=[a-mat[j][i]*b for a,b in zip(mat[j],mat[i])]
    for row in original:
        for k in range(12):
            assert sum(a*mat[j][n+k] for j,a in enumerate(row[:n]) if a)==row[n+k]
    return n,[tuple(mat[0][n+4*k:n+4*k+4]) for k in range(3)]

def payoff(row, share):
    d,p,s,z=row
    assert d==p+s
    return d-p/2-share*s-(1-share)*z

def hidden_contacts():
    # Between local contacts the unseen edge can succeed at most twice.
    ready=F(0)
    for gaps in product(range(3),repeat=3):
        x=(0,0,0)
        prob=F(1)
        for i,g in zip((0,2,None),gaps):
            prob*=(F(2,3),F(2,9),F(1,9))[g]
            for _ in range(g):
                x,_=step(x,1,(1,1,1))
            if g==2:
                assert step(x,1,(1,1,1))[0]==x
            if i is not None:
                x,r=step(x,i,(1,1,1))
                assert r[1]==1
        assert x[0]==0 and (x[1]>-1)==any(gaps)
        ready+=prob*(x[1]>-1)
    assert ready==F(19,27)
    print("27 gap classes, readiness",ready)

if __name__=='__main__':
    hidden_contacts()
    rates={}
    count=0
    for types in product((0,1),repeat=3):
        n,rows=certificate(types)
        count+=n
        for t,row in zip(types,rows):
            assert rates.setdefault((sum(types),t),row)==row
    print(count,"reachable profile-states,",12*count,"gain equations")
    for key,row in sorted(rates.items()):
        print(key,*row)
    for share,target in [(F(1,2),[-F(36,775),-F(143,3075),-F(4,99)]),
                         (F(1),[F(8,2325),F(18,6355),F(34,4059)])]:
        w={k:payoff(v,share) for k,v in rates.items()}
        assert min(w.values())>0
        assert w[3,1]-w[0,0]==F(32,2475)
        assert [w[i+1,1]-w[i,0] for i in range(3)]==target
        print("recipient share",share,"gaps",*target)
