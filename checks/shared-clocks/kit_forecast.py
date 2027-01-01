"""A local trace of the last solo receipt, without advance handshakes."""
from kit_game import certificate, F, product

def contact(x,i,types):
    j=(i+1)%3
    # ±2 means empty with a warning on the indicated side.
    a,b=[v if abs(v)<2 else 0 for v in (x[i],x[j])]
    u=int(a<1 and x[i]!=2)
    v=int(b>-1 and x[j]!=-2)
    y=list(x)
    y[i]=2 if types[i] and u and not v and a==-1 else a+u
    y[j]=-2 if types[j] and v and not u and b==1 else b-v
    row=[0]*12
    for k,t in ((i,u),(j,v)):
        row[4*k:4*k+4]=[t,int(u+v==2),int(t and u+v==1),int(not t and u+v==1)]
    return tuple(y),row

if __name__=='__main__':
    rates={}
    count=0
    for types in product((0,1),repeat=3):
        n,rows=certificate(types,contact)
        count+=n
        for t,(d,p,a,z) in zip(types,rows):
            assert d==p+a
            w=p/4-a/2
            assert rates.setdefault((sum(types),t),w)==w
    assert min(rates.values())>F(1,10000)
    assert rates[1,1]==F(37,1089) and rates[0,0]==F(7,225)
    assert rates[3,1]-rates[0,0]==-F(2024,2791575)
    gaps=[rates[i+1,1]-rates[i,0] for i in range(3)]
    assert gaps==[F(26,9075),F(305962159,125448652725),F(3113829494,1543578282009)]
    def gain(p):
        return ((1-p)**2*gaps[0]+2*p*(1-p)*gaps[1]+p**2*gaps[2])/4-3*F(2024,2791575)/4-F(1,10000)
    lo,hi=F(0),F(1)
    for _ in range(24):
        m=(lo+hi)/2
        if gain(m)>0: lo=m
        else: hi=m
    assert gain(lo)>0>gain(hi)
    print(count*12,"gain equations",rates,"root bracket",float(lo),float(hi))
