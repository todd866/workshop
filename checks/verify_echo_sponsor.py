"""Pair payoffs from gate passage and the exact two-exchange kernel."""
from verify_echo_gates import passage, losses, Q
from verify_echo_relocation import relocate
from verify_echo_continuity import rows,product


def menu(wide):
    p,j=passage(1,Q(5,16) if wide else Q(5,8),wide)
    start,_=relocate(p,j)
    def paths(i):
        r,old=divmod(i,4)
        for s in range(4):
            d=(s^old).bit_count()
            for target,weight in rows[4*r+s]:
                y,end=divmod(target,4)
                yield r,s,end,2*int(end==0)+y,weight*13**d*19**(2-d)
    kernel=[list(paths(i)) for i in range(8)]
    for write in range(16):
        v=[int(x*64) for x in start]
        assert sum(v)==64
        counts=[[[0]*4 for _ in range(2)] for _ in range(4)]
        for scale in (2**23,1):
            nxt=[0]*8
            for mass,row in zip(v,kernel):
                for r,s,end,m,w in row:
                    nxt[4*((write>>m)&1)+end]+=mass*w
                    counts[m][r][s]+=mass*w*scale
            v=nxt
        assert sum(v)==2**52
        for a,b in product(range(4),repeat=2):
            pairs=[(x[a]+y[b],sum(x)+sum(y)-x[a]-y[b]) for x,y in counts]
            for rule in range(16):
                yield Q(sum(pair[(rule>>i)&1] for i,pair in enumerate(pairs)),512),write,a,b,rule



# Order: passive copy, passive reset, paying copy, paying reset.
def game(c):
    p=Q(5,16)
    narrow=losses(*passage(1,2*p,False))
    wide=losses(*passage(1,p,True))
    def saving(i,j):
        err=(wide if max(i,j)>=2 else narrow)[i%2]
        return (narrow[0]-err)*2**44-(c if i>=2 else 0)
    return [[saving(i,j) for j in range(4)] for i in range(4)]


def values(matrix,x):
    assert all(row[0]==row[1] and row[2]==row[3] for row in matrix)
    return [(1-x)*row[0]+x*row[3] for row in matrix]


if __name__ == "__main__":
    # Two trials with a fixed route and correction table across both.
    # Each step has denominator 2^23, initial law denominator 64.
    # Averaging two errors and scaling by 2^44 leaves divisor 512.
    for wide in (False,True):
        options=sorted(menu(wide))
        assert len(options)==4096
        assert [r[1:] for r in options[:2]]==[
            (2 if wide else 3,3,0,8),(3 if wide else 2,3,0,8)]
        assert options[1][0]<options[2][0]
        actual=losses(*passage(1,Q(5,16) if wide else Q(5,8),wide))
        assert all(cost==actual[3-w]*2**44 for cost,w,_,_,_ in options[:2])
    m=game(0)
    a,b,g=-m[1][0],m[2][0],m[3][0]
    assert (a,b,g)==(225605619,778567680,1022633676)
    switch=a/(a+g-b)
    price=(a+g)*(1-switch)
    assert 0<price<b<g
    for c in (price/2,price,(price+b)/2,b,(b+g)/2,g-1,g,g+1,2*g):
        m=game(c)
        initial=values(m,0)
        assert (initial[2]<=0 and initial[1]<=0 and initial[3]>0)==(b<=c<g)
        assert (initial[3]<=0 and initial[3]+m[1][3]>0)==(g<=c<2*g)
        if c>=g:
            assert max(initial)==0
            continue
        x=1-c/(a+g) if c<=price else (g-c)/b
        assert 0<x<1
        C,R,P,S=values(m,x)
        assert S==max(C,R)>P
        assert (C==S)==(c>=price) and (R==S)==(c<=price)
        for y in (x/2,(1+x)/2):
            C,R,P,S=values(m,y)
            assert (S>max(C,R))==(y<x)
    print("switch share",switch,"price",price,"scaled gains",a,b,g)
