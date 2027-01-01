"""One resource for both phase protection and public timing. Exact finite checks."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product

from kit_outage import run, static_counts
from kit_invasion import insert, stroke

BITS = (0, 1)
WORDS = tuple(product(BITS, repeat=4))
TAPES = tuple(product(BITS, repeat=5))
# A switch table is indexed by (left sign, initial left-selection bit).
C = (1, 1, 0, 0)
D = (0, 1, 0, 1)
ONE = (0, 0, 1, 1)
P = None                    # use the preceding sign
PASS = (0,)*5
M = 20


@cache
def paths(x, q, tape, m=M):
    out = [q]
    # x is the first settled sign. The first visit needs no command.
    for k in range(5):
        c = 1-x if tape is P else tape[k]
        x = 1-x
        q = stroke(q, x, c, 0, m)
        out.append(q)
    return out


@cache
def units(tape, x, length):
    return F(2*sum(len(set(paths(x, q, tape)[:length])) for q in range(M)), M)


def rotor_checks():
    for m in (6, 7, 8, 11, 20, 28, 36, 44):
        for q in range(m):
            for x in BITS:
                assert paths(x, q, P, m)==[(q+i)%m for i in range(6)]
                assert paths(x, q, PASS, m)[4]==q
            for tape in TAPES:
                # Even a tape indexed by the starting private phase loses
                # a visit for one of the two equally likely agreeing signs.
                assert sum(len(set(paths(x, q, tape, m))) for x in BITS)<=11
    for x in BITS:
        for length in (5, 6):
            assert units(P, x, length)==2*length
            assert units(PASS, x, length)==8-F(8, M)
    print("paired blind tapes", sum((6,7,8,11,20,28,36,44))*len(TAPES))


@cache
def queue(phase, q):
    budget = (5,)*4
    n = static_counts(q, budget)
    end, remaining, _ = run(q, phase, budget)
    assert all(5-r==v for r,v in zip(remaining,n))
    jam = abs(sum(q))==4
    assert n==((0,)*4 if jam else budget)
    assert end==q
    contacts = []
    for i,s in enumerate(q):
        j=(i+1)%4
        x = phase[j] if s==-1 else phase[i]
        count = int(not s) + min(n[i]+(s==1),n[j]+(s==-1))
        assert count==(0 if jam else 5+int(not s))
        # The streams start with the retained offer, or with a matched
        # preparation. Check each actual pair and all row signs.
        for k in range(count):
            a,b = k+(s==-1),k+(s==1)
            assert (phase[i]^(a%2))==(phase[j]^(b%2))==(x^(k%2))
            if q==tuple(phase[(l+1)%4]-phase[l] for l in range(4)):
                assert a-phase[i]==b-phase[j]
        contacts.append((x,count))
    return tuple(contacts)


def wire(table, x, start):
    # A prewired constant is also allowed with zero movement expense.
    bit=table[2*x+start]
    return 2*bit-1, int(bit!=start and len(set(table))>1)


@cache
def contact_hist(tables):
    h = [Counter() for _ in tables]
    moved = [0]*4
    jammed = 0
    for phase,start in product(WORDS,repeat=2):
        q=[]
        for i,x in enumerate(phase):
            if x==phase[(i+1)%4]:
                q.append(0)
            else:
                s,move = wire(tables[i],x,start[i])
                moved[i]+=move
                q.append(s)
        contacts = queue(phase,tuple(q))
        jammed += int(all(k==0 for _,k in contacts))
        for cell,t in zip(h,contacts):
            cell[t]+=1
    return h, tuple(F(v,4*256) for v in moved), F(jammed,256)


@cache
def window(tables, tapes):
    h,fees,jam=contact_hist(tables)
    gross=sum(n*units(tape,x,k) for hist,tape in zip(h,tapes)
              for (x,k),n in hist.items())/256
    if all(t is P for t in tapes):
        assert gross==44-40*jam
    if all(t==PASS for t in tapes):
        assert gross==(32-F(32,M))*(1-jam)
    return gross,tuple(c+F(t is P,16) for c,t in zip(fees,tapes))


def gap(G,fee):
    return (3*(G[4]-G[0])+G[3]-G[1])/16-2*fee


def contest(alt, tape, target=P):
    rows=[]
    for j in range(5):
        tables=(C,)*j+(alt,)*(4-j)
        tapes=(target,)*j+(tape,)*(4-j)
        gross,fees=window(tables,tapes)
        rows.append(gross)
    delta=window((C,)*4,(target,)*4)[1][0]-window((alt,)*4,(tape,)*4)[1][0]
    return gap(rows,delta)


def compare():
    assert contest(D,P)==F(1,32)
    assert contest(D,PASS,PASS)==-F(1,8*M)
    print("reader front, passive",contest(D,PASS,PASS),"predictor",contest(D,P))
    scores={g:contest(g,P) for g in WORDS}
    assert {g for g in scores if scores[g]==0}=={C,ONE}
    assert all(v>=0 for v in scores.values())
    for g in WORDS:
        a,b=F(sum(g[:2]),2),F(sum(g[2:]),2)
        j0=((a*b)**2+((1-a)*(1-b))**2)/8
        j1=(a*b*b+(1-a)**2*(1-b))/16
        assert contact_hist((g,)*4)[2]==j0
        assert contact_hist((C,g,g,g))[2]==j1
        assert contact_hist((C,C,g,g))[2]==contact_hist((C,C,C,g))[2]==0
    blind={(g,t):contest(g,t) for g in WORDS for t in TAPES}
    assert min(blind.values())>=F(3,16)
    print("programmes",len(blind)+len(scores),"best blind gap",min(blind.values()),
          "minimum strict predictor gap",min(v for v in scores.values() if v>0))
    # Alternating constant wires selected jointly can remove jams for free.
    assert window(((0,)*4,(1,)*4)*2,(P,)*4)==(44,(F(1,16),)*4)


def policies():
    # Each learned table can prepare any tape on seeing the first sign.
    # The table has no access to the private starting position.
    desired=tuple(tuple((x+k+1)%2 for k in range(5)) for x in BITS)
    assert all(units(desired[x],x,k)==2*k for x,k in product(BITS,(5,6)))
    for x in BITS:
        assert [t for t in TAPES if units(t,x,6)==12]==[desired[x]]
    ties=set()
    small=None
    for g in WORDS:
        # Subtract lost visits only on contacts actually made. At j=3 the
        # single rival's loss enters the front gap with a negative sign.
        rows=[]
        for j in (0,1,3):
            h,_,_=contact_hist((C,)*j+(g,)*(4-j))
            hits=sum(h[j:],Counter())
            rows.append({(x,t):sum((2*k-units(t,x,k))*hits[x,k] for k in (5,6))/256
                         for x,t in product(BITS,TAPES)})
        full=contest(g,P)
        for pair in product(TAPES,repeat=2):
            losses=[row[0,pair[0]]+row[1,pair[1]] for row in rows]
            H=sum(12-units(pair[x],x,6) for x in BITS)
            assert losses[0]>=H and losses[2]<=H
            delta=full+(3*losses[0]+losses[1]-losses[2])/16
            assert delta>=H/8
            if delta==0:
                ties.add((g,pair))
            elif small is None or delta<small:
                small=delta
    assert ties=={(C,desired),(ONE,desired)}
    print("informed alternatives",len(WORDS)*len(TAPES)**2,"ties including self",len(ties),
          "smallest positive margin",small)


def stagger(odd):
    # Static local differences of independent connector bits. Invertible
    # given the twist and any one bit. Independently thin each edge by 5/8.
    out=Counter()
    for raw in WORDS:
        y=tuple(v^raw[(i+1)%4]^(odd and i==0) for i,v in enumerate(raw))
        assert sum(y)%2==odd
        back=[raw[0]]
        for i in range(3):
            back.append(back[-1]^y[i]^(odd and i==0))
        assert tuple(back)==raw
        for mask in WORDS:
            w=tuple(a*b for a,b in zip(y,mask))
            out[w]+=F(5**sum(mask)*3**(4-sum(mask)),16*8**4)
    assert sum(out.values())==1
    for i in range(4):
        for w in WORDS:
            if w[i]: continue
            k=sum(w)
            assert out[w]+out[w[:i]+(1,)+w[i+1:]]==F(5,16)**k*F(11,16)**(3-k)
    return out


def iid(e):
    return {w:e**sum(w)*(1-e)**(4-sum(w)) for w in WORDS}


def intermittent(dist, other=C):
    # Entry j has j full readers in a contiguous block. All use prediction.
    rows=[]
    for j in range(5):
        val=F(0)
        for w,p in dist.items():
            tables=(C,)*j+tuple(D if b else other for b in w[j:])
            val+=p*window(tables,(P,)*4)[0]
        rows.append(val)
    e,a,b,c=[sum(p for w,p in dist.items() if all(w[:k])) for k in range(1,5)]
    if other==C:
        assert (44-rows[0])/40==(4*a-4*b+c)/64
        assert (44-rows[1])/40==(2*a-b)/64
        assert gap(rows,e/16)==(5*(14*a-13*b+3*c)-16*e)/128
    return tuple(rows),e


def probabilities(G,fees,n):
    # Scores in work units including reserve 1/2 and sensor fee 1/16.
    # At i copies, both sides have equal directional totals by reflection.
    def rates(i):
        w=(1,)*i+(0,)*(10-i)
        a=[F(0),F(0)]
        for s,d in product(range(10),(-1,1)):
            nxt=insert(w,s,d,2)
            assert sum(nxt[t]!=nxt[t-1] for t in range(10))<=2
            if sum(w)!=sum(nxt):
                gross=sum(G[sum(w[(s-r+h)%10] for h in range(4))] for r in range(4))
                a[w[s]]+=F(1,2)+gross/16-fees[w[s]]
        return tuple(t/2 for t in a)
    rr=[rates(i) for i in range(1,10)]
    assert rr[4][1]-rr[4][0]==gap(G,fees[1]-fees[0])
    ratios=[d/u for d,u in rr]
    assert all(isinstance(r,F) and r>0 for r in ratios)
    def solve(size):
        s=F(1)
        for r in reversed(ratios[5:]):
            s=1+r*s
        r,k=ratios[4],size-9
        rk=r**k
        s=(k if r==1 else (1-rk)/(1-r))+rk*s
        for r in reversed(ratios[:4]):
            s=1+r*s
        return 1/s
    for size in (10,11,20,51):
        p=solve(size)
        x,step=p,p
        for r in ratios[:4]+[ratios[4]]*(size-9)+ratios[5:]:
            step*=r
            x+=step
        assert x==1
    limit=F(0)
    if ratios[4]<1:
        s=1/(1-ratios[4])
        for r in reversed(ratios[:4]):
            s=1+r*s
        limit=1/s
    return solve(n),rr[0][1]-rr[0][0],limit


def successive_edits():
    # Both edits are supplied one at a time. Multiply probabilities only
    # for a new independent introduction after the first has fixed.
    route=F(1)
    asymptote=F(1)
    for name,a,b in (("sensor",(D,PASS),(D,P)),("reader",(D,P),(C,P)),
                     ("reader first",(D,PASS),(C,PASS)),("direct",(D,PASS),(C,P))):
        G=[window((b[0],)*j+(a[0],)*(4-j),(b[1],)*j+(a[1],)*(4-j))[0]
           for j in range(5)]
        fees=[window((g,)*4,(t,)*4)[1][0] for g,t in (a,b)]
        drift=gap(G,fees[1]-fees[0])
        p,lone,limit=probabilities(G,fees,4096)
        assert (name=='reader first')==(drift<0)==(limit==0)
        if name=='sensor':
            assert all(G[i+1]-G[i]==F(269,80) for i in range(4))
        if name in ('sensor','reader'):
            route*=p
            asymptote*=limit
        print(name,"gap",drift,"lone",lone,"fixation",float(p),"limit",float(limit))
    print("two specified edits",float(route),"limit",float(asymptote))


def supply():
    for name,dist in [('free',iid(F(1))),('even',stagger(0)),('odd',stagger(1)),
                      ('independent',iid(F(5,16)))]:
        G,e=intermittent(dist)
        p,lone,_=probabilities(G,[(2-e)/16,F(1,8)],4096)
        assert isinstance(p,F) and lone<0
        assert (4096*p>1)==(name in ('even','free'))
        print(name, "wide gap",gap(G,e/16),"lone gap",lone,"fixation",float(p),"neutral ratio",float(p*4096))
    for t,r,other in product(range(11),range(11),(C,ONE)):
        e,f=F(t,10),F(r,10)
        dist={w:(1-f)*p+f*(e if all(w) else 1-e if not any(w) else 0)
              for w,p in iid(e).items()}
        G,_=intermittent(dist,other)
        v=e*(2-e)*(7*e-3*e*e+(0 if other==C else 2*(1-e)))
        assert gap(G,e/16)==(5*((1-f)*v+4*f*e)-16*e)/128
        if e and f>=F(4,5):
            assert gap(G,e/16)>0


if __name__=='__main__':
    rotor_checks()
    compare()
    policies()
    successive_edits()
    supply()
    print("phase and switch profiles",contact_hist.cache_info().currsize*256,
          "distinct queue starts",queue.cache_info().currsize)
