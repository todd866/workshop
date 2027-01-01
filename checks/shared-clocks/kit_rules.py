"""Exhaust all symmetric one-contact refusal tables after a completed kit."""
from itertools import combinations_with_replacement, product
from fractions import Fraction as F

RULES=tuple(''.join(t) for t in product('NSOB',repeat=2))
FEE=F(1,10000)

def move(x,i,rules):
    j=(i+1)%3
    a,b=(v if abs(v)<2 else 0 for v in (x[i],x[j]))
    u=int(a<1 and x[i] not in (2,3))
    v=int(b>-1 and x[j] not in (-2,3))
    if rules[i]=='HH' or rules[j]=='HH':
        # H sees the other side's preliminary willingness. H/H exchanges bits.
        u,v=u*(v if rules[i]=='HH' else 1),v*(u if rules[j]=='HH' else 1)
    y=list(x)
    y[i]={'N':0,'S':2,'O':-2,'B':3}[rules[i][v] if rules[i]!="HH" else "N"] if u and a==-1 else a+u
    y[j]={'N':0,'S':-2,'O':2,'B':3}[rules[j][u] if rules[j]!="HH" else "N"] if v and b==1 else b-v
    reward=[0]*3
    reward[i]=u*(3*v-2)
    reward[j]=v*(3*u-2)
    return tuple(y),reward

def rates(rules):
    queue=[(0,0,0)]
    states={queue[0]:0}
    rows=[]
    for x in queue:
        row=[]
        for i in range(3):
            y,w=move(x,i,rules)
            if y not in states:
                states[y]=len(queue)
                queue.append(y)
            row.append((states[y],w))
        rows.append(row)
    n=len(rows)
    # Solve for the stationary distribution and check every balance exactly.
    m=[[0]*(n+1) for _ in rows]
    for i,row in enumerate(rows):
        m[i][i]=3
    for i,row in enumerate(rows):
        for j,_ in row:
            m[j][i]-=1
    m[-1]=[1]*(n+1)
    from math import gcd
    for i,row in enumerate(m):
        assert row[i]
        for j in range(i+1,n):
            if m[j][i]:
                a,b=row[i],m[j][i]
                vals=[a*v-b*w for v,w in zip(m[j][i:],row[i:])]
                d=gcd(*vals)
                m[j][i:]=[v//d for v in vals]
    pi=[F(0)]*n
    for i in reversed(range(n)):
        pi[i]=(F(m[i][-1])-sum(m[i][j]*pi[j] for j in range(i+1,n) if m[i][j]))/m[i][i]
    assert sum(pi)==1 and min(pi)>=0
    bal=[-3*p for p in pi]
    total=[F(0)]*3
    for p,row in zip(pi,rows):
        for j,w in row:
            bal[j]+=p
            for k in range(3):
                total[k]+=p*w[k]
    assert not any(bal)
    return n,tuple(t/12-FEE*(r not in ('NN','HH')) for t,r in zip(total,rules))

def table():
    w={}
    count=0
    for group in combinations_with_replacement(RULES+('HH',),3):
        n,values=rates(group)
        count+=n
        for i,r in enumerate(group):
            key=(r,tuple(sorted(group[:i]+group[i+1:])))
            assert w.setdefault(key,values[i])==values[i]
    print("states",count,"entries",len(w))
    return w

def compare(w,pool,winner,others,rho):
    def val(r,st):
        return (1-rho)*w[r,st]+rho*w[r,(r,r)]
    return min((val(winner,st)-val(r,st),r,st)
        for st in combinations_with_replacement(sorted(pool),2)
        for r in others if r!=winner)

def skew_word(rule):
    # Same inventory and trace at both ends of a loop permits repetition.
    for length in range(1,9):
        for word in product(range(3),repeat=length):
            x=(0,0,0)
            counts=[0]*3
            seen={}
            for j,i in enumerate(word):
                seen[x]=(j,counts[:])
                x,w=move(x,i,(rule,)*3)
                for k in range(3):
                    counts[k]+=int(w[k]!=0)
                if x in seen:
                    start,before=seen[x]
                    delta=tuple(c-b for c,b in zip(counts,before))
                    assert all(t%2==0 for t in delta)
                    if max(delta)>min(delta):
                        return word[:start],word[start:j+1],tuple(t//2 for t in delta)
    raise AssertionError(rule)

if __name__=="__main__":
    w=table()
    pool=RULES+('HH',)
    assert len(w)==2601 and min(w.values())>-F(1,20) and max(w.values())<1
    assert w['HH',('HH','HH')]==F(1,11)
    assert w['SN',('NN','NN')]==w['ON',('NN','NN')]==F(37,1089)-FEE
    assert w['BN',('NN','NN')]==F(847669,23310000)
    assert max(RULES,key=lambda r:w[r,('NN','NN')])=='BN'
    for r in RULES:
        print(r,skew_word(r),flush=True)
    for winner,rho in [('BN',F(1,5)),('ON',F(3,5))]:
        assert compare(w,RULES[::4],winner,RULES,rho)[0]>0
    candidates=[]
    for st in combinations_with_replacement(sorted(pool),2):
        for r in RULES:
            a=w['HH',st]-w[r,st]
            b=w['HH',('HH','HH')]-w[r,(r,r)]
            assert b>F(1,25)
            if a<=F(1,25):
                candidates.append(((F(1,25)-a)/(b-a),r,st))
    threshold=max(candidates)
    assert threshold==(F(781740221,10410097500),'BB',('HH','HH'))
    assert w['HH',('HH','HH')]-w['BB',('BB','BB')]==F(22635823,208230000)
    print("threshold",threshold)
    assert compare(w,pool,'HH',RULES,threshold[0])[0]==F(1,25)
    assert compare(w,pool,'HH',RULES,F(1,5))[0]>F(47,1000)
    assert compare(w,pool,'HH',RULES,1)[0]>F(47,1000)
    assert compare(w,pool,'HH',RULES,0)[0]==F(7644709,222090000)
