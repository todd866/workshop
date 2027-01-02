"""Exact masks for 12-site RayTempo contests. Python 3.10+, assertions on."""
from itertools import product
from functools import lru_cache
from collections import Counter

B=1000
schedule=[(1+2*i)%6 for i in range(12)]
def module(i):
    return 2*(i//4)+i%2

def phase(i):
    return schedule[i]

@lru_cache(None)
def veto(i,j,u,v):
    q=6*u
    mask=0
    for k in range(1,B+1):
        r=((6*k-phase(i))*v+phase(j)*u)%q
        if 100*min(r,q-r)<=q:
            mask|=1<<(k-1)
    return mask

def score(g,owner=None):
    total=0
    for i in range(12):
        if owner is not None and module(i)!=owner:
            continue
        mask=0
        for h in (-2,-1,1,2):
            j=(i+h)%12
            mask|=veto(i,j,g[module(i)],g[module(j)])
        total+=B-mask.bit_count()
    return total

def neighbours(g):
    for i in range(6):
        for v in set((g[(i-1)%6],g[(i+1)%6])):
            if v!=g[i]:
                yield g[:i]+(v,)+g[i+1:]

def main():
    # The signed differences telescope on each parity cycle.
    for j in (0,1):
        assert sum((1 if i%4<2 else -1)*phase(i) for i in range(j,12,2))%6==0
    assert all(score(g)==12000 for g in product((100,200),repeat=6))
    scores={g:score(g) for g in product((100,101,102),repeat=6)}
    mixed={g:w for g,w in scores.items() if len(set(g))>1}
    assert max(mixed.values())<=11982
    assert sum(w==12000 for w in scores.values())==3
    traps=[g for g in mixed if all(scores[x]<=scores[g] for x in neighbours(g))]
    strict=[g for g in traps if all(scores[x]<scores[g] for x in neighbours(g))]
    print("mixed maximum",max(mixed.values()),max(mixed,key=mixed.get))
    print("traps",len(traps),"strict",len(strict),Counter(scores[g] for g in traps))
    if strict:
        g=strict[0]
        print(g,scores[g],max(scores[x] for x in neighbours(g)))
    reaching={g for g,w in scores.items() if w==12000}
    for g in sorted(mixed,key=mixed.get,reverse=True):
        if any(x in reaching and scores[g]<scores[x] for x in neighbours(g)):
            reaching.add(g)
    print("can reach",len(reaching))
    memo={g:0 for g,w in scores.items() if w==12000}
    for g in sorted(mixed,key=mixed.get,reverse=True):
        memo[g]=1+max((memo[x] for x in neighbours(g) if scores[x]>scores[g]),default=-1)
    print("max steps",max(memo.values()))
    print("distinct scores",len(set(scores.values())))
    assert len(reaching)==729 and max(memo.values())==18 and not traps
    assert max(mixed.values())==11802
    private={}
    harms=[]
    for g in scores:
        private[g]=[]
        for x in neighbours(g):
            i=next(i for i in range(6) if g[i]!=x[i])
            old,new=score(g,i),score(x,i)
            if new>old:
                private[g].append(x)
                if scores[x]<scores[g]:
                    harms.append((scores[g]-scores[x],g,x,old,new,scores[g],scores[x]))
    print("private traps",sum(not private[g] for g in mixed),"harmful",len(harms))
    print(max(harms,default=None))
    def peel(edges):
        left=set(edges)
        while True:
            rest={g for g in left if any(x in left for x in edges[g])}
            if rest==left:
                return len(rest)
            left=rest
    assert sum(not private[g] for g in mixed)==15 and len(harms)==119
    assert not peel(private)
    for step in (1,2,3,4,5):
        schedule[:]=[(1+step*i)%6 for i in range(12)]
        veto.cache_clear()
        for j in (0,1):
            assert sum((1 if i%4<2 else -1)*phase(i) for i in range(j,12,2))%6==0
        table={g:score(g) for g in scores}
        stuck=[g for g in mixed if all(table[x]<=table[g] for x in neighbours(g))]
        print("step",step,"mixed traps",len(stuck),"common",table[(100,)*6],
              "best mixed",max(table[g] for g in mixed))
if __name__=="__main__":
    main()
