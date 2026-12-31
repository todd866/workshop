"""Exact performance on unseen contexts, grouped only by observed evidence."""
from itertools import combinations,product
from collections import Counter,defaultdict
from fractions import Fraction as F

worlds=list(product(range(2),repeat=8))
affine=[tuple(b^((m&i).bit_count()%2) for i in range(8)) for b,m in product(range(2),range(8))]
assert len(set(affine))==16
for name,prior in [('affine',affine),('affine balanced',[w for w in affine if sum(w)==4]),
                   ('independent',worlds),('balanced',[w for w in worlds if sum(w)==4])]:
    groups=defaultdict(Counter)
    for train in combinations(range(8),4):
        x,y,z,t=train
        geometry='plane' if x^y^z^t==0 else 'basis'
        for test in set(range(8))-set(train):
            full=defaultdict(Counter)
            count=defaultdict(Counter)
            for w in prior:
                obs=tuple(w[i] for i in train)
                full[obs][w[test]]+=1
                count[sum(obs)][w[test]]+=1
            def score(c):
                return F(sum(max(v.values()) for v in c.values()),len(prior))
            groups[geometry][score(full),score(count)]+=1
    for geo,cs in groups.items():
        print(name,geo,cs)
        if name=='affine':
            expected=F(1,2) if geo=='plane' else F(1)
            assert all(a==expected for a,b in cs)
        if name=='independent':
            assert set(cs)=={(F(1,2),F(1,2))}
    assert [sum(groups[g].values()) for g in ('plane','basis')]==[56,224]
    expected_scores = {
        'affine': ((F(1,2),F(1,2)),(F(1),F(11,16))),
        'affine balanced': ((F(4,7),F(4,7)),(F(1),F(9,14))),
        'independent': ((F(1,2),F(1,2)),)*2,
        'balanced': ((F(22,35),F(22,35)),)*2,
    }
    for g,expected in zip(('plane','basis'),expected_scores[name]):
        assert set(groups[g])=={expected}

counts = defaultdict(Counter)
for w in affine:
    counts[sum(w[i] for i in (0,1,2,4))][w[7]]+=1
assert [(counts[k][0],counts[k][1]) for k in range(5)]==[(1,0),(1,3),(3,3),(3,1),(0,1)]
