"""Exact detector tournament. Physical stores are labelled, the sensor is symmetric."""
from fractions import Fraction as F
from itertools import product
from collections import Counter

def events(stock, last, matched, d):
    for drain0,drain1 in product((0,1),repeat=2):
        w=(d if drain0 else 1-d)*(d if drain1 else 1-d)
        kept=stock & ~(drain0+2*drain1)
        for target in ([1-last] if matched else [0,1]):
            new=kept | (1<<target)
            v=(int(new==3)*4 + int(stock!=kept)*2 + int(kept!=new))
            yield v,new,target,w if matched else w/2

def wait(mask,matched,d):
    # Empty start always accepts, entering single unless the detector fires.
    if mask & 2:
        return F(1)
    rows=[]
    for double in (0,1):
        row=[F(0),F(0)]
        for v,new,_,w in events(3 if double else 1,0,matched,d):
            if not mask>>v&1:
                row[int(new==3)]+=w
        rows.append(row)
    (a,b),(c,e)=rows
    det=(1-a)*(1-e)-b*c
    if not det:
        return None
    return 1+(1-e+b)/det

if __name__=='__main__':
    views={1}
    for stock,last,matched in product((1,2,3),(0,1),(False,True)):
        if not stock>>last&1:
            continue
        for view,new,target,_ in events(stock,last,matched,F(1,2)):
            views.add(view)
            if view==0:
                assert last==target and new==stock and stock!=3
    assert views==set(range(8))-{6}
    for i in range(1,20):
        d=F(i,20)
        counts=Counter()
        for bits in product(range(2),repeat=7):
            mask=sum(b<<v for v,b in zip(sorted(views),bits))
            bad=wait(mask,False,d)
            good=wait(mask,True,d)
            counts[bad is not None,good is not None]+=1
            if bad and not good:
                assert mask==1 and bad==1+2/(1-d)+1/d
            if bad and good and d==F(1,2):
                counts['worst']=max(counts['worst'],bad,good)
        assert counts[True,False]==counts[False,False]==1
        assert counts[True,True]==126
        if i==10:
            print(counts)
    print('2432 detector/demand combinations passed')
