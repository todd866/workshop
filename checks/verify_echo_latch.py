"""One-bit decay after a switch, scored in another experiment."""
import sys
from hashlib import sha256
from math import comb
from pathlib import Path
from statistics import mean
from zipfile import ZipFile

from verify_echo_timing import blocks, Q, SHA, SUPP, read


def trace(field, series):
    bins = {'ON': [], 'OFF': []}
    for label, values in blocks(field, series):
        bins[label].append(values)
    return [[mean(row[i][j] for row in bins[label])*1000/6
             for label in bins for i in range(int(field['Switch.Period'])//12-1)]
            for j in range(4)]


def terms(p, q, sign):
    probs = [q**i for i in range(p//12-1)]
    centre = mean(probs)
    signal = [s*(centre-t) for s in (1,sign) for t in probs]
    assert sum(signal)==0
    v = mean(z*z for z in signal)
    n = mean(t*(1-t) for t in probs)
    assert v+n==centre*(1-centre)
    return signal,v,n


def direct(ys,q,sign,b,w):
    # Integrate each window over the binomial distribution, with no age input
    # to the realised reader. A medium-specific constant cancels on averaging.
    probs = [q**i for i in range(len(ys)//2)]
    centre = mean(probs)
    total = Q(0)
    for i,(y,t) in enumerate(zip(ys,probs*2,strict=True)):
        for k in range(b+1):
            pred = w*(centre-Q(k,b))*(1 if i<len(probs) else sign)
            total += comb(b,k)*t**k*(1-t)**(b-k)*(y*y-(y-pred)**2)
    return total/len(ys)


def check(fig,supp):
    assert sha256(Path(fig).read_bytes()).hexdigest()==SHA
    assert sha256(Path(supp).read_bytes()).hexdigest()==SUPP
    with ZipFile(fig) as z:
        fields = read(z,'Data.Figure.2a.txt')
    with ZipFile(supp) as z:
        series = [r for key in ('a-c','d-f') for r in
                  read(z,'Data.Figure.2.Supplement.2'+key+'.txt')]
    for p in (48,96,192):
        arms = [[trace(f,series) for f in fields if f['Experiment']==e
                 and int(f['Switch.Period'])==p] for e in ('11','47')]
        choices = {s:[[] for _ in range(8)] for s in (-1,1)}
        for q in (Q(1,2),Q(3,4),Q(7,8),Q(15,16)):
            for sign in (-1,1):
                signal,v,n = terms(p,q,sign)
                gains = []
                for j in range(4):
                    x,y = [mean(mean(a*b for a,b in zip(row[j],signal,strict=True))
                                for row in arm) for arm in arms]
                    for d,(src,tgt) in enumerate(((x,y),(y,x))):
                        g = src*(2*tgt-src)
                        gains.append(g)
                        choices[sign][2*j+d].append((src**2/(v+n),q,g/(v+n)))
                        if p==192 and q==Q(7,8):
                            ys = [mean(col) for col in zip(*(row[j] for row in arms[1-d]))]
                            for b in (1,4):
                                assert direct(ys,q,sign,b,src/(v+n/b)) == g/(v+n/b)
                            if sign==-1 and j==0 and d==0:
                                cost = Q(1,100)
                                def net(b):
                                    return g*b/(v*b+n)-cost*b
                                best = max(range(101),key=net)
                                assert net(best-1)<net(best)>net(best+1)
                                print('best',best,float(net(best)))
                                print('population',[(b,round(float(g/(v+n/b)),6))
                                                    for b in (1,2,4,8,16,32)])
                print(p,q,sign,sum(g>0 for g in gains))
        free = [max(a+b,key=lambda t:t[:2]) for a,b in zip(choices[-1],choices[1])]
        assert (sum(t[2]>0 for t in free),sum(t in a for t,a in zip(free,choices[-1]))) == {
            48:(3,4),96:(3,5),192:(4,4)}[p]
        print('free',p,sum(t[2]>0 for t in free),
              sum(t in a for t,a in zip(free,choices[-1])))
        for sign, grid in choices.items():
            winners = [max(trials,key=lambda t:t[:2]) for trials in grid]
            assert sum(w[2]>0 for w in winners)=={48:(1,4),96:(4,3),192:(7,0)}[p][sign==1]
            print('selected',p,sign,sum(w[2]>0 for w in winners),
                  [str(w[1]) for w in winners])


if __name__ == '__main__':
    check(*sys.argv[1:])
