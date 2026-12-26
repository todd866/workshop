# share of things in clumps of three or more at the end, the biggest, the number of clumps, locks and the part of tries that lock, in the mean over the starts
import sys,collections
R=collections.defaultdict(list)
for l in open(sys.argv[1]):
    a,b=l.split('|');last=[int(x) for x in a.split()[-1].split('/')];w=b.split();g=lambda k:float(w[w.index(k)+1])
    N=300; R[(g('K') if g('n') else 0,g('n'),g('G'))].append((last[2]/N,last[1],last[0],g('locks'),g('locks')/max(1,g('tries')),abs(g('missing')),g('held')))
Gs=sorted({k[2] for k in R})
print('K n | '+' | '.join(f'G {g:g}: share big clumps locks lock/try' for g in Gs))
for K,n in sorted({k[:2] for k in R}):
    out=[]
    for g in Gs:
        r=R[(K,n,g)];m=[sum(x)/len(r) for x in zip(*r)]
        sd=(sum((x[0]-m[0])**2 for x in r)/max(1,len(r)-1))**.5
        out.append(f'{m[0]:.2f}±{sd/len(r)**.5:.2f} {m[1]:5.0f} {m[2]:4.0f} {m[3]:6.0f} {m[4]:.2f}')
    print(f'{K:g} {n:g} | '+' | '.join(out))
print('worst missing energy',max(x[5] for r in R.values() for x in r))
