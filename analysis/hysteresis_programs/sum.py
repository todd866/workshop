import sys,glob,re,math
from collections import defaultdict
TT=float(sys.argv[2]) if len(sys.argv)>2 else 400
d=defaultdict(list)
for f in glob.glob(sys.argv[1]+'/*.txt'):
    s=open(f).read(); S=int(re.search(r'S(\d+)-',f)[1]); assert 'exactly: yes' in s
    r=[list(map(float,l.split())) for l in s.split('\n') if re.match(r'\s+[1-8]\s+\d',l)]
    d[S].append(r)
print("S  runs | held early late | dimension late | drift early late (geo) | locks per label late | let go late, share of locks")
for S in sorted(d):
    R=d[S]; n=len(R); m=lambda f:sum(f(r) for r in R)/n
    g=lambda o:math.exp(sum(math.log(r[o][4]) for r in R if r[o][4]>0)/max(1,sum(r[o][4]>0 for r in R)))
    print(f"{S:4d} {n} | {m(lambda r:r[0][1]):.2f} {m(lambda r:r[7][1]):.2f} | {m(lambda r:r[7][2]):.2f} | {g(0):.3f} {g(7):.3f} | {m(lambda r:r[7][5])/(TT/8):.2f} | {sum(r[7][6] for r in R)/max(1,sum(r[7][5] for r in R)):.2f}")
