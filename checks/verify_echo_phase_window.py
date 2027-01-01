"""Integrate phase-window regions by rational polygon clipping."""
from verify_echo_threeway import Q, menu, price, pairs

h = Q(1,2)
q = Q(1,4)
square = [(-h,-h),(h,-h),(h,h),(-h,h)]
p = [7,4,4,1]
lo,hi = [6,4,1,0],[7,3,0,1]


def cut(poly,a,b,c):
    """Intersect with ax+by <= c."""
    out = []
    for (x,y),(u,v) in zip(poly,poly[1:]+poly[:1]):
        d,e = a*x+b*y-c,a*u+b*v-c
        if d<=0:
            out.append((x,y))
        if d*e<0:
            out.append((x+d*(u-x)/(d-e),y+d*(v-y)/(d-e)))
    return out


def area(poly):
    return abs(sum((x*v-y*u for (x,y),(u,v) in zip(poly,poly[1:]+poly[:1])),Q(0)))/2


def law(mode,s,d):
    poly = square
    if mode!="blind":
        for t in (-1,1):
            poly = cut(poly,t,0,q)
            poly = cut(poly,t if mode=="joint" else 0,t,q)
    keep = q if mode=="blind" else Q(1)
    assert keep*area(poly)==q
    cells = [Q(0)]*8
    for j in range(4):
        cells[[2,4,4,5][j]] += 3
        for carry in (-1,0,1):
            region = cut(cut(poly,1,1,d-carry+h),-1,-1,carry-d+h)
            z = (s-j%2-j//2+carry)%2
            cells[j+4*z] += 4*keep*area(region)
    assert sum(cells)==16 and [cells[j]+cells[j+4] for j in range(4)]==p
    return cells[4:]


def check():
    best = max(menu(p,lo))
    for mode in ("joint","local","blind"):
        for t in range(-250,251):
            d = Q(t,1000)
            e = {"joint":Q(0),"local":2*d*d,"blind":q+d*d}[mode]
            for s in (0,1):
                m = law(mode,s,d)
                assert m==[(1-e)*a+e*b for a,b in zip(*((hi,lo) if s else (lo,hi)))]
                assert pairs(p,m)==pairs(p,lo)
                scores = list(menu(p,m))
                if not s:
                    assert max(scores)==best
                elif mode=="blind" or abs(t)<=43 or mode=="joint":
                    assert (3*(max(scores)-best)>16*price)==(mode!="blind")
                    if mode!="blind":
                        assert scores.index(max(scores))==21
    for mode in ("joint","local","blind"):
        for delta in (Q(0),Q(43,1000)):
            s = max(menu(p,law(mode,1,delta)))
            uses = 16*price//(s-best)+1
            assert uses==((45 if delta else 40) if mode=="blind" else 3)
            print(mode,delta,"first profitable reuse",uses,"margin at three",float(Q(3*(s-best),16)-price))


if __name__=="__main__":
    check()
