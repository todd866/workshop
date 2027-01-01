"""Audit both signs, the passive menu, and the ratio dynamics over exact rationals."""
from verify_echo_entry import Q, L, H, price, menu

base = 3*2**44
low,high = [[base+Q(3*x,16) for x in row] for row in (L,H)]
B = low[9]
S = high[21]-low[21]
edge = high[21]-price-B
cut = edge/S


def chance(a,b,e):
    draws = [v for v in (a,b) if v is not None]
    return sum((1-e if v else e) for v in draws)/len(draws) if draws else Q(1,2)


def check():
    assert S/4-price==126406080 < edge==Q(779324043,4)
    assert 1-2*(price+150000000)/S<Q(1,2)
    # Opposite background, same phase cells.
    for sign in (0,1):
        cells = [6,3,0,0,0,0,3,0]
        for j in range(8):
            cells[j] += int(j.bit_count()%2==sign)
        scores = list(menu([7,4,4,1],cells[4:]))
        for i in range(32):
            flip = i^24 if (i&4) and (i>>3 in (1,2)) else i
            assert scores[flip]==(L if sign else H)[i]
        if not sign:
            assert scores.index(max(scores))==13
    assert cut==Q(259774681,5474165760)
    assert min(low+high)-price>S>0
    assert max((a+b)/2 for a,b in zip(low,high))==B
    assert [i for i in range(32) if i!=21 and max(low[i],high[i])>=B]==[9,10]
    assert all(low[i]==high[i]==B for i in (9,10))
    for e in (Q(0),Q(3698,10**6),cut-Q(1,10**6),cut,cut+Q(1,10**6),Q(1,2)):
        D = S*(1-2*e)/2
        for i in range(21):
            for j in range(21-i):
                p,q = Q(i,20),Q(j,20)
                freq = [1-p-q,q,p]
                actions = [None,0,1]
                scores = []
                for a in actions:
                    u = sum(x*chance(a,b,e) for x,b in zip(freq,actions))
                    scores.append([l+u*(h-l)-price*(a is not None) for l,h in zip(low,high)])
                abstain,minus,plus = scores
                assert max(minus)<=B-price
                assert all(plus[t]<=B-price and abstain[t]<=B for t in range(32) if t!=21)
                assert plus[21]-B==edge-S*e-D*q
                assert plus[21]-abstain[21]==D*(1-p)-price
                if e<=cut and p>0:
                    r = 1-price/D
                    for y in (p,p/2):
                        h = (1-p-q)/y
                        b = (q+p-y)/y
                        u = (p-y)/y
                        alpha = h*y*D*r/plus[21]
                        assert 0<=alpha<1
                        assert h*abstain[21]/plus[21]==(1-alpha)*h+alpha*((1+u)/r-1-b)
        print("setting error",float(e),"payer limit or critical ceiling",
              float(1-price/D) if e<=cut else 0)
    assert 1-2*price/S==Q(200141,356391)
    assert 1-2*price/(S-2*edge)==Q(1277308199,2477308199)>Q(1,2)


if __name__=="__main__":
    check()
