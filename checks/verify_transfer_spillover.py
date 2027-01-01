"""Private and shared gains as passive readers spread."""
from fractions import Fraction as F
from functools import lru_cache
from verify_transfer_overflow import pulse, p, price
from verify_transfer_prevalence import lifetime, types, states, T, enclosure, contraction, variation


def response(fee):
    @lru_cache(None)
    def action(t,a):
        hold,count = pulse(max(0,a-4),p if t == 0 else F(0))
        return hold,fee*count
    return action



def bounds(q,r,A,fast,L,VR,VD):
    m,mid,delta,u = enclosure(q,r,A,fast,L)
    def slope(M,x,v,t,b,k):
        return sum((v[t][i]*x[b][j]+x[t][i]*v[b][j])*M[t,b][i,j][k]
                   for i,j in states)
    # Propose a zero-mass tangent. Only rational residuals certify it.
    x = [list(map(float,row)) for row in u]
    v = [[0.]*3]*2
    for _ in range(16):
        v = [[float(m[t,0,k]-m[t,1,k])+sum(w*slope(fast,x,v,t,b,k)
              for b,w in enumerate((float(q),1-float(q)))) for k in T] for t in types]
    v = [[F(round(y*10**11),10**11) for y in row[:2]] for row in v]
    for row in v:
        row.append(-sum(row))
    V = max(abs(y) for row in v for y in row)
    s = {(t,b,k):slope(A,u,v,t,b,k) for t,b in A for k in range(5)}
    def deriv(t,k):
        return m[t,0,k]-m[t,1,k]+q*s[t,0,k]+(1-q)*s[t,1,k]
    def err(t,k,W):
        return 2*delta*W*(1+2*V)+r*abs(s[t,0,k]-s[t,1,k])
    dv = max(abs(deriv(t,k)-v[t][k])+err(t,k,L) for t in types for k in T)/(1-L)
    result = []
    for t in types:
        D = mid(t,3)
        c = mid(t,4)/D
        dd = r*abs(m[t,0,3]-m[t,1,3])+delta*VD
        W = VR+abs(c-2)*VD
        dc = (r*abs(m[t,0,4]-m[t,1,4]-c*(m[t,0,3]-m[t,1,3]))+delta*W)
        # True duration is at least one.
        d = (deriv(t,4)-c*deriv(t,3))/D
        ed = err(t,3,VD)+dv*VD
        e = (2*delta*W*(1+2*V)+r*abs(s[t,0,4]-s[t,1,4]-c*(s[t,0,3]-s[t,1,3]))
             +dv*W+dc*(abs(deriv(t,3))+ed)+abs(d)*dd)
        assert abs(deriv(t,3))+ed < F(1,10)
        result.append((c,dc,d,e))
    return result


def gap(q,*params):
    (a,e,_,_),(b,f,_,_) = bounds(q,0,*params)
    return a-b-e-f,a-b+e+f


def crossing(params):
    A,fast,L,_,VD = params
    lo,hi = F(0),F(1)
    for _ in range(12):
        q = (lo+hi)/2
        a,b = gap(q,*params)
        if b < 0:
            lo = q
        elif a > 0:
            hi = q
        else:
            break
    assert gap(lo,*params)[1] < 0 < gap(hi,*params)[0]
    assert hi-lo <= F(1,4096)
    def census(q):
        _,mid,delta,_ = enclosure(q,0,A,fast,L)
        a,b = mid(0,3),mid(1,3)
        e = VD*delta
        def share(x,y):
            return q*x/(q*x+(1-q)*y)
        return share(a-e,b+e),share(a+e,b-e)
    left,right = census(lo)[0],census(hi)[1]
    return lo,hi,left,right


def check(fee):
    action = response(fee)
    A = {(t,b):lifetime(t,b,action) for t in types for b in types}
    fast = {key:{s:list(map(float,row)) for s,row in a.items()} for key,a in A.items()}
    L = contraction(A)
    assert L < F(467,1000)
    VR = variation(lambda t,b,i,j:A[t,b][i,j][4]-2*A[t,b][i,j][3])
    VD = variation(lambda t,b,i,j:A[t,b][i,j][3])
    params = A,fast,L,VR,VD
    for q in (0,1):
        print(fee,q,list(map(float,gap(F(q),*params))))
    n = 2048
    lower = []
    for i in range(n):
        (_,_,a,e),(_,_,b,f) = bounds(F(2*i+1,2*n),F(1,2*n),*params)
        assert b-f > F(2,10000)
        lower.append(a-b-e-f)
    print("minimum gap derivative bound",float(min(lower)),flush=True)
    assert min(lower) > F(7,10**6)
    if fee == price:
        assert gap(F(0),*params)[0] > F(2,10**6)
    else:
        lo,hi,left,right = crossing(params)
        print("threshold",lo,hi,"census",float(left),float(right))
        assert F(4115,10000) < left < right < F(4118,10000)

if __name__ == "__main__":
    for fee in (price,F(14,125)):
        check(fee)
