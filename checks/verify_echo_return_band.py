"""Check weighted reproductive bounds for ordinary and blocked re-entry."""
from pathlib import Path
import re
from verify_echo_entry import L, H, price, S, Q, bits

path = Path(__file__).resolve().parents[1]/"lean/mathlib/Unification/Signalling/EchoReturnBand.lean"
w = [Q(int(x),S) for x in re.search(r"^def weights : List Nat := \[(.*)\]$",path.read_text(),re.M)[1].split(",")]
assert len(w)==64 and w[53]==0 and all(Q(1,10)<=w[i]<=Q(108,100) for i in range(64) if i!=53)
p = 3*(16*2**44+H[21])-16*price
cap = p+16*price
q = Q(99999,100000)
scale = 16*10**6
for block in (False,True):
    for i in range(64):
        a,b = [3*(16*2**44+t[i%32])-16*price*(i>=32) for t in (L if i<32 else H,H)]
        assert 0<cap*Q(2499,2500)<=min(a,b)<=max(a,b)<=cap
        inc = sum(w[i if block and (i^k)==53 else i^k] for k in bits)/600000
        if i==53:
            assert a==b==p and cap*inc<=64*scale
            continue
        f = max(a,b)
        if i==21:
            assert 0<=Q(9,20)*(b-a)*w[i]<=310*scale
            f = Q(9*a+11*b,20)
        assert q*w[i]*(p-f)-cap*inc >= (409 if i>=32 else 99)*scale

N = 40_000_000_000
k = 144
a,b = Q(8,100),Q(55,100)
M = max(w)
assert (99-20)*(1-b) >= 64*b
assert 20*scale >= cap*M*Q(3,10**7)
assert M*(1-q*b*Q(2499,2500))/(q*b*Q(2499,2500)) < Q(89,100)
def floor(y):
    return ((1-y)/10-k*M/N)/(y+Q(k,N))
assert floor(a)>Q(114,100) and floor(b)>Q(8,100)
assert (1-k*M/(N*(1-b)/10))/(1+Q(k,N)/a) >= 1-Q(15,10**8)
assert (1-Q(3,10**7)) <= (1-Q(15,10**8))*(1-Q(1,10**7))
risk = 10**9*((Q(89,114))**k+Q(89,8*32)**k)
assert risk < Q(1,10**6)
for count,goal in [(1,Q(1,4100000)),(400_000_000,Q(99,100))]:
    lower = Q(count,count+N//10000)-Q(100000,2**50)
    assert lower*(1-risk)>goal
print("excursion failure bound",float(risk))
