"""Check weighted reproductive bounds for ordinary and blocked re-entry."""
from pathlib import Path
import re
from verify_echo_entry import L, H, price, S, Q, bits

path = Path(__file__).resolve().parents[1]/"lean/mathlib/Unification/Signalling/EchoEstablishment.lean"
w = [Q(int(x),S) for x in re.search(r"^def weights : List Nat := \[(.*)\]$",path.read_text(),re.M)[1].split(",")]
assert len(w)==64 and 0<min(w)<=max(w)<=1 and w[53]==Q(1,10)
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
            assert a==b==p and cap*inc<=40*scale
            continue
        f = max(a,b)
        if i==21:
            assert 0<=Q(9,20)*(b-a)*w[i]<=243*scale
            f = Q(9*a+11*b,20)
        assert q*w[i]*(p-f)-cap*inc >= (341 if i>=32 else 98)*scale

N = 40_000_000_000
assert Q(9*98-11*40,20)*scale >= 22*scale >= cap*Q(4,10**7)
assert Q(10001,N)+Q(1,10**7) < Q(4,10**7)
tail = Q(100000,2**50)
for count in (1,4_000_000,400_000_000):
    lower = Q(count,count+N//10000)-tail
    print(count,float(lower))
    assert lower > {1:Q(1,4100000),4_000_000:Q(499,1000),400_000_000:Q(99,100)}[count]
assert Q(20,11*N)*5000 < Q(1,4100000)
