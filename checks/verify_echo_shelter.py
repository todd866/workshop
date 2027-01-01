"""Verify the ratio barriers with exact rational arithmetic."""
from verify_echo_entry import L, H, bits, price, S, Q
from pathlib import Path
import re

path = Path(__file__).resolve().parents[1]/"lean/mathlib/Unification/Signalling/EchoShelter.lean"
table = re.search(r"^def limits : List Nat := \[(.*)\]$",path.read_text(),re.M)
v = [Q(int(x),S) for x in table[1].split(",")]
assert len(v)==64 and v[53]==1 and sum(v)*509 < 1000
B = sum(v[32:])
q = Q(99999,100000)
p = 3*(16*2**44+H[21])-16*price
cap = p+16*price
for i,w in enumerate(v):
    a,b = [3*(16*2**44+t[i%32])-16*price*(i>=32) for t in (L if i<32 else H,H)]
    assert cap>=max(a,b)>=min(a,b)>=cap*Q(2499,2500)>0
    if i==53:
        assert a==b==p
        continue
    assert Q(4,10000)<=w<=Q(53,100)
    z = w*Q(19,20)
    inc = cap*sum(v[i^k] for k in bits)/600000
    f = (a*z+b*B)/(z+B) if i==21 else max(a,b)
    assert (i!=21 or b>=a) and f<=p
    assert q*z*(p-f)-(w-z)*(cap-q*p)-inc >= 80000000
    assert (w+sum(v[i^k] for k in bits)/600000)*Q(2500,2499)+w*w*Q(2500,2499)*(1+6*Q(53,100)/600000) <= Q(8,5)*w

N = 40_000_000_000
assert Q(8,5)/20000000 < Q(80000000,cap)
assert q*p/cap/20 >= Q(49,1000)
assert (Q(49,1000)-Q(8,5)/20000000)*N/2/20000000 >= 48
assert 63*10**9*1000 < 2**48
print("share floor",float(1/sum(v)),"loss bound",float(Q(63*10**9,2**48)))
# Neutral contrast using two chosen bits and their product.
assert Q(1,3)-Q(1,8) > Q(1,5)
assert 3*25*300000*1000 < N
print("neutral majority bound",float(Q(3*25*300000,N)))
