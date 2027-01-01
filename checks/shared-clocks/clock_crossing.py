"""Exact checks on the interior of three prescribed static guides."""
from sympy import symbols, I, pi, exp, sin, integrate, diff, simplify
s,t,p,h,g,T,v = symbols("s t p h gamma T v", positive=True)
L = 6*g*T
f = sin(pi*s/L)**2/3
F = integrate(f/g,(s,0,s))
assert simplify(F.subs(s,L)-T)==0
for j in range(3):
    N = 1-j*f
    dl = v*N
    assert simplify(dl/(N*v)-1)==0
    assert simplify(integrate(dl/(v*g),(s,0,L))-(6-j)*T)==0
    psi = exp(I*(p*s-(p+h/g)*t+j*h*F))
    assert simplify(I*diff(psi,t)+I*diff(psi,s)-N*h/g*psi)==0
    print(f"guide {j}: arrival 6 gamma T, proper duration {6-j} T, transport residual zero")
for r in range(3):
    a = sum(exp(2*pi*I*j*r/3).expand(complex=True) for j in range(3))/3
    assert simplify(a-int(r==0))==0
print("three energy residues: hit 1, 0, 0")
