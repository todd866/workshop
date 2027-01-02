"""Independent numerical check of the reversible prime-mode record."""
from cmath import exp
from math import log, isqrt, pi
from random import Random

rng = Random(241)
primes = [i for i in range(2,5000) if all(i%j for j in range(2,isqrt(i)+1))]
def encode(z):
    return [max(x,0)*exp(2j*pi*rng.random()) for x in (z.real,-z.real,z.imag,-z.imag)]
def read(y):
    a,b,c,d = map(abs,y)
    return complex(a-b,c-d)

worst = 0
for k in range(64):
    for sign in (1,-1):
        i = 2+4*(2*k+(sign==1))
        rates = list(map(log,primes[i:i+4]))
        z = complex(rng.uniform(-1,1),rng.uniform(-1,1))/(1+k)
        y = encode(z)
        assert abs(sum(abs(a)**2 for a in y)-abs(z)**2)<1e-14
        for j in range(17):
            tau = j/7
            moved = [a*exp(1j*w*tau) for a,w in zip(y,rates)]
            restored = [a*exp(-1j*w*tau) for a,w in zip(moved,rates)]
            assert max(abs(a-b) for a,b in zip(restored,y))<1e-14
            beat = exp(1j*tau*log(2))/exp(1j*tau*log(3))
            angular = exp(1j*sign*.31)
            out = read(moved)*beat**(k+2)*angular**k
            t = tau*log(3/2)
            ref = z*exp(1j*(sign*k*.31-(k+2)*t))
            worst=max(worst,abs(out-ref))
assert worst < 1e-12
print("2176 oriented mode tests, maximum absolute error",worst)
