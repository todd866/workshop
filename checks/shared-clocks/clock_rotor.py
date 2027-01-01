"""Direct finite density and permutation tests. Requires NumPy."""
from itertools import combinations
from math import sqrt
import numpy as np


def pt(rho):
    return rho.reshape(2,2,2,2).transpose(0,3,2,1).reshape(4,4)


def corner(rho):
    vec = np.array([[1,0,0,-1],[0,1,0,0]],float).T
    vec[:,0] /= sqrt(2)
    return vec.T @ pt(rho[:4,:4]) @ vec


def density(n,L,free=False):
    k = np.array([x.bit_count() for x in range(2**n)])
    E = np.sqrt(6*(n+3*k if free else 1+k))
    w = (E[None,:]-E[:,None])*L/2
    return np.exp(1j*w)*np.sinc(w/np.pi)/2**n


def product_controls():
    rng = np.random.default_rng(19)
    for n in range(2,7):
        for a in range(1,n):
            for side in combinations(range(n),a):
                if 0 not in side:
                    continue
                for _ in range(8):
                    def state(m):
                        v = rng.normal(size=(2,)*m)+1j*rng.normal(size=(2,)*m)
                        return v/np.linalg.norm(v)
                    axes = side+tuple(i for i in range(n) if i not in side)
                    v = np.multiply.outer(state(a),state(n-a)).transpose(np.argsort(axes)).flatten()
                    k = np.array([x.bit_count() for x in range(len(v))])
                    sym = np.array([v[k==i].mean() for i in k])
                    eig = np.linalg.eigvalsh(corner(np.outer(v,v.conj())))[0]
                    assert eig >= -4*np.linalg.norm(v-sym)-1e-12
                    yield 1


if __name__ == "__main__":
    for n in range(2,8):
        for L in (.001,.1,1,10,100,500,10000):
            rho = density(n,L)
            assert np.linalg.eigvalsh(corner(density(n,L,True)))[0] < 0
            M = corner(rho)
            u,v = rho[0,1]*2**n,rho[1,3]*2**n
            d = abs(u-v)**2/2/4**n
            assert abs(np.linalg.det(M)+d) < 1e-14
            assert np.linalg.eigvalsh(M)[0]<0
            if n == 3 and L in (1,10,100,10000):
                print(f"N=3 L={L} negative margin {-np.linalg.eigvalsh(M)[0]:.6g}")
        # Independent equatorial product mixture with a common random angle.
        phases = np.arange(n+1)*2*np.pi/(n+1)
        V = np.array([[np.exp(1j*t*x.bit_count()) for x in range(2**n)] for t in phases])
        mix = V.T @ V.conj()/len(phases)/2**n
        assert np.linalg.norm(mix-density(n,1e10))<1e-8
        assert abs(np.linalg.det(corner(mix)))<1e-14
    print("84 windows and 6 separable infinite-window controls passed.")
    print(sum(product_controls()),"random pure biseparable leakage checks passed.")
