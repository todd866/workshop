"""Local pair-payoff dynamics and independent conserved-integral check."""
import numpy as np
from scipy.integrate import solve_ivp,quad
from scipy.optimize import brentq

R,rate = 2.,.025
def mass(e,f):
    a=np.sqrt(1-(2*e-e*e)/R)
    return R/2*(1-(a-f/R)**2)
def slope(e,f):
    a=np.sqrt(1-(2*e-e*e)/R)
    return (1-e)*(a-f/R)/a
def invert(m,f):
    a=np.sqrt(1-2*m/R)+f/R
    return 1-np.sqrt(1-R*(1-a*a))
def score(e,f):
    y=mass(e,f)/rate
    return np.mean(1/(1+(y[:,None]-y)**2))

def run(n):
    f=np.linspace(.43,.37,n)
    e0=np.linspace(.30,.50,n)
    lo,hi=min(mass(e0,f)),max(mass(e0,f))
    assert max(mass(0,f))<lo<hi<min(mass(1,f))
    def equilibrium(ids):
        def residual(m):
            return sum(quad(lambda e:1/slope(e,f[i]),e0[i],invert(m,f[i]))[0] for i in ids)
        return brentq(residual,lo,hi,xtol=1e-14)
    def evolve(cut):
        weights=np.ones(n-1)
        if cut:
            weights[n//2-1]=0
        def rhs(_,e):
            diff=np.diff(mass(e,f))
            current=weights*diff/(1+(diff/rate)**2)**2
            return slope(e,f)*np.diff(np.r_[0,current,0])
        sol=solve_ivp(rhs,(0,40*n*n),e0,method='BDF',atol=1e-13,rtol=1e-11)
        assert sol.success
        e=sol.y[:,-1]
        groups=np.split(np.arange(n),2) if cut else [np.arange(n)]
        roots=[equilibrium(ids) for ids in groups]
        for ids,m in zip(groups,roots):
            assert max(abs(mass(e[ids],f[ids])-m))<1e-9
        return e,roots
    whole,one=evolve(False)
    broken,two=evolve(True)
    gap=(two[0]-two[1])/rate
    gain=.5*gap**2/(1+gap**2)
    assert abs(score(whole,f)-1)<1e-12
    assert abs(score(broken,f)-(1-gain))<1e-8
    assert min(np.diff(whole,2))>0
    cost=.5
    assert gain<cost<n*gain
    print(n,*(f'{v:.7f}' for v in (score(e0,f),score(broken,f),score(whole,f),
          one[0],gain-cost,n*gain-cost)))

if __name__=='__main__':
    print('N initial split connected selected_mass private_gain group_gain')
    for n in [4,8,16,32,64]:
        run(n)
