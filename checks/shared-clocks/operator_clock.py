"""Finite positive shell factors, separate probe responses and inward recovery."""
import numpy as np
from scipy.linalg import expm,eigh

def function(a,f):
    d,q=eigh(a)
    return (q*f(d)) @ q.T

def propagate(loads,radii):
    ident=np.eye(len(loads[0]))
    mass=np.zeros_like(ident)
    for a,s in zip(loads,radii):
        v=expm(-a)
        mass=s*ident/2-v @ (s*ident/2-mass) @ v.T
    return mass

def probe(loads,radii,j):
    s=radii[j]
    p=propagate(loads[:j+1],radii[:j+1])
    v=np.eye(len(p))-2*p/s
    for a in loads[j+1:]:
        u=expm(-a)
        v=u @ v @ u.T
    return v

def test(loads,radii):
    n=len(loads)
    ident=np.eye(len(loads[0]))
    vs=[probe(loads,radii,j) for j in range(n)]
    for j,v in enumerate(vs):
        assert np.linalg.eigvalsh(v)[0]>0
        assert np.linalg.eigvalsh(vs[j+1]-v if j+1<n else ident-v)[0]>-1e-11
        extra=list(loads)
        eps=.07
        extra[j]=extra[j]+eps/radii[j]*ident
        dm=propagate(extra,radii)-propagate(loads,radii)
        assert np.linalg.norm(dm-radii[j]/2*(1-np.exp(-2*eps/radii[j]))*v)<1e-11
        for l in range(j+1,n):
            outer=list(loads)
            outer[l]=outer[l]+.11/radii[l]*ident
            both=list(extra)
            both[l]=outer[l]
            cross=propagate(both,radii)-propagate(outer,radii)-dm
            assert np.linalg.norm(cross+(1-np.exp(-.22/radii[l]))*dm)<1e-11
            assert np.linalg.eigvalsh(cross)[-1]<0
    u=ident
    err=0.
    for j in reversed(range(n)):
        prev=radii[j-1]*vs[j-1] if j else 0.
        k=(radii[j]*vs[j]-prev)/(radii[j]-(radii[j-1] if j else 0))
        inv=np.linalg.inv(u)
        a=function(inv @ k @ inv.T,lambda x:-.5*np.log(x))
        err=max(err,np.linalg.norm(a-loads[j]))
        u=u @ expm(-a)
    assert err<1e-10
    return err,np.linalg.norm(vs[0] @ vs[-1]-vs[-1] @ vs[0])

if __name__=='__main__':
    rng=np.random.default_rng(139)
    for dim in [2,4,8]:
        errs=[]
        for n in [2,4,8]:
            for _ in range(10):
                a=rng.normal(size=(n,dim,dim))
                errs.append(test(a @ a.transpose(0,2,1)*.07/dim,np.arange(1.,n+1)))
        print(dim,'max recovery error, max commutator norm',*np.max(errs,axis=0))
    # Compression of x² and the number operator to the span of |0>, |2>.
    a=np.diag([0.,1.5])
    x=np.array([[1,np.sqrt(2)],[np.sqrt(2),5]])/2
    vec=np.array([1/np.sqrt(2),-1])
    vec/=np.linalg.norm(vec)
    b=np.diag([0.,0.])
    for eps in [1e-3,1e-5,1e-7]:
        dm=propagate([a,eps*x],[1.,1.01])-propagate([a,b],[1.,1.01])
        val=vec @ dm @ vec/eps
        print('internal insertion',eps,val)
        assert val<0
    assert abs(val-(-.25*1.01+2*(.01+np.exp(-3)))/1.5)<1e-6
