"""Check clock weights and finite-window form comparison for ball modes."""
import numpy as np
from scipy.special import spherical_jn, roots_legendre
from scipy.optimize import brentq

def modes(j,n):
    a=j
    out=[]
    while len(out)<n:
        if spherical_jn(j,a)*spherical_jn(j,a+1)<0:
            out.append(brentq(lambda x:spherical_jn(j,x),a,a+1))
        a+=1
    return np.array(out)

def test(j,n,N):
    k=modes(j,n)
    L=j*(j+1)
    x,w=roots_legendre(N)
    v=.5+.5*x[:,None]
    w=.5*w[:,None]
    u=k*v
    norm=abs(spherical_jn(j+1,k))/np.sqrt(2)
    y=v*spherical_jn(j,u)/norm
    dy=(spherical_jn(j,u)+u*spherical_jn(j,u,derivative=True))/norm
    assert np.allclose((w*y*y).sum(axis=0),1,rtol=1e-9)
    assert np.allclose((w*y*y*v**2).sum(axis=0),(2*k*k+4*L-3)/(6*k*k),rtol=1e-9)
    assert np.allclose((w*y*y/v**3).sum(axis=0),k*k/L,rtol=1e-9)
    df=np.exp(1j*u)*((dy+1j*k*y)/v+y/v**2)/np.sqrt(k)
    V=np.hstack((df,df.conj()))
    M=V.conj().T @ ((w*v*(1-v)/8)*V)
    t=M.diagonal().real[:n]
    assert np.all(t>=(k*k-L)/(24*k))
    freq=np.r_[k,-k]/4
    delta=freq[:,None]-freq[None,:]
    filt=np.sinc(8*delta/np.pi)**8
    scale=np.sqrt(M.diagonal().real)
    gap=max(abs(np.linalg.eigvalsh(M*filt/np.outer(scale,scale))-1))
    assert gap<.001
    return np.array([k[0],t[0],t[0]/k[0]**(1/3),t[-1]/k[-1],gap])

print("j k_first cost_first cost_first/k_first^(1/3) cost_12/k_12 max_relative_window_error")
for j in (2,8,32,128,512,2048,8192):
    a=test(j,12,1024)
    b=test(j,12,1536)
    assert np.allclose(a,b,atol=1e-9,rtol=1e-8)
    print(j,*[f"{q:.9g}" for q in b])
