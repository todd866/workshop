"""Exact zero of the discrete mixed gap and numerical symplectic checks."""
from fractions import Fraction as F
import numpy as np
from scipy.optimize import brentq


def radius(A,D):
    return brentq(lambda u:u-1-A/u-D/u**3,1,2+A+D**.25,xtol=1e-15)


def check_phase():
    r=F(1,50)
    b,c=1+r,1+2*r
    x=1/(1-b*b*c*c/(b+c+b*c))
    y,z=x*b,x*c
    D=x**3*(x-1)
    h=y*(y-1)-D/y**2
    assert 0<h<F(1,8)
    assert [v*(v-1)-D/v**2 for v in (x,y,z)]==[0,h,2*h]
    assert z-2*y+x==0
    print('exact h',h,'D',D,'U0',x,'gap difference',z-2*y+x)
    print('D, first gap, second gap, difference, ratio')
    for factor in (0,.5,1,2,10):
        d=factor*float(D)
        i,j,k=[radius(t*float(h),d) for t in range(3)]
        ratio=d*(i*j+i*k+j*k)/(i*j*k)**2
        gap=k-2*j+i
        assert abs(float(h)*gap-(j-i)*(k-j)*(k-i)*(ratio-1))<1e-13
        if factor!=1:
            assert gap*(factor-1)>0
        print(*(f'{v:.10f}' for v in [d,j-i,k-j,gap,ratio]))


def chart(x,mass,stiff):
    action,theta=np.split(x,2)
    w=lambda u: np.sqrt(mass**2+stiff/u**4)
    U=brentq(lambda u:u-1-action @ w(u)/u,1,10,xtol=1e-15)
    omega=w(U)
    E=action*omega/U
    beta=stiff/U**4/omega**2
    S=(2+2*beta) @ E
    scale=U**6*omega
    q=np.sqrt(2*action/scale)*np.cos(theta)
    p=-np.sqrt(2*action*scale)*np.sin(theta)
    B=(3-beta) @ (q*p)/U
    phi=theta+B*omega/(1+S)
    det=(1+8*(E @ np.sin(theta)**2)-4*((1-beta)*E @ np.cos(theta)**2))/(1+S)
    assert det>0
    return np.r_[q,p],np.r_[phi,action],det


def verify(rng,n):
    mass=np.r_[rng.uniform(.3,1,n-1),0.]
    stiff=rng.uniform(.2,1,n)
    stiff[0]=0
    x=np.r_[rng.uniform(.02,.12,n)/n,rng.uniform(-4,4,n)]
    dq,da=[],[]
    for v in np.eye(2*n)*1e-6:
        q,a,_=chart(x+v,mass,stiff)
        s,b,_=chart(x-v,mass,stiff)
        dq.append((q-s)/2e-6)
        da.append((a-b)/2e-6)
    dq,da=np.array(dq),np.array(da)
    J=np.kron([[0.,1.],[-1.,0.]],np.eye(n))
    err=np.max(abs(dq @ J @ dq.T-da @ J @ da.T))
    assert abs(np.linalg.det(da[n:,:n])-chart(x,mass,stiff)[2])<1e-7
    assert err<1e-6
    return err


if __name__=='__main__':
    check_phase()
    rng=np.random.default_rng(4)
    print('max two-form error in 100 checks:',max(verify(rng,2+i%5) for i in range(100)))
