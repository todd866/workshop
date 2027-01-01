"""Entire accessible odd-odd blocks and second moments of the reference readout."""
import numpy as np
from scipy.special import spherical_jn,roots_legendre
from scipy.optimize import brentq

def channel(j,n):
    roots=[]
    for a in range(j,j+40):
        if spherical_jn(j,a)*spherical_jn(j,a+1)<0:
            roots.append(brentq(lambda z:spherical_jn(j,z),a,a+1))
        if len(roots)==3: break
    k=np.array(roots)
    x,w=roots_legendre(n)
    v=(1+x[:,None])/2
    u=k*v
    y=v*spherical_jn(j,u)
    dy=spherical_jn(j,u)+u*spherical_jn(j,u,derivative=True)
    D=np.exp(1j*u)*((dy+1j*k*y)/v+y/v**2)/(np.sqrt(k)*abs(spherical_jn(j+1,k))/np.sqrt(2))
    M=D.conj().T @ ((w[:,None]*v*(1-v)/16)*D)
    return k/4,M.diagonal().real,abs(M[0,1])

def run(j,l,b,n):
    e,t,x=channel(j,n)
    f,u,y=channel(l,n)
    a,c=e[1]-e[0],f[1]-f[0]
    # Next radial excitation, one in each channel, or an added pair anywhere.
    assert max(a,c)+b<min(e[2]-e[0],f[2]-f[0],a+c,2*channel(2,n)[0][0])
    assert b<np.pi/4
    M=np.array([[t[0]+u[0],x,y],[x,t[1]+u[0],0],[y,0,t[0]+u[1]]])
    vals,U=np.linalg.eigh(M)
    r=max(0,1-abs(a-c)/b)
    mean=(M[1,1]+M[2,2])/2
    base=(M[1,1]-M[2,2])**2/4+(x*x+y*y)/2
    # Non-overlap has no interference. Only the lower branch sees a 2x2 block there.
    lo=1 if a<c else 2
    block=M[np.ix_([0,lo],[0,lo])]
    z,V=np.linalg.eigh(block)
    probs=[]
    variances=[]
    for sign in (1,-1):
        full=r*(U[1]+sign*U[2])**2/2+(1-r)*U[3-lo]**2/2
        short=(1-r)*V[1]**2/2
        assert abs(sum(full)+sum(short)-1)<1e-12
        assert abs(vals @ full+z @ short-mean)<1e-11
        var=(vals-mean)**2 @ full+(z-mean)**2 @ short
        assert abs(var-(base+sign*r*x*y))<1e-11
        probs.append(full)
        variances.append(var)
    tv=sum(abs(probs[0]-probs[1]))/2
    return np.array([abs(a-c),r,mean,*variances,tv])

print("j l width beat overlap mean variance_plus variance_minus TV")
for j,l,b in [(2,2,.5),(2,3,.5),(2,3,.1),(2,3,.01),(3,4,.5)]:
    result=run(j,l,b,128)
    assert np.allclose(result,run(j,l,b,256),atol=1e-11,rtol=1e-10)
    print(j,l,b,*[f"{z:.10g}" for z in result])

print("n beat n^3*beat adjacent coupling / (k log(k)/4) overlap_at_width_1e-5")
v,w=roots_legendre(1800)
v=.5+.5*v[:,None]
for n in (4,8,16,32,64,128):
    k=np.array([brentq(lambda z:spherical_jn(2,z),(i+.5)*np.pi,(i+1)*np.pi)
                for i in range(n,n+3)])
    u=v*k
    D=np.exp(1j*u)*(2*spherical_jn(2,u)/v+k*spherical_jn(2,u,derivative=True)+1j*k*spherical_jn(2,u))
    D/=np.sqrt(k)*abs(spherical_jn(3,k))/np.sqrt(2)
    M=D.conj().T @ ((w[:,None]*v*(1-v)/16)*D)
    beat=abs(np.diff(k,n=2)[0])/4
    assert beat>0 and min(abs(M[0,1]),abs(M[1,2]))>0
    print(n,beat,n**3*beat,abs(M[0,1])/(k[0]*np.log(k[0])/4),max(0,1-beat/1e-5))
assert beat<1e-5
