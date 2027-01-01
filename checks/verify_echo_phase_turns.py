"""Locate folds of the stationary population with integer interval bounds."""
from math import lcm
from verify_echo_phase_stability import I,M,T,adj,solve,multiply,norm
from verify_echo_phase_choice import B,low,high,price,chance,cut,Q

N = range(98)


def coeffs():
    vals = []
    for i in I:
        a = (None,0,1)[i//32]
        v = []
        for e in (0,1):
            row = [(low[i%32]+(high[i%32]-low[i%32])*chance(a,b,Q(e))
                    -price*(a is not None))/B for b in (None,0,1)]
            v.append([row[0],row[1]-row[0],row[2]-row[0]])
        vals.append(v[0]+[y-x for x,y in zip(*v)])
    k = lcm(*(z.denominator for row in vals for z in row))
    return k,[[int(k*z) for z in row] for row in vals]


K,C = coeffs()


def system(z,v):
    # z = (frequencies, scaled normaliser, setting error).
    l,e = z[96:]
    dl,de = v[96:]
    q,p = sum(z[32:64]),sum(z[64:96])
    dq,dp = sum(v[32:64]),sum(v[64:96])
    g,A,H = [],[],[]
    for i,(a,b,c,d,f,h) in enumerate(C):
        x,w = z[i],v[i]
        fe = d*T+f*q+h*p
        fq,fp = b*T+f*e,c*T+h*e
        val = T*(a*T+b*q+c*p)+e*fe
        dv = dq*fq+dp*fp+de*fe
        grad = [0]*32+[fq]*32+[fp]*32+[0,fe]
        diff = [0]*32+[f*de]*32+[h*de]*32+[0,f*dq+h*dp]
        g.append(x*val)
        A.append([x*y for y in grad])
        A[-1][i] += val
        H.append([w*y+x*t for y,t in zip(grad,diff)])
        H[-1][i] += dv
    def mix(u,i):
        return M*u[i]+sum(u[j] for j in adj[i])
    def matrix(rows,s):
        out = []
        for i in I:
            r = [M*u+sum(t) for u,t in zip(rows[i],zip(*(rows[j] for j in adj[i])))]
            r[i] -= M*K*T*s[96]
            r[96] -= M*K*T*s[i]
            out.append([x//(M*K*T) for x in r])
        return out
    err = [(mix(g,i)-M*K*T*l*z[i])//(M*K*T*T) for i in I]+[sum(z[:96])-T]
    J = matrix(A,z)+[[T]*96+[0,0],[T*int(j in (21,85)) for j in N]]
    D = matrix(H,v)+[[0]*98,[0]*98]
    return err,J,D


def initial(m,high_branch):
    z = [0]*98
    z[9]=z[10]=(T-m)//2
    z[85]=5156*T//10000 if high_branch else m
    z[21]=m-z[85]
    z[96]=T
    z[97]=int(cut*T)
    return z


def point(z,m):
    for step in range(18):
        err,J,_ = system(z,[0]*98)
        r = err+[z[21]+z[85]-m]
        u = solve(J,[[w,T*int(i==97)] for i,w in enumerate(r)])
        if max(map(abs,r))<10**20:
            v = [row[1] for row in u]
            _,_,D = system(z,v)
            vv = solve(J,[[-sum(a*b for a,b in zip(row,v))//T] for row in D])
            return z,v,vv[-1][0]
        z = [x-row[0] for x,row in zip(z,u)]
    raise ArithmeticError("no centre")

def mv(a,x):
    return [sum(map(int.__mul__,row,x))//T for row in a]


def propose(high_branch):
    m = T-7758*T//10**8 if high_branch else 1152*T//10**10
    z,v,_ = point(initial(m,high_branch),m)
    for step in range(15):
        g,A,H = system(z,v)
        r = mv(A,v)
        r[-1] -= T
        if max(map(abs,g+r+[v[-1]]))<10**12:
            return z,v
        # Bordered Newton update, using the mass coordinate for elimination.
        tmp = solve(A,[[u,T*int(i==97)] for i,u in enumerate(g+[0])])
        d,w = map(list,zip(*tmp))
        tmp = solve(A,[[t-u,-b] for t,u,b in zip(r,mv(H,d),mv(H,w))])
        l,k = map(list,zip(*tmp))
        s = (v[-1]-l[-1])*T//k[-1]
        z = [a-b-s*c//T for a,b,c in zip(z,d,w)]
        v = [a-b-s*c//T for a,b,c in zip(v,l,k)]
    raise ArithmeticError("no fold proposal")


def inverse(a):
    n = len(a)
    r = solve(a,[[T*int(i==j) for j in range(n)] for i in range(n)])
    defect = multiply(r,a,T)
    for i in range(n):
        defect[i][i] -= T
    assert norm(defect)+n<T//4
    return r

def certify(high_branch):
    z,v = propose(high_branch)
    g,A,H = system(z,v)
    rad = 10**47
    assert min(z[:96])>rad and 0<z[-1]-rad<z[-1]+rad<T//2
    assert max(map(abs,z))<2*T and max(map(abs,v))<100*T
    assert all(abs(t)<=2*K for row in C for t in row)
    print("error, mass",z[-1]/T,(z[21]+z[85])/T,"min",min(z[:96])/T,flush=True)
    # Enclosures are tested in integer units of 10^-12.
    for centre,radius,lo in ((z[-1],rad,47458074442 if high_branch else 47428119775),
                             (z[21]+z[85],2*rad,999922440387 if high_branch else 115233)):
        assert lo*T < (centre-radius)*10**12 < (centre+radius)*10**12 < (lo+1)*T
    assert 47428119776 < 10**12*cut < 47458074442
    zero = [0]*98
    L = [row+zero for row in A[:-1]]+[zero+zero[:-1]+[T]]
    L += [a+b for a,b in zip(H,A)]
    grad = mv(A,v)
    grad[-1] -= T
    residual = max(map(abs,g+[v[-1]]+grad))+10000
    # Bound the change in the augmented derivative and the evaluation errors.
    err = 10**13*rad+196
    R = inverse(L)
    print("aug norm",norm(R)/T,"residual",residual/T,flush=True)
    assert 4*norm(R)*err < T*T and 2*norm(R)*residual < rad*T
    U = inverse(A)
    assert 4*norm(U)*err < T*T
    a = mv(U,[-x for x in mv(H,v)])
    defect = max(abs(u+w) for u,w in zip(mv(A,a),mv(H,v)))+2
    error = defect+err*(102+max(map(abs,a))//T+1)
    print("curvature",a[-1]/T,"allowance",2*norm(U)*error/(T*T),flush=True)
    assert 2*norm(U)*error<T*T
    assert 2*norm(U)*error*1000<T*T
    if high_branch:
        assert -12*T<a[-1]<-11*T
    else:
        assert 349*T<a[-1]<350*T


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("run without optimisation")
    for high_branch in (False,True):
        certify(high_branch)
