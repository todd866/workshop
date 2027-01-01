"""Exact-integer certificates for local stability in the 96-type phase game."""
from math import lcm
from verify_echo_phase_branches import edits
from verify_echo_phase_choice import low,high,price,cut,B,Q,chance

I = range(96)
M = 10**9
T = 10**105
adj = [edits(i) for i in I]


def coefficients():
    # Fitness at a pure abstaining, sign-zero or sign-one partner.
    actions = (None,0,1)
    rows = []
    for i in I:
        a = actions[i//32]
        j = i%32
        f = [(low[j]+(high[j]-low[j])*chance(a,b,cut)-price*(a is not None))/B
             for b in actions]
        rows.append((f[0],f[1]-f[0],f[2]-f[0]))
    k = lcm(*(v.denominator for row in rows for v in row))
    return k,[[int(k*v) for v in row] for row in rows]


K,C = coefficients()


def evaluate(x):
    q,p = sum(x[32:64]),sum(x[64:])
    f = [a*T+b*q+c*p for a,b,c in C]
    u = [v*w for v,w in zip(x,f)]
    g = [M*u[i]+sum(u[j] for j in adj[i]) for i in I]
    total = sum(g)
    out = [T*v//total for v in g]
    grad = [[(f[i] if i==j else 0)+(x[i]*C[i][j//32] if j>=32 else 0)
             for j in I] for i in I]
    dg = [[M*grad[i][j]+sum(grad[t][j] for t in adj[i]) for j in I] for i in I]
    dt = list(map(sum,zip(*dg)))
    jac = [[T*T*(v*total-g[i]*w)//(total*total) for v,w in zip(dg[i],dt)] for i in I]
    return [u-v for u,v in zip(out,x)],jac,total


def minus_identity(jac):
    return [[v-T*(i==j) for j,v in enumerate(row)] for i,row in enumerate(jac)]


def solve(A,Y):
    # Rounded elimination only proposes a solution or inverse.
    a = [r+s for r,s in zip(A,Y)]
    n = len(a)
    for i in range(n):
        k = max(range(i,n),key=lambda j:abs(a[j][i]))
        a[i],a[k] = a[k],a[i]
        piv = a[i][i]
        row = [v*T//piv for v in a[i][i+1:]]
        a[i][i+1:] = row
        for j in range(n):
            if j!=i:
                w = a[j][i]
                a[j][i+1:] = [u-w*v//T for u,v in zip(a[j][i+1:],row)]
    return [r[n:] for r in a]


def seed(m,y):
    x = [0]*96
    x[9]=x[10]=(10000-m)*T//20000
    x[21],x[85]=(m-y)*T//10000,y*T//10000
    for step in range(25):
        err,J,_ = evaluate(x)
        if max(map(abs,err))<10**10:
            return x
        delta = solve(minus_identity(J),[[v] for v in err])
        x = [v-w[0] for v,w in zip(x,delta)]
    raise ArithmeticError("Newton proposal failed")


def norm(a):
    return max(sum(map(abs,row)) for row in a)


def multiply(a,b,scale):
    cols = list(zip(*b))
    return [[sum(map(int.__mul__,row,col))//scale for col in cols] for row in a]


def certify(s,usage,paying,power,stable):
    assert __debug__
    x = seed(*s)
    err,J,total = evaluate(x)
    # Infinity-norm ball of radius rad/T. Entries of J and err are rounded down.
    rad = 10**32
    assert min(x)>rad and sum(x)+96*rad<2*T and total*2>K*(M+7)*T*T
    assert all(abs(v)<=2*K for row in C for v in row)
    inv = solve(minus_identity(J),[[T*(i==j) for j in I] for i in I])
    defect = minus_identity(multiply(inv,minus_identity(J),T))
    jerr = 96+10**10*rad
    assert 2*(norm(defect)+96+((norm(inv)*jerr+T-1)//T)) < T
    assert 2*norm(inv)*(max(map(abs,err))+1)<rad*T
    for group,ppm in ((x[21::32],usage),(x[32:],paying)):
        assert ppm*T <= (sum(group)-len(group)*rad)*10**6
        assert (sum(group)+len(group)*rad)*10**6 < (ppm+1)*T
    assert sum(x[21::32])>3*rad
    print("usage",sum(x[21::32])/T,"paying",sum(x[32:])/T,flush=True)
    scale = 10**72
    a = [[v*scale//T for v in row] for row in J]
    e = 96+(jerr*scale+T-1)//T
    for _ in range(power):
        e = 96+((2*norm(a)+e)*e+scale-1)//scale
        a = multiply(a,a,scale)
    bound = norm(a)+e
    trace = sum(a[i][i] for i in I)
    if stable:
        assert bound*10000 < stable*scale
    else:
        assert (trace-96*e)*10>967*scale
    print("power",power,"norm upper",bound/scale,"trace lower",(trace-96*e)/scale)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("run without optimisation")
    certify((0,0),0,117,32,9996)
    certify((9200,5156),920194,515611,34,0)
    certify((10000,5156),999948,515618,32,6400)
