"""Certify pairwise contests for a single vacancy, including mixed groups."""
from collections import Counter
from fractions import Fraction as F
from math import comb
from subprocess import run
from pathlib import Path
import sys

N, SCALE = 7, 1 << 50


def chain(n, d, k):
    """An ordered word of source types, and height above an open path."""
    r = 2*(n-1)
    b = r*(2*n+2)
    roots = {((q,),0): v for q,v in [(1,n-d),(2,d)] if v}
    ids = {s:i for i,s in enumerate(roots)}
    todo = list(ids)
    rows = []
    for word,i in todo:
        m = len(word)
        assert m-1+i < k
        moves = []
        if not i:
            if m == 1:
                for (t,_),v in roots.items():
                    if t != word:
                        moves.append((t,0,v))
            else:
                moves.append((word[:-1],0,r))
            for q,v in [(1,n-d),(2,d)]:
                fresh = v-word.count(q)
                if fresh:
                    moves.append((word+(q,),0,fresh*word[-1]*r))
        else:
            moves.append((word,i-1,r))
        if i < m+1:
            moves.append((word,i+1,word[(i-1)%m]*r))
        row = Counter()
        for w,l,rate in moves:
            if len(w)-1+l == k:
                count = (w+w)[:k].count(2)
                row[-1-count] += rate
            else:
                if (w,l) not in ids:
                    ids[w,l] = len(ids)
                    todo.append((w,l))
                row[ids[w,l]] += rate
        row[ids[word,i]] += b-sum(row.values())
        assert min(row.values()) >= 0
        rows.append(row)
    return roots, ids, rows


def solve(k, exe, limit, band):
    data = [f'7 {k} 192']
    for d in range(8):
        roots, ids, rows = chain(N,d,k)
        data.append(str(len(rows)))
        for s,i in ids.items():
            row = rows[i]
            data.append(f'{roots.get(s,0)} {len(row)} ' + ' '.join(f'{j} {v}' for j,v in row.items()))
    result = run([exe,str(limit),str(band)],input='\n'.join(data)+'\n',
                 text=True,check=True,capture_output=True)
    vals = {}
    for line in result.stdout.splitlines():
        d,e,w,a,b = map(int,line.split())
        vals[d,e] = (F(w,SCALE),F(a,SCALE),F(b,SCALE))
    assert len(vals) == 64
    return vals


def group(r):
    # Bernstein coefficients for probability of each composition conditional
    # on j specialist labels among n independent template draws. A clone
    # copies one uniformly chosen template. Otherwise use all labels.
    return [{k:(1-r)*(k==j)+r*F(j*(k==N)+(N-j)*(k==0),N)
             for k in range(N+1)} for j in range(N+1)]


def price(vals,r):
    # Population frequency after turnover equals the expectation of a random
    # packet from the winner. Split the change into between and within terms.
    m = group(r)
    for z in range(1,2*N):
        between = within = loss = F(0)
        for j in range(max(0,z-N),min(N,z)+1):
            h = F(comb(N,j)*comb(N,z-j),comb(2*N,z))
            for d in range(N+1):
                for e in range(N+1):
                    c = h*m[j][d]*m[z-j][e]
                    if not c:
                        continue
                    w,a,b = vals[d,e]
                    v,x,y = vals[e,d]
                    assert 0<=a+b<=w and 0<=x+y<=v and w+v<=1
                    between += c*(w*d/N+v*e/N-F(d+e,2*N))
                    within += c*(a+x-w*d/N-v*e/N)
                    loss += c*(1-a-b-x-y)
        yield between,within,loss



def raw_rows(k):
    """For each quotient state compare a labelled representative to the port laws."""
    from kit_trap import moves
    checked = 0
    for d in range(8):
        roots, ids, rows = chain(N,d,k)
        q = (1,)*(N-d)+(2,)*d
        for (word,i),idx in ids.items():
            m = len(word)
            j = m-1+i
            free = list(range(N))
            order = []
            for a in word:
                v = next(v for v in free if q[v]==a)
                free.remove(v)
                order.append(v)
            ports, stacks = [-1]*N, [()]*N
            for step in range(j):
                v = order[step%m]
                ports[v] = order[(step+1)%m]
                stacks[v] += (q[v]-1,)
            start = (order[j%m],tuple(ports),tuple(stacks),(0,)*N)
            row = Counter({idx:192})
            for (v,out,stack,_),rate in moves(start,2,q,(1,)*N,roam=True):
                total = sum(map(len,stack))
                if total == k:
                    dest = -1-sum(len(s) for a,s in zip(q,stack) if a==2)
                elif out[v] == -1:
                    z = v
                    while z in out:
                        z = out.index(z)
                    path = []
                    while z != -1:
                        path.append(q[z])
                        z = out[z]
                    dest = ids[tuple(path),0]
                else:
                    length = sum(a!=-1 for a in out)
                    z = v
                    for _ in range(total%length):
                        z = out.index(z)
                    cycle = []
                    for _ in range(length):
                        cycle.append(q[z])
                        z = out[z]
                    dest = ids[tuple(cycle),total-length+1]
                row[idx] -= 12*rate
                row[dest] += 12*rate
            assert row == rows[idx], (d,word,i)
            checked += 1
    return checked


def interval(v,r):
    # Normalized coefficients for D=(p'-p)/(p(1-p)); within is unnormalized.
    for j,(bt,wi,err) in enumerate(price(v,r),1):
        f = F(14*13,j*(14-j))
        yield (f*(bt+wi), f*(bt+wi+err), wi-err, wi+err)


def certify(v,k,eps):
    # Keep only paths of length <= 2L. Reciprocal gates may suppress each
    # designated event by at most epsilon. A designated hold remains available.
    factor = 1-128000*eps
    v = {x:tuple(a*factor for a in row) for x,row in v.items()}
    err = max(1-sum(v[d,e][1:])-sum(v[e,d][1:]) for d,e in v)
    assert 0<=err<F(1,3000000)
    if k==12:
        assert F(60621,100000)<v[7,0][0] and 1-v[0,7][0]<F(60622,100000)
    else:
        assert F(44027,100000)<v[7,0][0] and 1-v[0,7][0]<F(44028,100000)
    print(k, 'eps',eps,'max unallocated',float(err))
    # Quadratic Bernstein coefficients over an interval in the clonal rate.
    def controls(left,right):
        a = list(interval(v,left))
        b = list(interval(v,(left+right)/2))
        c = list(interval(v,right))
        middle = []
        for x,y,z in zip(a,b,c):
            middle.append(tuple(2*y[i]-(x[i^1]+z[i^1])/2 for i in range(4)))
        return a,middle,c
    allr = controls(F(0),F(1))
    # At r=1 every group is clonal, so the within term is exactly zero.
    for coeff in allr[:2]:
        assert all(x[2]>0 for x in coeff)
    for coeff in allr:
        levels = [(F(0),F(0))]
        for j,(lo,hi,_,_) in enumerate(coeff,1):
            g = F(j*(14-j),14*13)
            levels.append((F(j,14)+g*lo,F(j,14)+g*hi))
        levels.append((F(1),F(1)))
        assert all(x[1]<y[0] for x,y in zip(levels,levels[1:]))
    if k==12:
        assert all(x[0]>F(1,20) for coeff in allr for x in coeff)
        return
    for x,y,z in zip(*allr):
        assert x[0]>y[1] and y[0]>z[1]
    for coeff in controls(F(0),F(1,2)):
        assert all(x[0]>y[1] for x,y in zip(coeff,coeff[1:]))
        assert coeff[-1][1]<0
    assert all(x[1]<-F(29,1000) for x in allr[-1])
    assert all(x[1]<-F(29,1000) for x in allr[1])
    half = list(interval(v,F(1,2)))
    assert all(x[1]<-F(29,1000) for x in half)
    for r,positive in [(F(33346,100000),True),(F(33352,100000),False)]:
        lo,hi,_,_ = next(interval(v,r))
        assert (lo>0 if positive else hi<0)
    def eval_at(r,p):
        co = list(interval(v,r))
        return [sum(comb(12,j)*p**j*(1-p)**(12-j)*x[i] for j,x in enumerate(co)) for i in (0,1)]
    left,right = F(0),F(1)
    for _ in range(19):
        mid = (left+right)/2
        lo,hi = eval_at(F(0),mid)
        if lo>0:
            left=mid
        elif hi<0:
            right=mid
        else:
            break
    print('random assembly fixed point',float(left),float(right))
    assert F(37461,100000)<left<right<F(37464,100000)
    if eps==0:
        assert F(374624,10**6)<left<right<F(374627,10**6)


if __name__=='__main__':
    assert __debug__
    exe = str(Path(sys.argv[1]).resolve())
    # A race for one packet between homogeneous groups is a 2:1 hazard race.
    one = solve(1,exe,128,128)
    assert one[7,0][0] <= F(2,3) <= 1-one[0,7][0]
    assert 1-one[0,7][0]-one[7,0][0] < F(1,10**9)
    for k in [12,13]:
        print('raw transition rows',k,raw_rows(k))
        v = solve(k,exe,64000,1200)
        coarse = solve(k,exe,128,64)
        assert all(all(x<=y for x,y in zip(coarse[key],v[key])) for key in v)
        assert max(1-coarse[d,e][0]-coarse[e,d][0] for d,e in v)>F(1,2)
        print('specialist homogeneous win bracket',v[7,0][0],1-v[0,7][0])
        for eps in [F(0), F(1,10**12)]:
            certify(v,k,eps)
    print('composition, rate and population checks passed')
