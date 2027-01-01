"""Reversible preparation from difference ports. Python 3.10+, no packages."""
from bisect import bisect_right
from collections import Counter, defaultdict
from itertools import permutations, product
from math import isqrt

from kit_yield import (DIRECTIONS, EDGES, INDEX, STARTS, charge, move, ready,
                       record)

if not __debug__:
    raise RuntimeError("Enable assertions")

PAIRS = tuple(permutations(range(3), 2))
# Twice the complex difference output, in the exact basis (1, exp(2πi/3)).
ROOT = ((1,0), (0,1), (-1,-1))
DIFF = {(ROOT[i][0]-ROOT[j][0], ROOT[i][1]-ROOT[j][1]) for i,j in PAIRS}
assert len(DIFF) == 6 and all(x*x-x*y+y*y == 3 for x,y in DIFF)


def trials():
    """Emit all admitted ordered traces, including all absolute orientations."""
    for t,(a,b) in product(INDEX, STARTS):
        start = t,a,b
        end = charge(start)
        if end is None:
            continue
        for turns,phase in product(DIRECTIONS, product(range(3), repeat=3)):
            p, state, hits = list(phase), start, 0
            logs = [[], []]
            while hits < 13:
                site, = ready(EDGES, state)
                for i,(l,r) in enumerate(EDGES[1:]):
                    if site in (l,r):
                        logs[i].append(None if p[l] == p[r] else (p[l],p[r]))
                hits += site in EDGES[0]
                state = move(EDGES,state,site)
                p[site] = (p[site]+turns[site]) % 3
            assert end == state
            g = tuple(sum(4 if u is None else 1 for u in tape) for tape in logs)
            assert record(start,phase,turns)[3] == g
            # A paid winner costs at least 307. At 308 a full-price run
            # can afford the same count for every observed amount.
            k = tuple(63*x//307 for x in g)
            assert k == tuple(63*x//308 for x in g)
            yield tuple(tuple(row) for row in logs), k


def encode(tape):
    """Keep the first ordered pair intact. Ignore the positions of zeroes."""
    nonzero = [pair for pair in tape if pair is not None]
    i,j = nonzero[0]
    frame = (i,j,3-i-j)
    rank = 0
    for x,y in nonzero[1:]:
        rank = 6*rank + PAIRS.index((frame.index(x),frame.index(y)))
    return len(nonzero),rank


def replace(tape, rank):
    """Write a relative rank in place without changing any packet energy."""
    slots = [i for i,x in enumerate(tape) if x is not None]
    i,j = tape[slots[0]]
    frame = (i,j,3-i-j)
    output = list(tape)
    for pos in reversed(slots[1:]):
        rank,digit = divmod(rank,6)
        x,y = PAIRS[digit]
        output[pos] = (frame[x],frame[y])
    assert rank == 0
    return tuple(output)


def project(support, side):
    out = {}
    for pair,k in support.items():
        out[pair[side]] = max(out.get(pair[side], 0), k[side])
    return out


def recombine(support):
    a,b = (project(support,i) for i in (0,1))
    return {(x,y): (a[x],b[y]) for x,y in product(a,b)}


def requirements(support, fixed):
    if not fixed:
        return support
    need = tuple(map(max,zip(*support.values())))
    return {p:need for p in support}


def capacity(lengths, requests):
    count = sum(2**sum(k) for k in requests.values())
    available = 6**(sum(lengths)-2)
    d = isqrt(available//count)
    assert d*d*count <= available < (d+1)**2*count
    return d,count


class Exchange:
    """A permutation on one or two tapes and their dirty workspaces.

    First extend a partial renumbering by closing each open path. Then
    swap the digits of a code block with the requested cells. Conjugate
    back to the original rank order. This is its own inverse everywhere.
    """
    def __init__(self, lengths, requests, d):
        self.d = d
        self.radix = 6**(lengths[-1]-1)
        self.lengths = lengths
        self.position, self.starts, self.widths = {}, [], []
        self.limit = 0
        for shape,k in sorted(requests.items()):
            idx = self.rank(shape)
            self.position[idx] = self.limit
            self.starts.append(self.limit)
            self.widths.append(k)
            self.limit += d**len(k)*2**sum(k)
        assert self.limit <= 6**(sum(lengths)-len(lengths))
        for start in self.position.keys() - set(self.position.values()):
            end = start
            while end in self.position:
                end = self.position[end]
            self.position[end] = start
        self.undo = {b:a for a,b in self.position.items()}
        assert self.position.keys() == self.undo.keys()

    def rank(self, shape):
        return shape[0] if len(shape)==1 else shape[0]*self.radix+shape[1]

    def run(self, tapes, dirty):
        lengths,shape = map(tuple,zip(*map(encode,tapes)))
        assert lengths == self.lengths
        code = self.rank(shape)
        r = self.position.get(code,code)
        if r >= self.limit:
            return tapes,dirty
        j = bisect_right(self.starts,r)-1
        widths = self.widths[j]
        offset = r-self.starts[j]
        incoming, out = 0,[]
        for (tag,bits),k in zip(dirty,widths,strict=True):
            assert 0 <= tag < self.d and bits >= 0
            hi,lo = divmod(bits,2**k)
            incoming = (incoming*self.d+tag)*2**k+lo
            out.append(hi)
        for i in reversed(range(len(widths))):
            k = widths[i]
            offset,low = divmod(offset,2**k)
            offset,tag = divmod(offset,self.d)
            out[i] = tag,out[i]*2**k+low
        assert offset == 0
        dest = self.starts[j]+incoming
        old = self.undo.get(dest,dest)
        ranks = (old,) if len(widths)==1 else divmod(old,self.radix)
        return tuple(map(replace,tapes,ranks)),tuple(out)


def local_exchange(bank, tape, memory, width, side):
    """Act on this one link, before any inter-link exchange."""
    m,_ = encode(tape)
    tag,bits,reserve = memory
    radix = 2**width
    key = (side,bool(tape[-1])) if width == 1 and m == 4 else m
    if m <= 5:
        packed = bits >> width
    elif m >= 7:
        packed = bits*radix + reserve
    else:
        packed = bits
    (result,),((tag,packed),) = bank[key].run((tape,),((tag,packed),))
    if m <= 5:
        bits = packed*radix + bits%radix
    elif m >= 7:
        bits,reserve = divmod(packed,radix)
    else:
        bits = packed
    return result,(tag,bits,reserve)


def loan(lengths, memory, width):
    """Swap the specified number of bits each way, or do nothing."""
    if min(lengths) > 5:
        return memory
    weak = lengths.index(min(lengths))
    assert lengths[1-weak] >= 7
    out = list(memory)
    a,x,h = memory[weak]
    b,y,k = memory[1-weak]
    radix = 2**width
    out[weak] = a, x-x%radix+k, h
    out[1-weak] = b, y, x%radix
    return tuple(out)


def distributed(solo, tables, runs, width):
    bank = {}
    assert {m:sum(2**k for k in s.values()) for m,s in solo.items()} == {
        4:32,5:64,6:288,7:320,8:1536,9:1088,10:160,11:512,12:2688,13:1024,16:16,17:16}
    for m,s in solo.items():
        if m == 4 and width == 1:
            split = defaultdict(set)
            for tapes,_ in runs:
                for i,tape in enumerate(tapes):
                    size,rank = encode(tape)
                    if size == 4:
                        split[i,bool(tape[-1])].add(rank)
            assert len(split) == 4 and all(len(v)==1 for v in split.values())
            assert split[0,True] == split[1,False] == {132}
            assert split[0,False] == split[1,True] == {162}
            for key,values in split.items():
                shape, = values
                bank[key] = Exchange((4,),{(shape,):(3,)},25)
            continue
        extra = -width if m <= 5 else (width if m >= 7 else 0)
        assert min(s.values()) + extra >= 0
        req = {(p,):(k+extra,) for p,k in s.items()}
        bank[m] = Exchange((m,),req,25)
    assert len(project(tables[4,8],0)) == 2
    assert set(project(tables[4,8],0).values()) == {4}
    assert 3*6**3 < 2*25*2**4 <= 4*6**3
    assert 6**3 < 25*2**4 <= 2*6**3
    assert all(min(m) >= 6 or max(m) >= 7 for m in tables)
    touched = Counter()
    for tapes,need in runs:
        lengths = tuple(encode(t)[0] for t in tapes)
        top = 2**width-1
        for old in (((24,511,top),(24,511,top)),((4,219,1),(17,138,0)),((0,0,0),(0,0,0))):
            mid = tuple(local_exchange(bank,tapes[i],old[i],width,i) for i in (0,1))
            cleared = loan(lengths,tuple(pair[1] for pair in mid),width)
            for i,(tag,bits,_) in enumerate(cleared):
                m,shape = encode(tapes[i])
                assigned = solo[m][shape]
                assert assigned >= need[i] and tag == 0
                assert bits == (old[i][1] >> assigned) << assigned
                assert tuple(map(bool,mid[i][0])) == tuple(map(bool,tapes[i]))
            # With the winning parent still attached, addition modulo
            # 25 writes the rule into both cleared slots. Undo it first.
            for winner in range(25):
                codes = tuple((tag+winner)%25 for tag,_,_ in cleared)
                assert codes == (winner,winner)
                assert all((c-winner)%25 == 0 for c in codes)
            back = loan(lengths,cleared,width)
            for i in (0,1):
                assert local_exchange(bank,mid[i][0],back[i],width,i) == (tapes[i],old[i])
            touched[min(lengths)<=5] += 1
    print("width",width,"round trips with vs without swap",touched[True],touched[False])


def check():
    runs = list(trials())
    tables = defaultdict(dict)
    solo = defaultdict(dict)
    for tapes,k in runs:
        lengths,p = map(tuple,zip(*map(encode,tapes)))
        for i in (0,1):
            a = solo[lengths[i]]
            a[p[i]] = max(a.get(p[i],0),k[i])
        pool = tables[lengths]
        pool[p] = tuple(map(max,zip(k,pool.get(p,(0,0)))))
        assert tuple(map(replace,tapes,p)) == tapes
    assert (len(runs),len(tables),len(solo)) == (5184,68,12)
    for width in (1,2):
        distributed(solo,tables,runs,width)
    for fixed in (False,True):
        assert min(6**(m-1)//sum(2**(max(s.values()) if fixed else v)
                                 for v in s.values()) for m,s in solo.items()) == 6
    assert len(solo[4]) == 2 and set(solo[4].values()) == {4}
    small = tables[6,6]
    assert Counter(small.values()) == {(6,6):3,(4,4):4,(4,3):8,(3,4):8}
    for i in (0,1):
        assert Counter(project(small,i).values()) == {6:2,4:2,3:4}
    tests = 0
    for independent,fixed,d,total in [(False,True,25,94208),(True,True,15,262144),
                                      (False,False,62,15360),(True,False,40,36864)]:
        pools,limits = {},{}
        for lengths,s in tables.items():
            req = requirements(recombine(s) if independent else s,fixed)
            limits[lengths] = capacity(lengths,req)
            pools[lengths] = Exchange(lengths,req,d)
        assert min(limits.values()) == (d,total) == limits[6,6]
        assert [pair for pair,(n,_) in limits.items() if n==d] == [(6,6)]
        print("recombined",independent,"fixed",fixed,"max",d,"demand",total,
              "at bound",d*d*total,"above",(d+1)**2*total)
        for tapes,need in runs:
            lengths,shape = map(tuple,zip(*map(encode,tapes)))
            exchange = pools[lengths]
            widths = exchange.widths[exchange.starts.index(
                exchange.position[shape[0]*exchange.radix+shape[1]])]
            assert all(k <= w for k,w in zip(need,widths))
            for old in (((d-1,511),(d-1,511)),((1,137),(d//2,306)),((0,0),(0,0))):
                after,blank = exchange.run(tapes,old)
                assert blank == tuple((0,(x >> w) << w) for (_,x),w in zip(old,widths))
                assert exchange.run(after,blank) == (tapes,old)
                for a,b in zip(tapes,after):
                    assert [(u is None) for u in a] == [(u is None) for u in b]
                    assert next(filter(bool,a)) == next(filter(bool,b))
                tests += 1
        # Include shapes only reachable after re-pairing, boundaries of
        # every code block, and an arbitrary state outside the code.
        for lengths,exchange in pools.items():
            original = tuple(((0,1),)*m for m in lengths)
            for x,y in product(range(2),repeat=2):
                ranks = tuple(v*(6**(m-1)-1) for v,m in zip((x,y),lengths))
                tape = tuple(map(replace,original,ranks))
                state = tape,((d-1,511),(d-1,511))
                assert exchange.run(*exchange.run(*state)) == state
                tests += 1
            for j,start in enumerate(exchange.starts):
                widths = exchange.widths[j]
                for pos in (start, start+d*d*2**sum(widths)-1):
                    ranks = divmod(exchange.undo.get(pos,pos),exchange.radix)
                    tape = tuple(map(replace,original,ranks))
                    state = tape,((d-1,511),(0,0))
                    assert exchange.run(*exchange.run(*state)) == state
                    tests += 1
    print(len(runs),"admitted trials",len(tables),"length pairs",tests,"involution checks")


if __name__ == "__main__":
    check()
