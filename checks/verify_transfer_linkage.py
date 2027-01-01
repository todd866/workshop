"""Check lineage odds against explicit eight-configuration reproduction."""
from fractions import Fraction as Q
from verify_transfer_inheritance import words, children, fitness


def check():
    settings = 0
    for e in (0,10,25):
        W = {w:fitness(w,e,False) for w in words}
        mean = sum(W.values())/8
        s = max(W.values())/mean-1
        for mode,f in (("whole",1),("pair",Q(1,4)),("separate",0)):
            for m in (Q(0),Q(1,20),Q(1,2)):
                q = f*(1-2*m)**3
                for alt in (False,True):
                    r = -q if alt else q
                    for c in (Q(0),Q(1,100),Q(1,20)):
                        margin = r*s*s-c*(1+c-r)
                        N,D = Q(1),Q(0)
                        pop = {w:Q(1,8) for w in words}
                        for t in range(200):
                            before = (1+c-r)*N+s*D
                            old = N
                            N,D = (N+s*D)/(1+c),r*(D+s*N)/(1+c)
                            after = (1+c-r)*N+s*D
                            assert (after-before)*(1+c)==margin*old
                            if t<6:
                                def score(w):
                                    a,b,d = w
                                    return W[a^(alt and t%2),b,d]
                                mass = sum(pop[w]*score(w) for w in words)
                                nxt = children({w:pop[w]*score(w)/mass for w in words},mode,m)
                                pop = {w:nxt[w]*mass/(mean*(1+c)) for w in words}
                                assert sum(pop.values())==N
                                assert sum(v if score(w)>mean else -v for w,v in pop.items()) == (-D if alt else D)
                        if e==0 and m==Q(1,20) and c==Q(1,100):
                            print(mode,alt,float(margin),float(N),float(N/(99+N)))
                        settings += 1
    print(settings,"settings")


if __name__ == "__main__":
    check()
