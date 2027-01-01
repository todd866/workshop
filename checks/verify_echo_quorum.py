"""Recompute the 32-row Laplace certificate and both probability bounds."""
from verify_echo_contacts import base, mu, score, Q
from pathlib import Path
import re

N = 200_000_000
rate = Q(15,10**6)
gamma = Q(1,2_000_000)
delta = Q(5,10**16)
target = (21,22)
D = base+score(21,0)-320_000_000
fitness = [base+min(score(i,0),score(i,1)) for i in range(32)]
v = [rate if i in target else Q(0) for i in range(32)]


def laplace(i):
    def g(x):
        return x-x*x/2
    return fitness[i]/D*((1-mu)*g(v[i])+mu/5*sum(g(v[i^(1<<k)]) for k in range(5)))


def exp_lower(x):
    term = total = Q(1)
    for k in range(1,81):
        term *= x/k
        total += term
    return total


if __name__ == "__main__":
    # Construct the weights in increasing edit distance. Only the final
    # inequalities are needed, independently of how the weights were found.
    for d in (1,2,3):
        for i in range(32):
            if min((i^j).bit_count() for j in target) == d:
                approx = laplace(i)/(1-fitness[i]/D*(1-mu))
                v[i] = Q(int(Q(95,100)*approx*10**20),10**20)
    path = Path(__file__).resolve().parents[1]/"lean/mathlib/Unification/Signalling/EchoQuorum.lean"
    rows = re.findall(r"^  \((\d+), (\d+)\)",path.read_text(),re.M)
    assert len(rows)==32
    for i,(f,w) in enumerate(rows):
        assert int(f)==4*fitness[i] and int(w)==v[i]*10**20
        assert 0<=v[i]<=rate and laplace(i)>=(1+gamma)*v[i]+delta
    assert 12*2_000_000+86_000_000==110_000_000 and 2**12==4096
    assert min(fitness)/max(base+score(i,x) for i in range(32) for x in (0,1))*(1-mu)>Q(9993,10000)
    assert (1-rate/2)*Q(61,100)*Q(9993,10000)>Q(6095,10000)
    assert (1-rate/2)*Q(125001,125000)>1
    formation = N*(86_000_000*delta-rate/4096)
    retention = N*rate*Q(95,10000)
    miss = 1/exp_lower(formation)
    loss = 10**9/exp_lower(retention)
    print("failure bounds",float(miss),float(loss),float(miss+loss))
    assert miss+loss < Q(1,1000)
