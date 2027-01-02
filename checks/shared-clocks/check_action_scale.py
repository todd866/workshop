"""Two-level selection on oscillator action. Python 3.12, standard library."""
from math import cos, tau
from random import Random
from statistics import median, pstdev


def fraction(x, y, phase_only):
    # x=(log2 J, phase). Evaluate by amplitude ratio to avoid overflow.
    ratio = 1.0 if phase_only else 2**(-abs(x[0]-y[0])/2)
    return 0.5 + ratio*cos(x[1]-y[1])/(1+ratio*ratio)


def scores(group, phase_only):
    s = [0.0]*len(group)
    for i, x in enumerate(group):
        for j in range(i):
            p = fraction(x, group[j], phase_only)
            s[i] += p
            s[j] += p
    return s


def run(seed, shift=0, local=True, collective=True, phase_only=False, migration=.1, jitter=.2):
    r = Random(seed)
    g, n = 32, 8
    pop = [[(r.uniform(-8, 8)+shift, r.random()*tau)
            for _ in range(n)] for _ in range(g)]
    records = []
    for t in range(301):
        rows = [scores(group, phase_only) for group in pop]
        weights = [sum(row) for row in rows]
        if t in (0, 100, 300):
            a = [x[0] for group in pop for x in group]
            records.append((median(a), pstdev(a), sum(weights)/(g*n*(n-1))))
        if t == 300:
            break
        parents = r.choices(range(g), weights=weights if collective else None, k=g)
        children = []
        for parent in parents:
            child = []
            for _ in range(n):
                j = r.randrange(g) if r.random() < migration else parent
                a, p = r.choices(pop[j], weights=rows[j] if local else None)[0]
                # Multiplicative action mutation and phase jitter. No clipping.
                child.append((a+r.uniform(-jitter,jitter), (p+tau/4+r.uniform(-.08,.08)) % tau))
            children.append(child)
        pop = children
    return records


def main():
    results = {}
    for name, settings in [('both', {}), ('members only', dict(collective=False)),
                           ('groups only', dict(local=False)), ('neutral', dict(local=False, collective=False)),
                           ('phase only', dict(phase_only=True)), ('high noise', dict(jitter=.8)), ('high neutral',dict(jitter=.8, local=False, collective=False))]:
        runs = [run(seed, **settings) for seed in range(16)]
        results[name] = [r[-1][1] for r in runs]
        for t, block in zip([0, 100, 300], zip(*runs)):
            centers, spreads, efficiencies = zip(*block)
            print(name, t, 'median spread, yield, range of centers',
                  *(round(x,5) for x in (median(spreads), median(efficiencies),
                                         min(centers), max(centers))), flush=True)
        if name == 'both':
            for seed, records in enumerate(runs):
                scaled = run(seed, shift=10)
                for (a, b, c), (x, y, z) in zip(records, scaled):
                    assert max(abs(x-a-10), abs(y-b), abs(z-c)) < 1e-9
            print('matched 1024-fold action rescaling', flush=True)


    for a, b in [('both','neutral'), ('high noise','high neutral')]:
        print(a, 'narrower than neutral', sum(x < y for x,y in zip(results[a],results[b])), '/16')
    # Aligned, opposite and unequal amplitudes. No preferred absolute value.
    from math import pi
    assert fraction((0,0), (0,0), False) == 1
    assert fraction((0,0), (0,pi), False) == 0
    assert fraction((0,0), (2,0), False) == .9


if __name__ == '__main__':
    main()
