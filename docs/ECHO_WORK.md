# Does a population still help when preparation costs work?

The [common drive](ECHO_DRIVE.md) uses two independently biased bits per kick. Here we pay for preparing them. The serial bound below applies to one continuously updated pair. [A pair with stored readings](ECHO_BUFFER.md) can exceed it. The benefit of parallel pairs depends on how strongly a single input can be polarised. The timing of preparation also matters.

## A thermal source

Start each bit in equilibrium with two states of equal energy. Raise the energy of the unwanted state to g in units of kBT. At equilibrium the preferred state has probability p = 1/(1+exp(−g)). Isolate the bit and lower the level suddenly, leaving the probabilities unchanged. The energy source and heat bath are supplied. A single equilibrium bath with no work input does not implement this cycle.

For a slow isothermal rise the mean work per bit is the integral of 1/(1+exp(x)) from zero to g, equal to ln(2p). Lowering the occupied upper level recovers (1−p)g on average. For a sudden rise from the initial uniform state followed by equilibration the initial charge is g/2. The same lowering step applies. Thus the expected work per **pair**, divided by kBT, is

    slow rise     2[ln(2p) − (1−p)g]
    sudden rise   (2p−1)g.

The excess for the sudden protocol is −ln(4p(1−p)). The slow limit equals the input relative entropy used in the preceding note. See [Preskill on two-level reset](https://www.preskill.caltech.edu/ph219/chap10_6A_2025.pdf#page=73) and the [nonequilibrium work bound](https://arxiv.org/abs/1104.5165).

These are expected net costs with work recovery. The budget excludes preparation time, address generation, votes, maintaining or recycling used bits, readout and work fluctuations. A slowly prepared input can be cheaper yet too late to be useful.

## Use the strongest input last

Write L = (2p−1)². One kick advances the relative bias by the map T(L,b) = [2L+(15+3L)b]/20. Applying x first then y gives an advantage of (y−x)/40 over the reverse order, independent of b. Every later step preserves the sign. Sorting any fixed supply from weak to strong therefore maximises final bias, provided that the drive has no additional time dependence.

The [numerical search](../checks/verify_echo_work.py) compares p from 0.501 to the cap in steps of 0.001. Round each pair cost up to the next 0.01 kBT grid point. At budget w, try every affordable last kick using the best earlier bias at the remaining budget. Monotonicity makes that recursion sufficient. The table reports the first grid budget to exceed the 0.09549 seed threshold for votes at 80% retention.

| Cap | Preparation | Budget in kBT | Probabilities used in order |
|---:|---|---:|---|
| 0.875 | Slow | 1.16 | 0.846, 0.874 |
| 0.875 | Sudden | 2.59 | 0.659, 0.813, 0.875 |
| 0.999 | Slow | 1.14 | 0.779, 0.916 |
| 0.999 | Sudden | 2.59 | 0.659, 0.813, 0.875 |

These are numerical optima for the menu. For a continuous lower bound, put x = 2p−1. Differentiating the slow pair cost gives ln((1+x)/(1−x)) ≥ 2x, so its cost is at least L. Sudden preparation costs at least 2L. Since one kick raises a nonnegative bias by at most L/10, any serial schedule starting at zero needs more than 0.9549 kBT slow or 1.9098 kBT sudden to cross the threshold.

## When the population earns an advantage

For equal-budget balanced vote trees at the four tested budgets of 1, 3, 10 and 30 kBT, a single pair wins for both caps and both protocols. There is a stronger comparison at larger budgets.

At p ≤ 0.875 the serial bias cannot exceed 0.339623. Every kick is bounded by the maximal-p kick, whose fixed point is 0.33962264. Nine independent pairs each given 27 maximal kicks, followed by two vote levels, reach 0.371185. The expected preparation bill is 153.76 kBT slow or 354.64 kBT sudden, rounded. This feasible schedule beats the single-state ceiling. It need not be the cheapest schedule to do so.

Relaxing the cap changes the conclusion. At p ≤ 0.999, a single pair reaches 0.89348 with a slow budget of 30 kBT on the grid. Every tree with a final 80% retention vote is bounded by 0.8. Thus a strong enough source removes the need to pool for this objective.

**Thesis.** A limit on local preparation can make a larger population useful even when total energy is abundant. Whether real systems face that limit requires an independent estimate of the achievable bias and the operating costs omitted here.

[Lean](../lean/mathlib/Unification/Signalling/EchoWork.lean) checks the update link, adjacent interchange and propagation identities. The thermal calculation, continuous lower bound and monotonicity arguments are on paper. Numerical values use floating point.

    (cd lean/mathlib && lake build Unification.Signalling.EchoWork)
    python3 -B checks/verify_echo_work.py
