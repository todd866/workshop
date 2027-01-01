# How long can a finite population preserve a response?

A population can eventually forget every cue and still preserve an established response for a time exponential in its size. This guarantee requires sufficiently independent errors. A single common reset mechanism removes it while leaving the conditional behaviour of every individual unchanged.

## A region that repairs small errors

Use the finite [two-exposure model](ECHO_SPACING.md) after withdrawal. At each simultaneous update each reader samples three old members independently with replacement. It uses the first unless the second and third agree, then independently redraws uniformly with probability 3/13. Let p be the fraction carrying the old cue, x a rival fraction and S the sum of all five squared fractions. From the [vote count](ECHO_RECURRENCE.md), a phase with fraction u has next probability

    M(u) = [3 + 50u(1 + u − S)]/65.

Track the region p ≥ 1/2 and each rival ≤ 13/100. Here S ≥ p² + (1−p)²/4 ≥ 5/16, while S ≤ p² + 13(1−p)/100. Substitution gives

    M(p) ≥ 261/520 = 1/2 + 1/520
    M(x) ≤ 333/2600 = 13/100 − 1/520.

The [Lean proof](../lean/mathlib/Unification/Signalling/EchoRetention.lean) checks the sum-of-squares decompositions and both inward bounds given the indicated inequalities. These are conditional means. Actual fractions can escape.

## A sufficient population budget

Given the old panel, the count of each phase is binomial with N trials. For a Bernoulli variable the centred log moment generating function has value and derivative zero at zero and second derivative at most 1/4 (the variance under exponential tilting). Integrating twice bounds it by λ²/8. Exponential Markov with λ = ±4δ therefore bounds either one-sided deviation of the fraction by exp(−2Nδ²). Apply this to the five possible exits with δ = 1/520 and sum over first exit times. For a start inside the region,

    P(exit by T) ≤ 5T exp(−N/135200).

The bound needs no independence between rounds. Thus N ≥ 135200 ln(500T) suffices for 99% retention throughout T updates. For a million updates this gives 2,708,073 readers. The bound is conservative. Each round costs at most 3N sampled indices and N writes. Reading the second and third first saves one read on agreement, giving at most (3−5/16)N expected reads for a round starting inside. These are operation counts with no assigned energy.

## Same individual noise, different population memory

Instead toss one redraw coin for the entire panel and on redraw give everyone the same uniform phase. Each individual's conditional law M is identical. A shared reset to any rival immediately exits, so survival through T updates is at most (53/65)^T for every N. Even a reset that happens to reproduce the cue erases dependence on earlier history. Two histories coupled to the same randomness differ after T updates with probability at most (10/13)^T. At 100 updates this is below 4.1 × 10⁻¹². With independent redraws a simultaneous reset also eventually occurs, but its per-round probability is (3/13)^N.

## Acquisition and maintenance have different population requirements

The [check](../checks/verify_echo_retention.py) verifies the margins exactly on 2,274 eligible count vectors at sizes 8, 16, 24, 32 and 40. It also samples 100 independent-noise trajectories per setting using conditional multinomial counts. Each row reports successes out of 100. The prepared panel starts at fractions (0.6,0.1,0.1,0.1,0.1). The other two columns start with a uniform source and two exposures of strength 1/6. Their endpoint test is deliberately weaker than continuous retention.

| Readers | Prepared, stayed inside for 500 updates | Gap 19, cue ≥ half after 500 | Gap 20, cue ≥ half after 500 |
|---:|---:|---:|---:|
| 1,000 | 0 | 41 | 35 |
| 10,000 | 100 | 50 | 37 |
| 100,000 | 100 | 51 | 45 |
| 1,000,000 | 100 | 70 | 38 |
| 10,000,000 | 100 | 97 | 16 |

At 1,000 readers, 70 prepared panels finished with at least half the readers carrying the cue despite every trajectory leaving the region. Exit need not mean erasure. The sampled frequencies have Monte Carlo uncertainty. They establish no minimum size.

Run `python3 -B checks/verify_echo_retention.py` from the repository root (CPython 3.12.3, seed 41307) and `lake build Unification.Signalling.EchoRetention` in lean/mathlib. The probability bounds above are analytic arguments. The model supplies global random sampling, synchronised updates and fresh randomness. The biological question is whether a population can afford sufficiently independent renewal while sharing its environment.
