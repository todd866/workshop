# When should daughters stop sharing a defence?

A protective response can still help the cell that carries it when passing it to one more daughter has already become a liability. At 75% environmental retention in this model, that happens at division five. The daughter gets one useful generation and leaves descendants carrying an increasingly obsolete instruction.

## A finite inherited stock

Use the [decision and expiry model](ECHO_EXPIRY.md), with one binary division per tick. The environment persists with probability ρ and otherwise redraws uniformly. An informative disagreement refreshes the instruction with probability q = 2/25. Write u = 1 − q. At stationarity the last refresh was j divisions ago with probability q u^(j−1). Conditional on that age, the mean gain in probability of a correct response over the 92% default is

    g(j) = (75ρʲ − 17)/5000.

A refresh supplies n ≥ 1 identical copies. One suffices to act. Between refreshes copies can neither multiply nor disappear, and branches cannot exchange them. Follow a uniformly sampled daughter at each division. Partition can depend on age and stock but is independent of the acquired label, hidden environment and encounters. Reproductive success is held equal.

In the tree without further refreshes, Mⱼ occupied descendants cover Mⱼ/2ʲ of lineages at age j. Keeping all copies together covers 1/2ʲ. Sharing as evenly as possible covers min(n,2ʲ)/2ʲ. Independent fair allocation of each copy covers 1 − (1 − 2⁻ʲ)ⁿ in expectation, the [turnover formula](ECHO_TURNOVER.md) with survival 1/2.

## What an extra occupied branch commits its descendants to

Start with M₀ = 1. Each occupied parent leaves at least one occupied daughter. Thus bⱼ = Mⱼ − Mⱼ₋₁ counts new occupied branches and their cumulative number cannot exceed min(n,2ʲ) − 1. Set

    wⱼ = q u^(j−1) g(j)/2ʲ
    Tⱼ = Σᵢ≥ⱼ wᵢ
       = q u^(j−1)/(5000 × 2ʲ) × [75ρʲ/(1−uρ/2) − 17/(1−u/2)].

The geometric sums converge absolutely. Substituting Mⱼ = 1 + Σᵢ≤ⱼ bᵢ into Σⱼ Mⱼ wⱼ gives T₁ + Σⱼ bⱼ Tⱼ. Each extra branch earns its entire future contribution. That contribution is positive exactly when

    75ρʲ(2−u) > 17(2−uρ).

For 0 ≤ ρ < 1 let J be the last positive index, or zero if none. The positive values decrease because Tⱼ − Tⱼ₊₁ = wⱼ and a positive tail requires positive current gain. Replacing negative tails by zero gives an upper bound. For these decreasing weights the largest cumulative branch count at every age through J maximises the sum by summation by parts. Even division through J attains those counts. Giving the entire stock of each occupied parent to one daughter thereafter avoids every negative term, attaining the bound. If J = 0 the first lineage is still compulsory. Allowing disposal would change that constraint.

The smallest stock attaining maximum coverage through J is 2ᴶ. With exactly that many copies, even division needs no timer. At J every occupied cell has just one indivisible copy. Larger stocks can tie by keeping surplus copies together after J.

## Accuracy gain in percentage points at ρ = 0.75

| Copies | Always even | Independent | Best allowed |
|---:|---:|---:|---:|
| 1 | 0.04352 | 0.04352 | 0.04352 |
| 8 | 0.12266 | 0.11110 | 0.12266 |
| 16 | 0.12562 | 0.12000 | 0.12562 |
| 32 | 0.12315 | 0.12215 | 0.12562 |
| 64 | 0.11730 | 0.11949 | 0.12562 |
| 128 | 0.10944 | 0.11368 | 0.12562 |

The differences are small. Random partition can beat compulsory equal sharing at large stocks. It never beats the best allowed schedule here. This is an accuracy comparison with no energetic charge, differential survival or evolution of the partition machinery.

[Huh and Paulsson](https://www.nature.com/articles/ng.729) studied stochastic partition at division. [Guan et al.](https://pmc.ncbi.nlm.nih.gov/articles/PMC3454879/) reported inherited stress protection in yeast. Neither establishes the copy threshold or a one-copy response in this example.

## Verification

[Lean](../lean/mathlib/Unification/Signalling/EchoDivision.lean) proves the occupied-daughter bound, the algebraic tail recurrence and finite prefix comparison for integer weights. Finite rational weights admit common scaling. The series argument and construction above are on paper. Run `lake build Unification.Signalling.EchoDivision` from `lean/mathlib`.

The [exact check](../checks/verify_echo_division.py) optimises over every integer daughter split by dynamic programming through the last useful age, then keeps copies together when all future gains are nonpositive. It compares the formula for stocks 1 through 32 at five retention values. Run `python3 -B checks/verify_echo_division.py` from the repository root.
