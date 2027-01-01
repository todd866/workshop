# How long should a reader remember a changing environment?

A longer memory helps collect rare evidence but can retain evidence about an environment that has already changed. In the [partner game](SHARED_READER.md), increasing the switching probability shortens the optimal memory for each informative rule. It can also change which pattern is worth recording.

## What the two readers share

The environment switches between the two [delivery laws](ROUTE_DIVERSITY.md) with probability h per transfer, 0 ≤ h ≤ 1/2, with equal stationary probabilities. Draw the focal reader and the matching candidate from independent stationary histories conditional on the same **current** law. The other candidate has an independent history and current law. The matching candidate can be hard to identify because the other candidate can share the current law by chance. Readers sharing an entire environmental history would have extra correlations outside this calculation.

Each table selects a set of four-slot words. The flag is cleared independently before each transfer with probability 1/L, then raised if the current word belongs to the set. Use its stationary value. L is the mean number of transfers since clearing, including the current one. Memory capacity stays at one bit. Neither the table nor the clearing probability changes during a history.

## The optimum

Let p and q be the table's hit probabilities under the two laws. Write x and y for the probabilities of an empty flag conditional on the respective current laws. By symmetry, the preceding law differs from the current one with probability h. Hence

    Lx = (1−p)[1+(L−1)((1−h)x+hy)]
    Ly = (1−q)[1+(L−1)(hx+(1−h)y)].

The map contracts differences in the maximum norm by at most 1−1/L for finite L. The difference in raised-flag probabilities is D = x−y. Eliminating x and y gives

    A = (1−2h)(1−p)(1−q)
    C = pq+h[p(1−q)+q(1−p)]
    D = (q−p) / [A/L + (1−A−C) + CL].

The denominator equals one at L = 1 and stays positive. In particular 1−A−C = p(1−q)+q(1−p)+2h(1−p)(1−q)−h[p(1−q)+q(1−p)] ≥ 0. When p differs from q, C is positive because both laws give every word positive probability. Minimising the denominator yields

    L* = max(1, √(A/C)).

A decreases and C increases with h. At L = 1 the signal is independent of h. At every larger fixed L, the denominator increases with h since A multiplies 1/L−1 and C multiplies L−1. Thus faster switching cannot improve the best attainable score in this task.

## Which pattern wins?

Two readers with contrasts D and E achieve correct-choice probability 1/2 + DE/4. Maximising |D| and giving both populations the same winning rule therefore attains the joint optimum. This is a performance bound. The [earlier acquisition process](SHARED_READER.md) introduces only singleton variants and cannot generate the multiword tables in several rows below.

| Switch probability h | Raise flag when this many slots fail | Optimal mean length, approximately | Gain over 1/2 |
| ---: | --- | ---: | ---: |
| 0 | 4 | 19,777,332 | 0.0945 |
| 0.000001 | 4 | 2,100,406 | 0.000991 |
| 0.00001 | 3 | 102,993 | 0.0000715 |
| 0.0001 | 3 | 35,260 | 0.00000229 |
| 0.001 | 3 | 11,237 | 0.0000000335 |
| 0.01 | 2 or 4 | 280 | 6.17 × 10⁻¹⁰ |
| 0.25 | 2 or 4 | 40.5 | 1.78 × 10⁻¹² |
| 0.49, 0.499, 0.5 | Either parity, both readers using the same convention | 1 | 6.40 × 10⁻¹³ |

The three-failure rule accepts any single success. The two-or-four rule excludes zero failures. The rows are checked points, not an exhaustive list of transition locations. Gains are probabilities per decision before any charge for maintaining the reader. At h = 0.01 even a charge of one billionth of a correct decision per encounter would exceed the gain.

[Lean](../lean/mathlib/Unification/Signalling/SwitchingReader.lean) checks elimination, the response identity and strict comparisons for interior and boundary optima after clearing denominators. The [exact replay](../checks/verify_switching_reader.py) groups all 65,536 tables by their 1,500 unordered hit-probability pairs, bounds √(AC) by integer square roots and checks the winners including ties. The stationary conditioning and score interpretation are on paper.

    (cd lean/mathlib && lake build Unification.Signalling.SwitchingReader)
    python3 -B checks/verify_switching_reader.py
