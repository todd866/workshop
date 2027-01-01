# Can a resource budget select a higher-order code?

Three pairs of readers can afford at most two extra independent sources at once. Each pair has a separate average allowance. Under a condition on measured decision accuracy, these constraints determine a unique distribution of source access. At one allowance every pair of access flags is independent while the third flag is determined by the first two.

## What is supplied

Keep the six readers and midpoint decision from [Evolving contacts](ECHO_REWIRE.md). Each pair has one source. An extra source lets its second member obtain an independent stream. Allocate before seeing the target or observations. Outcomes depend on the number of extras, with fresh samples at each trial. The objective is expected accuracy. There is no reward for wiring, agreement or parity.

Let x, y and z be accuracy with zero, one and two extras. With 44 observations per reader, the [exact computation](../checks/verify_echo_capacity.py) gives

| Extras | Accuracy |
|---:|---:|
| 0 | 0.839122 |
| 1 | 0.861171 |
| 2 | 0.887549 |
| 3, if allowed | 0.919527 |

**A ceiling alone does not select coordination.** With just a cap of two, a fixed arrangement using two extras every time attains z. Now additionally assume each pair can draw an extra in at most a fraction r of trials in expectation, with 0 ≤ r ≤ 2/3. This could represent separate access budgets. The calculation does not derive their existence or guarantee feasibility with a small storage buffer.

## Which joint law wins?

Write p,q,t for probabilities of using zero, one and two extras. Expected load q+2t cannot exceed 3r. Let A = px+qy+tz. The exact gap is

    2[x + (3r/2)(z−x) − A]
      = (3r−q−2t)(z−x) + q(x+z−2y).

Here z > x and x+z > 2y. An optimal rule must use the entire average allowance and never use exactly one extra. To see that this bound is attainable, assign probability r/2 to each of 110, 101 and 011 and the remaining 1−3r/2 to 000. Each digit marks an extra source. Conversely, full use requires each pair to reach its own allowance. The three marginal equations force exactly those probabilities. The conclusion is unique for the distribution of a trial, leaving temporal order and implementation open.

At r = 1/2 all four patterns occur equally often. Every two flags are independent, yet their joint parity is even with certainty. For general r the covariance of two flags is r/2−r². Thus the all-or-two allocation persists across a range of budgets, while exact pairwise blindness is special to half access among positive allowances. With only a pooled average constraint the same load distribution wins but the recipients need not be symmetric.

A schedule cycling once through each of the four patterns ties the optimum in long-run frequencies. The same distribution also arises from the [triangle of phase comparisons](ECHO_LOOP.md) with odd sharing parity, since access and sharing are complementary. Neither implementation is forced.

## Can local rewiring find it?

At half access, return to all 1,728 signed configurations including repeated edges. If three pairs request an extra, choose two uniformly to receive one. This supplies a common capacity constraint and no preference for any edge. Each pair requests half the time before rationing, so its realised mean is feasible. Odd triangles never exceed capacity. Every other class either wastes some allowance or uses exactly one extra with positive probability.

| Rewiring probability per offspring | Stationary share of odd triangles |
|---:|---:|
| 0.01% | 96.50% |
| 0.1% | 64.82% |

These are floating-point iterations starting with stars. The exact accuracy of the best class is approximately 0.875442 versus 0.874360 for the runner-up. The [unchanged-offspring bound](ECHO_REWIRE.md) alone gives more than 91.9% at 0.01% rewiring. At 1% rewiring all triangles together occupy about 12.06% and paths form the largest class. In the earlier unconstrained calculation, repeated identical contacts dominated at 0.1%.

The sign of the accuracy condition matters. With one observation per reader x+z−2y is approximately −0.008094. Giving equal probability to one and two extras, choosing recipients uniformly, beats the four-pattern code at half access. The positive condition holds at the other tested lengths of 4, 12, 28 and 44.

**Thesis.** A higher-order relationship can be selected by the value of access to independent information. Both the physical availability of sources and the reader's response to additional evidence matter. A biological application would need measurements of those constraints. Counting samples alone does not determine their energetic cost.

## Verification

[Lean](../lean/mathlib/Unification/Signalling/EchoCapacity.lean) verifies the general gap, the half-budget optimum and equality conditions, the marginal equations and covariance identity. The interpretation of the constraints and distributional construction are on paper. Run `lake build Unification.Signalling.EchoCapacity` from `lean/mathlib`.

The [check](../checks/verify_echo_capacity.py) reuses the exact response distributions and local move enumeration, verifies the ranking after rationing, checks 201 rational budgets and iterates the same class matrices as the rewiring control. The numerical stationary shares have no certified error bounds. Run `python3 -B checks/verify_echo_capacity.py` from the repository root.
