# Can competing stock readers coexist?

Allowing all 32 binary trigger sets on the five initial stock levels preserves the 43% reversal from [the two-rule comparison](TRANSFER_FREQUENCY.md). At 62% pooling, the two schedule classes admit 4 and 7 strict pure equilibria respectively, any positive frequency of refusal lowers group return relative to full sharing, and a strictly convex quadratic potential rules out attracting mixed fixed points.

## Interaction matrices and asymmetric conditional moments

Keep the 22-member groups, stock prior over levels 2 through 6 half-units, price 5000, interim weight 1/45, 62% pooled returns, global competition with positive fitness affine in pooled score, and the fixed shared clockwise direction for fourth-round refusals. Universal refusal here cancels only round four. Members are independently sampled from the population each generation. All decisions depend only on initial stocks.

For an ordered pair of initiating stocks x at position 0 and y at position j, sampling two distinct positions without replacement weights the centred, standardised stock-product matrix by the joint trigger indicator. Because x and y need not agree, exchangeability leaves seven distinct entries instead of five. Direct enumeration over the prior gives the joint probability p, the two trigger diagonals a and b, and the cross entry c. Zero row sums and trace 22p determine the remaining four entries.

    position 0 to other     d = −(a + c)/20
    position j to other     e = −(b + c)/20
    other diagonal          f = (22p − a − b)/20
    distinct others         g = −(d + e + f)/19

Contracting the fourth-round contrast row against its shift by j and summing over j from 1 to 21 with the round-four factor 378/5 and round-five factor 378 yields a 5 × 5 private interaction matrix and a 5 × 5 per-member group interaction matrix G. Across all 60 prefix-optimal orders, exactly two matrix pairs occur, realised by 30 orders each and represented by (1, 3, 7, 5, 9) and (1, 3, 7, 9, 5). Both private and group matrices are symmetric, and summing over any cue subset reproduces the single-rule slopes checked previously. Mixing 38% private and 62% group returns gives the symmetric 5 × 5 matrix M and the five-entry rare-gain intercept h.

## Strict pure equilibria and the 43% best response

Write p for the five-entry vector of marginal refusal probabilities by stock. Because every member decides from its own initial stock and refuses the same clockwise orientation, the probability-weighted marginal expected pooled gain from refusing at stock x is h_x + (M p)_x. Enumerating all 32 pure trigger sets at 62% pooling yields no zero marginal gains, so every pure equilibrium is strict.

| Representative order | Strict pure equilibria | Best response at 43% six-only |
|---|---:|---|
| 1, 3, 7, 5, 9 | 4 | Always share () |
| 1, 3, 7, 9, 5 | 7 | Refuse on 6 only (6,) |

Both schedules share the four equilibria (), (6,), (2, 3, 5, 6) and (2, 3, 4, 5, 6). The second schedule adds (2,), (2, 6) and (2, 3, 6). At 43% six-only readers and 57% full sharers, every coordinate of 100 h + 43 M e_6 is nonzero, and the unique best response among all 32 trigger sets matches the two-rule reversal.

## Welfare, potential and dynamics

Each interaction between two refusals enters the marginal comparison twice when summed over initiators, so the group calculation halves the quadratic term. Group welfare relative to full sharing is W(p) = 22(g · p + p^T G p / 2), where g is the five-entry group intercept vector. Every row satisfies the exact bound g_x + (1/2) ∑_y max(0, G_{x,y}) < 0, which forces W(p) < 0 for every nonzero vector p in [0, 1]^5. Only always sharing avoids a group loss, and universal refusal gives W = −4504. [Correction](TRANSFER_SEATING.md) highlights the factor 22 for possible initiators. The prior value −2252/11 omitted this factor. The signs and the selection potential are unchanged.

Exact Gaussian elimination yields five strictly positive pivots for M in both schedule classes, so M is symmetric positive definite. Relative to an unconditional sharer facing the same population, the expected pooled score of pure rule s with indicator vector c_s is c_s · (h + M p), giving the exact quadratic potential

    F(p) = h · p + p^T M p / 2.

Universal refusal attains the unique global maximum (a convex function on a cube is bounded above by its values at vertices) F = 19434/275 in both classes despite its negative welfare.

Under discrete proportional reproduction with positive fitness affine in expected pooled score, one generation shifts p by Δp and changes F by Δp · (h + M p) + Δp^T M Δp / 2. For fitness equal to a common baseline plus β times expected score, with β positive, the linear term equals fitness variance divided by β times mean fitness, so it is strictly positive at every nonstationary mixture, while positive definiteness makes the quadratic remainder nonnegative. Thus F increases strictly at every nonstationary mixture.

No mixed fixed point can be attracting. Any mixture supported on at least two distinct trigger sets admits a mass-transfer direction between them that changes p by a nonzero vector d. Because M is positive definite, F is strictly convex along d, so F(p + ε d) + F(p − ε d) − 2 F(p) = ε^2 d^T M d > 0 (and at a tied fixed point both signs increase F). Arbitrarily close states therefore have strictly higher potential and cannot return under monotone ascent. No general convergence claim for arbitrary interior orbits is made here.

The [stock misreading comparison](TRANSFER_MISREADING.md) tests independent and shared interruption.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferRepertoire.lean) proves the asymmetric contraction identity, the quadratic potential expansion and the two-sided perturbation identities over integers after clearing denominators. [Exact arithmetic](../checks/verify_transfer_repertoire.py) builds the two matrix pairs across all 60 prefix-optimal orders, checks symmetry, single-cue slope sums, exact positive pivots, welfare row bounds, all 32 candidates for pure equilibrium (4 versus 7 qualify), the 43% best response across all 32 rules, and the exact universal-refusal potential and welfare. The random-group expectation formulas, the marginal-probability representation under independent inheritance, the positive definiteness and welfare deductions from the certificates, the fitness variance argument and the continuity step from higher nearby potential to non-attraction are on paper.

    python3 checks/verify_transfer_repertoire.py
    cd lean/mathlib
    lake build Unification.Signalling.TransferRepertoire

**Thesis.** A shared reader can be stable and economically valuable even when selection also stabilises rules that disrupt sharing. This calculation leaves open the effects of mixed orientations, responsive partners, mutation and correlated inheritance.
