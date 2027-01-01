# Can competition keep less accurate readers in circulation?

Two readers use the same [four-tick signal](TRANSFER_SPACING.md). Both read on tick one. Each has one saved credit for a second read on tick two (early), three (middle) or four (late). The middle schedule predicts best for 0 < p < 1. All three survive in the deterministic population when correct readers share a finite prize and each schedule starts present.

## What is scarce?

At each tick a single unit sits at the location indicated by the current sign. Each reader goes where its last reading points. A lone finder takes the unit. Two finders split it. A missed unit disappears. Pairings are random in a large population. Offspring inherit timing and their shares are proportional to expected intake over a block. Each block starts with the same two reading credits per individual. This isolates competition for the return on reading. It leaves the funding of the next block open.

Let p be the one-step sign correlation and f = (1−p)/2 the independent flip probability. Use 0 ≤ p < 1. Let H_i be expected correct ticks and D_ij expected ticks on which the two predictions differ. Counting shared and exclusive finds gives the focal payoff

    4 G_ij = 3 H_i − H_j + D_ij.

H_E = H_L = 3 + (p+p²)/2 and H_M = H_E + fp. In a disagreement one of two binary predictions must be correct. Predictions made one tick apart differ with probability f and those two apart with probability f(1+p). Summing these probabilities over ticks gives D_EM = 3f, D_EL = (3+p)f and D_ML = (2+p)f.

Subtract a common term from each column of 4G and divide by f to compare returns. Keep the original G for reproduction. The relative scores against shares e,m,l are

    E    3m + (3+p)l
    M    3p + 3e + (2+p)l
    L    (3+p)e + (2+p)m.

## What persists?

Equating the three returns gives the shares r below, with Z = 20+12p.

    r_E = (1−p)(8+6p)/Z
    r_M = (6+20p+6p²)/Z
    r_L = 6(1−p)/Z

For any different challenger mixture y, write d = y−r. Its advantage over r against y is

    dᵀGy = −f [4d_E² + 2d_M² + 2(1+p)d_L²]/4 < 0.

Against r every mixture ties. The strict loss against itself makes r evolutionarily stable within this strategy set. The middle schedule has a majority exactly when 3p²+7p > 2. At p = 1 all returns are identical and there is no selection.

For a product of independent signs, each flipping with probability 0.05, p = 0.9 raised to the order. These are model shares in percent.

| Order | Early | Middle | Late |
|---:|---:|---:|---:|
| 1 | 4.35 | 93.70 | 1.95 |
| 7 | 22.03 | 65.81 | 12.16 |
| 12 | 29.74 | 51.85 | 18.41 |
| 13 | 30.82 | 49.77 | 19.41 |
| 64 | 39.96 | 30.10 | 29.94 |

Give each reader its own supply and intake becomes H_i. The middle type then displaces the others from any interior start for 0 < p < 1 by repeated multiplication of relative numbers by the hit ratio. With sharing, a reader can earn a whole unit when a common rival misses. Different timing of errors matters even at equal accuracy.

## Does proportional reproduction converge?

Paper argument. Set P = Gy, B = yᵀP and update y′_i = y_i P_i/B. All P_i lie between 3/2 and 4 since each hit pays at least half. The score differences above imply P_i = c − a_i d_i for one common c depending on y, with a = f(1,1/2,(1+p)/2). Because deviations sum to zero, c lies between the smallest and largest P_i.

For a strictly positive starting mixture, K(y) = Σ r_i log(r_i/y_i) is finite and nonnegative. Apply log z ≥ 1−1/z to P_i/c and log z ≤ z−1 to B/c. Then

    K(y) − K(y′) = Σ r_i log(P_i/c) − log(B/c)
      ≥ Σ [r_i(P_i−c)/P_i − y_i(P_i−c)/c]
      = Σ a_i d_i² (P_i−a_i r_i)/(P_i c)
      ≥ (f/12) Σ d_i².

The last step uses a_i ≥ f/2, a_i r_i ≤ 1/2, P_i ≥ 3/2 and c ≤ 4. Summing bounds the series of squared deviations, so y tends to r. An absent type stays absent. At order seven, starting without late readers gives about 74% middle in the simulation. The model selects inherited variation and cannot invent a missing schedule.

The [reserve model](TRANSFER_PRECHARGE.md) lets each reader carry its own intake into the next block.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferContest.lean) checks the split identity, positive equal-return solution, challenger loss, majority criterion, relative payoff differences and cleared numerator for the log estimate in scaled integer algebra. The probability calculation, translation to real shares and convergence proof are on paper. [Exact checks](../checks/verify_transfer_contest.py) enumerate all eight sign paths at 101 grid points and five example orders. They compare the payoff differences and loss formula against direct resource accounting. Fifteen floating-point runs from three skewed starts at each example order reached the predicted shares within 0.00001 after 20,000 updates. Run `python3 -B checks/verify_transfer_contest.py` at the root and `lake env lean Unification/Signalling/TransferContest.lean` in lean/mathlib with imports built.

**Thesis.** A population can preserve several ways of attending to the same relationship because its members compete for what they find. This mechanism requires shared opportunities and synchronised starts. It does not establish a biological order threshold or individual learning.
