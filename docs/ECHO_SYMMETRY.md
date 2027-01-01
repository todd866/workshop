# What does a difference between half-cycles tell us?

A model can fit all five cycle averages and miss a consistent difference within the cycle. In experiment 12 of [Duveau et al. (2024)](https://doi.org/10.7554/eLife.88750), all 15 chambers at periods of 48, 96 and 192 minutes show larger increments during OFF than ON under four counting choices. The [single-state cubic fit](ECHO_MOMENTS.md) predicts equal increments at matching phases. Increasing the number of absolute mismatch signals alone preserves this prediction.

## A symmetry test for a population

Let F and G advance the entire population through the first and second halves. Let J exchange the two conditions, with J² equal to the identity and GJ = JF. A periodic state x satisfies GFx = x. Its partner y = JFx satisfies Fy = Jx and GFy = y. If the periodic state is unique, y = x and Fx = Jx.

Compare corresponding windows with readers satisfying off(Jz) = on(z). A unique periodic response then gives off(Fx) = on(x). Every function of a collection of individually invariant features preserves their invariance, including interactions of arbitrary order. For the cubic example J sends x to 1−x and swaps the input levels, leaving absolute mismatch unchanged.

With multiple cycles the partner has the opposite reading difference. Equal weights on paired cycles cancel exactly. Unequal weights can expose an asymmetry even if the equations retain the exchange symmetry. A two-state example in [Lean](../lean/mathlib/Unification/Signalling/EchoSymmetry.lean) shows why the uniqueness condition matters. The proofs concern periodic states and deterministic readings. Convergence to a cycle and the biology of the reader remain open.

## Checking the time series

Join Figure 2a and b to Figure 2 supplement 2 by experiment, strain, position and period within the reported frame limits. Keep six-minute windows with numeric cumulative observations and the same medium label at both endpoints. For each window find its two neighbours exactly half a period earlier and later, both in the opposite condition. Subtract their mean from the central window and orient the sign as OFF minus ON. This cancels a linear drift in the window measurement. Average separately by central label within each chamber.

The table counts chambers with positive average contrast for **both** choices of central label. Columns A through D use the same windows.

- A takes the increment of Cumulative.Relative.New, checked against N.Cells.New divided by N.Cells.Tracked.In at the end.
- B takes that cell ratio at the start.
- C and D divide N.Divisions by N.Cells.Tracked.In at the start and end respectively.

| Experiment | Minutes | Chambers | A | B | C | D |
|---|---:|---:|---:|---:|---:|---:|
| 12 | 24 | 5 | 1 | 4 | 3 | 4 |
| 12 | 48 | 5 | 5 | 5 | 5 | 5 |
| 12 | 96 | 5 | 5 | 5 | 5 | 5 |
| 12 | 192 | 5 | 5 | 5 | 5 | 5 |
| 11 | 24 | 3 | 2 | 3 | 1 | 3 |
| 11 | 48 | 2 | 2 | 2 | 2 | 2 |
| 11 | 96 | 3 | 3 | 3 | 3 | 3 |
| 11 | 192 | 3 | 3 | 3 | 3 | 3 |
| 47 | 24 | 5 | 4 | 5 | 3 | 5 |
| 47 | 48 | 5 | 3 | 4 | 5 | 5 |
| 47 | 96 | 5 | 5 | 5 | 5 | 5 |
| 47 | 192 | 4 | 3 | 3 | 3 | 3 |

At 12 minutes no windows qualify. At 24 minutes the result depends on the counting convention. At 96 minutes every chamber across all three experiments has the same sign under every convention. In experiment 12 at 96 minutes, averaging the two central labels equally gives a chamber range of 0.00349 to 0.00507 per minute for A.

The windows overlap and counting choices share observations. These are descriptive comparisons. Experiment 12 is labelled Glu0 in Figure 2b and Glu2Sor1 in the supplement. We retain the recorded ON and OFF labels without assigning a causal effect to a particular medium. Unequal inputs, timing offsets, growth delays, sampling noise or transient responses could produce differences. The contrast alone cannot establish memory or multiple attractors.

The [timing comparison](ECHO_TIMING.md) tests the extra predictive value of early and late readings within each condition across experiments 11 and 47.

## Reproduction

The [checker](../checks/verify_echo_symmetry.py) verifies both hashes and tests sign counts using rational arithmetic. Lean checks the symmetry argument and drift cancellation separately.

```sh
curl -fLo fig2.zip https://pmc-oa-opendata.s3.amazonaws.com/PMC10990491.1/elife-88750-fig2-data1.zip
curl -fLo fig2s2.zip https://pmc-oa-opendata.s3.amazonaws.com/PMC10990491.1/elife-88750-fig2-figsupp2-data1.zip
python3 -B checks/verify_echo_symmetry.py fig2.zip fig2s2.zip
cd lean/mathlib
lake build Unification.Signalling.EchoSymmetry
```
