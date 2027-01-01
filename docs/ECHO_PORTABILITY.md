# Can a timing rule travel to another experiment and switching period?

A [one-bit receiver](ECHO_LATCH.md) selected on two periods in one experiment increased mean squared error on the remaining period in the other experiment, averaged over the eight comparisons at each period. At 48 minutes we can also exclude every shared monotone correction under a stricter criterion. A small correction that changes direction passes that criterion when fitted after inspection.

## Transfer with no target fitting

Use experiments 11 and 47 from [Duveau et al. (2024)](https://doi.org/10.7554/eLife.88750), the four counting conventions of the [half-cycle analysis](ECHO_SYMMETRY.md) and the same complete blocks as the one-bit analysis. Hold out one of 48, 96 and 192 minutes. Train on the two other periods in one experiment, weighting periods equally. Score the remaining period in the other experiment. Repeat in reverse. Earlier work already examined these data. These are exploratory splits.

The baseline predicts the source mean for each medium. The bit starts set at the first sample and survives each six-minute step with probability q. Centre the prediction using the mean survival probability over both training periods. Compare q in {1/2, 3/4, 7/8, 15/16} and allow the coefficient to reverse sign between media or stay the same. For each candidate the expected reduction in squared error is 2xw−dw² for weight w, where x is the mean feature times baseline residual and d is the feature second moment. Score all windows including the middle one. The fitted reader uses the medium and bit only.

Optimise either the mean gain or the smaller of the two training gains. For the latter, the maximum of the lower envelope occurs at a quadratic peak or a crossing. Include zero to allow abstention. Break ties by the first candidate in the checker. Transfer the baselines, centre, sign, weight and decay unchanged.

| Held-out period | Objective | Improvements | Mean gain |
|---:|---|---:|---:|
| 48 | Mean | 0/8 | −0.628 |
| 48 | Smaller gain | 1/8 | −0.293 |
| 96 | Mean | 5/8 | −0.220 |
| 96 | Smaller gain | 2/8 | −0.081 |
| 192 | Mean | 3/8 | −0.518 |
| 192 | Smaller gain | 3/8 | −0.347 |

Gains use squared units of 10⁻³ per minute. The smaller-gain rule abstained once at 96 minutes. Recentring with the target schedule alone still leaves all six mean gains negative. The eight comparisons reuse chambers and differ in counting convention and transfer direction. At 96 minutes counting wins alone would obscure the loss.

## A separate limit on shared predictions at 48 minutes

Each medium has three internal windows. Consider a common additive correction with zero mean separately in each medium. Require strict improvement over medium-specific constants for both experiments and all four counting conventions. Each medium may have its own monotone shape, amplitude and direction, fixed across comparisons.

For observations a,b,c, the correction (−2u−v, u−v, u+2v) has increments 3u and 3v. Its dot product with the residual is

    u(b+c−2a) + v(2c−a−b).

For a monotone correction, u and v have the same weak sign. Write them as a signed amplitude times two nonnegative weights summing to one. Thus each medium contributes an interpolation between two numbers. For each comparison take these interpolated numbers as a vector in the ON and OFF plane. Strict improvement requires a positive dot product with the common pair of signed amplitudes.

Take experiment 11 with counts A and C, then experiment 47 with D. The three cyclic determinants are positive. The [exact checker](../checks/verify_echo_portability.py) checks all endpoint choices independently, giving lower bounds 0.582, 0.664 and 0.457. Each determinant is affine separately in each coordinate, so the signs hold throughout. Weighting each vector by the determinant of the other two gives a positive combination summing to zero. They cannot all have positive dot product with the same amplitudes. Random corrections with monotone means and noise independent of outcomes conditional on window face the same limit because variance adds squared error.

For comparison add (0,−6,6) in ON and (−2,1,1) in OFF, both divided by 200 in the rate units above. This improves all eight comparisons. This witness was chosen using all the data. It demonstrates feasibility, with no evidence of generalisation. It does not identify a biological oscillator. The obstruction concerns a common correction across counting choices. It does not exclude a monotone fit for a single choice.

[Lean](../lean/mathlib/Unification/Signalling/EchoPortability.lean) verifies the centred contrast and error identities, determinant cancellation, the obstruction and positive interpolation. The data, candidate search and numerical witness are checked separately with rational arithmetic.

```sh
curl -fLo fig2.zip https://pmc-oa-opendata.s3.amazonaws.com/PMC10990491.1/elife-88750-fig2-data1.zip
curl -fLo fig2s2.zip https://pmc-oa-opendata.s3.amazonaws.com/PMC10990491.1/elife-88750-fig2-figsupp2-data1.zip
python3 -B checks/verify_echo_portability.py fig2.zip fig2s2.zip
cd lean/mathlib
lake build Unification.Signalling.EchoPortability
```
