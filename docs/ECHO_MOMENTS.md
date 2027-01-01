# How much nonlinearity can replace an opposing response?

In one yeast glucose experiment a single relaxation time fits all five chamber ranges if division responds to the cube of the instantaneous absolute mismatch. **Degree three is the minimum** among polynomial readouts of that mismatch with fixed coefficients, averaged over a steady cycle. This is a property of the chosen model and the reported ranges.

The [previous analysis](ECHO_POLARITY.md) showed that a linear readout of any number of same-direction responses fails here, while two opposing ones suffice. We can now account for the curve with one state and a monotone readout. The measurements alone cannot tell us which explanation to prefer.

## Where the distinction arises

Keep the [same dynamics](ECHO_ADAPTATION.md), dx/dt = (u−x)/τ, with u switching between zero and one every P/2 minutes. Write e = |u−x|. In periodic steady state each half begins at error h = 1/(1+q) and ends at l = q/(1+q), where q = exp(−P/(2τ)). Hence h+l = 1. The error decays exponentially between switches. For positive integer k, integration gives the cycle average

    Mₖ = (2τ/P) (hᵏ−lᵏ)/k.

In particular M₂ = M₁/2. So the average of a+b e+c e² equals a+(b+c/2) M₁. A decreasing curve of this kind violates the four-period bound when constrained to the observed ranges. A constant or increasing curve cannot pass through the separated 24 and 96 minute ranges. This argument concerns averaging the square. Squaring the average is a different model.

The cubic moment gives M₃ = M₁ (3+(h−l)²)/12. Its extra factor varies with the period.

## One explicit fit

Use [Duveau et al. (2024), Figure 2b](https://doi.org/10.7554/eLife.88750), experiment 12. Choose τ = 6/log(50/9) minutes and an instantaneous rate of 1.994 + 16.8 log(50/9) e³ in units of 10⁻³ per minute. For P = 12n the decay factor is (9/50)ⁿ. The cycle averages are rational because the logarithms cancel.

| Period in minutes | Chamber range in 10⁻³/min | Predicted average |
|---:|---:|---:|
| 12 | 4.763505–5.389816 | 5.382455 |
| 24 | 4.533637–4.773964 | 4.538481 |
| 48 | 3.125633–3.473052 | 3.389600 |
| 96 | 2.614348–2.697755 | 2.693998 |
| 192 | 2.339418–3.093963 | 2.344000 |

These are fits selected after seeing the data. The ranges are chamber extrema, and a small widening admits a linear response. The fitted rate immediately after a switch is an extrapolation. The model predicts that excess rate above baseline decays as exp(−3t/τ) within every half-cycle. The [half-cycle comparison](ECHO_SYMMETRY.md) finds a consistent difference between phases at longer periods. The measurements here do not establish that yeast division follows such fast changes.

## Verification

[Lean](../lean/mathlib/Unification/Signalling/EchoMoments.lean) checks the moment identities given the endpoints, the quadratic reduction, the exclusion given the previous shape restriction, and the exact five rational inclusions. The integration and substitution are on paper. The [checker](../checks/verify_echo_moments.py) matches the bounds to 25 chamber rows and calculates averages directly from endpoint powers. It also runs the earlier signed and single-time checks.

```sh
curl -fLo fig2.zip https://pmc-oa-opendata.s3.amazonaws.com/PMC10990491.1/elife-88750-fig2-data1.zip
python3 -B checks/verify_echo_moments.py fig2.zip
cd lean/mathlib
lake build Unification.Signalling.EchoMoments
```
