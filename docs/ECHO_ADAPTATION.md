# Can one response time explain division across five switching periods?

In three of five yeast experiments a single relaxation time gives a curve that passes through all five observed chamber ranges. In two experiments the entire family misses. Adding a second time scale gives explicit fits to both. Small changes to the ranges also restore a one-time fit.

[Duveau et al. (2024)](https://doi.org/10.7554/eLife.88750) measured yeast division in alternating media. From Figure 2a and b we took every experiment with exactly the periods 12, 24, 48, 96 and 192 minutes. The 113 chamber rows use Growth.Rate. Each period contributes the interval from the smallest to largest reported value within that experiment. A fit means one curve intersects all five intervals. These are descriptive ranges, with widths dependent on chamber count and scatter. They carry no confidence level.

| Experiment | Alternating input | Chambers | Mean increments pass necessary test | One time fits ranges |
|---|---|---:|---|---|
| 11 | Sorbitol at 2% glucose | 16 | No | No |
| 25 | Sorbitol at 0.1% glucose | 24 | Yes | Increasing |
| 47 | Sorbitol at 2% glucose | 24 | No | Increasing |
| 12 | Glucose between 2% and zero | 25 | No | No |
| 16 | Glucose between 0.1% and zero | 24 | No | Either direction |

Experiments 11 and 47 share a medium pair and differ in the outcome. Experiment 12 follows the Figure 2b table. See the [timestamp audit](ECHO_SWITCH_RATE.md) for a conflicting supplement label.

## Why every response time can be checked

Let dx/dt = (u − x)/τ for positive τ, with u alternating between zero and one for equal halves of period P. Assume periodic steady state and a division rate affine in the cycle mean absolute mismatch. This idealisation treats the measured slopes as cycle averages and ignores start-up and sampling effects.

With q = exp(−P/(2τ)), x travels from q/(1+q) to 1/(1+q) and back. Each half integrates absolute mismatch to τ times this excursion. Twice the mean mismatch is v = tanh(t)/t for t = P/(4τ). Write z = tanh²(t). Doubling the period sends v to v/(1+z) and z to 4z/(1+z)².

The ratio of the next drop in v to the present drop is 4/(1+6z+z²). Thus successive rate changes keep their sign and their magnitudes stay between half and four times the preceding magnitude. This necessary test also holds for sums with coefficients of one sign.

For the stronger one-time test, orient the observations so the curve increases. Set the first two curve values to 0 and 1, leaving a free offset and nonnegative scale. Generate the other values by the drop ratio. Every forward gap decreases with initial z because the update increases with its argument and the ratio decreases. Over any interval of z, the endpoints therefore bound every gap. Divide each pair's minimum observed separation by the largest gap and its maximum separation by the smallest gap. A negative minimum gives no positive lower constraint. A negative maximum excludes the interval. Inconsistent scale bounds exclude every z in that interval. Otherwise check the midpoint for a common scale and offset and subdivide as needed. The checker fails on unresolved intervals.

## How close are the two misses?

In units of 0.000001 per minute, widening each range on both sides by 21 still fails for experiment 11 and 22 suffices. For experiment 12 the corresponding values are 5 and 6. Two times suffice without widening. In the normalised curves above, mix z = 0.01 with z = 0.5 in proportions 0.02 and 0.98 for experiment 11. For experiment 12 use z = 0.01 and 0.25 with coefficients −0.02 and 1.02 before reversing the orientation. The latter witness uses opposing responses. The [four-period inequality](ECHO_POLARITY.md) shows why opposing signs are required within this model for the original glucose ranges.

This limits what we can infer about persistent defences. A slow response can resemble a retained rule over several cycles. These measurements leave open whether any rule persists after the forcing ends. A useful discriminator would be recovery under a common final environment after different histories.

## Reproduction

[Lean](../lean/mathlib/Unification/Signalling/EchoAdaptation.lean) checks the increment identity, update order factorisation, ratio bounds and scale pruning inequality. The continuous derivation is on paper. The [Python checker](../checks/verify_echo_adaptation.py) uses rational arithmetic for the interval coverage and witnesses. It verifies compatibility on the observed data, with no held-out prediction.

```sh
curl -fLo fig2.zip https://pmc-oa-opendata.s3.amazonaws.com/PMC10990491.1/elife-88750-fig2-data1.zip
python3 -B checks/verify_echo_adaptation.py fig2.zip
cd lean/mathlib
lake build Unification.Signalling.EchoAdaptation
```
