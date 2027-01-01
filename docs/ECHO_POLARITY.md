# Can a larger population of slow responses explain the glucose curve?

No finite number of first-order responses acting in the same direction fits all the chamber ranges of experiment 12 in [Duveau et al. (2024), Figure 2b](https://doi.org/10.7554/eLife.88750). Two responses acting in opposite directions suffice. This conclusion depends on treating the observed ranges as exact constraints on periodic averages. A small widening already permits one response.

## A check using four periods

Let p, q, r, s and u be division rates at periods 12, 24, 48, 96 and 192 minutes. Under the [relaxation model](ECHO_ADAPTATION.md), any sum of decreasing responses with a constant baseline obeys

    29q + 80u ≤ 9p + 100s.

The 48-minute rate cancels. Even taking q and u at their lowest and p and s at their highest gives a violation. In units of 10⁻⁹ per minute the smallest possible left side minus right side is

    29 × 4533637 + 80 × 2339418 − 9 × 5389816 − 100 × 2697755 = 345069.

An increasing sum also fails because the entire 24-minute range lies above the 96-minute range. A symmetric widening must be at least 345069/218 units for the decreasing model, about 1.58 × 10⁻⁶ per minute. This bound need not be sharp. At 6 × 10⁻⁶ a single response already fits.

## Why the restriction survives mixing

Write a, b, c, d for the successive drops. For a single mode let z = tanh²(P/(4τ)) at the shortest period P. Put A = 1+6z+z² and B = 1+28z+70z²+28z³+z⁴. From the doubling formula, the first three drops are proportional to

    A B,  4 B,  16(1+z)⁴.

Indeed the first ratio is 4/A and the second replaces z by 4z/(1+z)². The proportionality factor is nonnegative. The polynomial (9A−80)B + 320(1+z)⁴ is nonnegative for z ≥ 0. Multiplying by 31 gives

    (25z−9)² (91+255z+129z²+15z³)
    + 348+21z+27z²+504z³+246z⁴+111z⁵+279z⁶.

Hence 20b ≤ 9a + 20c. The previous ratio bound gives c ≤ 2d. Both inequalities survive addition, and eliminating r gives the four-period restriction. The same argument applies to convergent limits by continuity.

## Biological scope

The signed fit in the preceding note uses only two time scales and still gives a decreasing overall curve. Opposing contributions can therefore be hidden in a monotone response. The data do not identify distinct cellular pathways. A [cubic readout](ECHO_MOMENTS.md) fits all five ranges with one response. Transients, measurement uncertainty or differences between chambers could also matter. This contrast was selected after inspecting these measurements. It remains to be tested on independent data.

[Lean](../lean/mathlib/Unification/Signalling/EchoPolarity.lean) checks polynomial positivity, the mode bound given the algebraic drop relations, addition, elimination and the widening bound. The continuous model and limit argument are on paper. The [exact checker](../checks/verify_echo_polarity.py) also reruns the signed witness and archive hash check.

```sh
curl -fLo fig2.zip https://pmc-oa-opendata.s3.amazonaws.com/PMC10990491.1/elife-88750-fig2-data1.zip
python3 -B checks/verify_echo_polarity.py fig2.zip
cd lean/mathlib
lake build Unification.Signalling.EchoPolarity
```
