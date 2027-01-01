# What is it worth to combine a clock and a record?

At the point where the [record and oscillator](ECHO_HISTORY.md) earn the same return, combining them saves about 0.1144 resource units per exchange. This is the largest gain anywhere in this model. An additional charge of 1/4 for the second mechanism would therefore erase the benefit everywhere.

## What the combined reader can do

Keep the stationary two-unit process with independent gap crossings of probability q. The binary phase alternates during each exchange and stays still during the gap. It starts fair and independent of the positions. The receiver remembers the previous flag. At the start it can choose a reversing position using that flag and the initial phase. At the end it sees the saved flag, current flag, trace and final phase. It has no other memory. The two single mechanisms have equal upkeep and the combined reader pays an additional charge.

For each value of the saved flag there are sixteen choices of a pair of reversing positions, one per phase. At each current flag and final phase, a best action either follows the trace or reverses it. The fair hidden direction makes the posterior probability of a trace error independent of the trace value. Constant responses therefore cannot improve the best decision. This leaves sixteen response tables for each pair of reversing positions.

The [exact checker](../checks/verify_echo_hybrid.py) compares all 256 policies separately for each saved flag and each half of the gap interval. Each policy is weakly worse than at least one of these two on the entire half-interval.

- The memory policy uses the saved flag to choose a least likely position, then follows the trace.
- The phase policy reverses the trace at positions 00 and 11 for phases zero and one respectively. At the end it corrects the trace when the current flag is set and the final phase is zero.

To verify this for a continuum of probabilities, put s = min(q,1−q). Each bit is refreshed by a fair draw with probability 2s. Complement both bits afterwards if q > 1/2. The checker compares costs conditional on zero, one and two refreshed bits. Dominance in every component implies dominance in their mixture.

## Where the gain peaks

Let M and O be the contributions to total error from the memory and phase policies. Subscripts indicate the saved flag. These are joint probabilities, already weighted by how often the flag occurs. The combined error is the sum of the two smaller contributions, chosen separately for each flag.

In units of 1/16384, the differences D = O−M are

    D₁ = A − Bs − 1918s²
    D₀ = 3326 − 8192s − D₁.

The coefficients (A,B) are (1439,2304) for q ≤ 1/2 and (1313,2052) for q ≥ 1/2. The checker identifies each quadratic at three points from the component weights. Both differences decrease with s. At the tie s = 1663/4096, D₁ = −D₀ > 0.

Below the tie, memory is best overall and remains best on set flags. The possible improvement on blanks grows up to the tie. Above it, phase is best overall and remains best on blanks. The possible improvement on set flags decreases from the tie. At the tie the reader follows memory on set flags and phase on blanks.

| Gap crossing probability | Maximum saving on that half, in resource units |
|---|---:|
| 1663/4096 | 0.1143786172 |
| 2433/4096 | 0.0999215106 |

[Lean](../lean/mathlib/Unification/Signalling/EchoHybrid.lean) verifies the difference identities, monotonicity, peak arithmetic and the bound for the two sides of the tie. The finite policy comparisons use exact integer and rational arithmetic. The economic conclusion assumes a miss costs ten units and routing is free. No claim is made about a physical energy per bit or all possible clocks.

The [reused bit](ECHO_SHARED_BIT.md) lets the old flag set the phase and checks what an additional copy buys.

**Thesis.** Two information sources can complement one another without paying for separate hardware. Sharing a physical component could change which combinations are sustainable.

```sh
python3 -B checks/verify_echo_hybrid.py
cd lean/mathlib
lake build Unification.Signalling.EchoHybrid
```
