# Can oscillator phases supply the three-way resource signal?

A reader that admits one quarter of encounters by phase recovers the gate fee in **three uses**. Admitting the same fraction independently of phase takes **40 uses** at exact alignment. This compares expected earnings against the best unfunded wiring in the [three-way game](ECHO_THREEWAY.md). It assumes equal fees and excludes the extra physical cost of sensing phases.

| Admission to the phase route | First profitable use count at zero error | At 0.043 half turns | Net margin at three uses at 0.043 |
|---|---:|---:|---:|
| Joint window | 3 | 3 | +194,831,010.75 |
| Separate windows | 3 | 3 | +179,648,412.01 |
| Independent quarter | 40 | 45 | −839,166,368.62 |

Margins use the earlier decision score units, not joules. The separate windows could bear up to 179,648,412 extra units per three-use payment at the stated error before losing the advantage over the best nonpayer in an unfunded population.

## From a ring to three contacts

Use six primary phases in half turns. Let A, B and C be successive pair differences, so

    A + B + C = s + d  (mod 2).

The sign bit s is zero or one and d is a fixed offset. The [passive transfer calculation](../checks/shared-clocks/CLOCK_RAY_IMPRINT.md) gives chord error at most 0.086 in its specified limit. For |d| ≤ 1 the chord is 2 sin(π|d|/2) ≥ 2|d|, giving |d| ≤ 0.043. The [attracting rotor model](../checks/shared-clocks/CLOCK_RAY_BRAID.md) instead gives d tending to zero in its stated basin.

Use the uniform long-time law on the sign torus under the frequency assumptions of those notes. A and B are independent uniform angles because they are differences of four independent uniform phases. Write A = i+a and B = j+b modulo two, with i,j the nearest integer bits and a,b in [−1/2,1/2). The bits are fair and independent of the residuals. Boundaries have measure zero. Converging phase offsets give the same limiting frequencies by excluding arbitrarily small neighbourhoods of the boundaries. This gives no finite mixing time.

On an admitted encounter report the three nearest bits of A, B and C. On the other three quarters route the pair i+2j through the fixed background table [2,4,4,5], using cell index X+2Y+4Z. This table supplies the common background of the two earlier laws. It was chosen to match those laws. The reader never queries s.

## Which quarter matters?

* **Joint window.** Require |a| < 1/4 and |a+b| < 1/4. Changing coordinates to (a,a+b) has unit Jacobian. The rectangle fits inside the original square and has area 1/4. For |d| ≤ 1/4 the residual d−a−b lies between −1/2 and 1/2. The reported parity is exactly s.
* **Separate windows.** Require |a| and |b| each below 1/4. One corner triangle of area d²/2 gives the opposite parity. Given admission the error is 2d².
* **Independent quarter.** Admit with probability 1/4 independently of the phases. The wrong-parity triangles have legs 1/2+d and 1/2−d, so the conditional error is 1/4+d².

All three depend on the same downstream wiring menu. The first two need residual precision before rounding. The joint window additionally compares the two residuals. Neither cost is derived here.

## What carries over

In 16 units of probability mass, the background supplies three units to cell 2, six to cell 4 and three to cell 5. The phase route adds one unit to each of the four cells of parity s at zero error. These totals are exactly the two earlier laws. With conditional error e the distribution is the mixture of the intended law with weight 1−e and the opposite law with weight e. Every pair distribution stays fixed. Wiring 21 resets equally often in all cases.

The earnings of each wiring are affine in e. The [earlier menu](ECHO_THREEWAY.md) bounds all alternatives by the same single-contact score at both endpoints. For the unfunded sign, even the largest error here leaves wiring 21 below that score. For the funded sign, subtract 1,368,541,440 e from its per-use gain of 1,312,148,716.50. Subtract the alternative score of 947,205,046.25 per use and the one-time fee of 900 million to obtain the table.

With the joint window, mapping absence of funding to sign zero and funding to sign one reproduces the exact expected scores used in the [lineage results](ECHO_RETURN_BAND.md). Those bounds still require their own independent offspring draws. The phase law alone supplies neither that sampling mechanism nor the choice of sign by payment. Separate windows at nonzero offset change the scores and need new population checks.

## Checks

Run `python3 -B checks/verify_echo_phase_window.py` from the root and `lake build Unification.Signalling.EchoPhaseWindow` from `lean/mathlib`. Lean checks integer window implications in common units, parity, the slot counts and score comparisons. Python clips polygons with rational arithmetic for 501 offsets in each of three modes and both signs and evaluates all 32 wirings. The continuous area and time-average arguments remain on paper.

The [phase choice game](ECHO_PHASE_CHOICE.md) lets both signs compete at equal cost.

**Thesis.** A population can gain by selecting when a collective relation enters a simple response. Its value here comes from aligning action with an unobserved resource movement. The background, switching mechanism and hardware budget remain modelling choices.
