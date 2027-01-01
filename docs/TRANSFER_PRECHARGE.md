# Can a common receiver develop several reading schedules?

Start every reader on the same schedule. Let today's intake set how soon it can read again tomorrow. In a population experiencing independent local histories, all three schedules can appear in a single round. If every pair experiences the same history, a synchronised population stays synchronised.

## What changes from the contest?

Keep the four ticks, changing binary target, random pairs and shared prize of the [timing contest](TRANSFER_CONTEST.md). Each pair sees one local trajectory. An independent sign reversal occurs with probability f between ticks, 0 ≤ f ≤ 1/2. Each tick offers two half-units. A sole finder gets both, two finders get one each, and missed stock disappears. Readers follow their last reading. Two exact reads guarantee at least two half-units each round.

Keep the same individuals in a fixed cohort. Intake goes to a reserve instead of reproduction. The first read is externally supplied at tick one. For the second read initialise charge to c times the previous block's intake k in half-units. Add b at each tick from tick two onwards. Read once when charge reaches h and clear the old account at block end. Keep this block's intake separate for the next one. This assumes a recharge mechanism, a common block boundary and no mixing of the two accounts.

For c = b = 1 and h = 5, four or more half-units bring the second read at tick two, three bring it at tick three and two bring it at tick four. The same rule holds throughout

    max(3c+b, 2c+2b) < h ≤ min(4c+b, 3c+2b, 2c+3b).

No schedule is sampled or copied. A finite threshold and a four-tick block determine the available choices. This is a model of timing plasticity. It assumes the reader already exists.

## Where does the variation come from?

For a pair of early readers the last two ticks determine whether they collect four, three or two half-units apiece. Their next probabilities are ((1−f)², f, f(1−f)). The pair moves together. For N independent pairs with these probabilities r, the chance of seeing all three schedules after one round is

    1 − Σ (1−r_i)^N + Σ r_i^N.

For a product of seven independent signs each flipping with probability 0.05, f = (1−0.9⁷)/2.

| Independent pairs | All schedules present |
|---:|---:|
| 1 | 0% |
| 4 | 32.97% |
| 8 | 73.68% |
| 16 | 95.96% |
| 32 | 99.89% |

Replay a common trajectory to every initially identical pair. Everyone then gets the same intake and crosses the same threshold. By induction the population can change schedule but cannot diversify, however large it grows.

## Does the population keep the alternatives?

In the deterministic random-pairing limit, sample two schedules independently from the current shares and follow a uniformly chosen pair member. Write t = 2f. Each transition can equivalently retain the sign or, with probability t, draw a new fair sign. Conditional on j redraw opportunities, enumerate their locations uniformly and count actual flips. The smallest output probabilities across initial pairs, in units of 1/48, are

| j | Early | Middle | Late | Common mass |
|---:|---:|---:|---:|---:|
| 0 | 48 | 0 | 0 | 48 |
| 1 | 32 | 4 | 0 | 36 |
| 2 | 20 | 12 | 4 | 36 |
| 3 | 12 | 15 | 6 | 33 |

Weight rows by the binomial probabilities for three opportunities. Every output share is at least (12t²(1−t)+6t³)/48 ≥ f²/2. All three are therefore present after every update for f > 0.

Any two pair outputs share at least 33/48 of their probability mass. Couple two populations at total variation distance d by matching their common mass, twice independently. Both inputs match with probability (1−d)². Identical inputs can share their entire output. For the rest, match at least 33/48. The new distance is at most

    (15/48) [1−(1−d)²] ≤ 5d/8.

Thus the map on the closed probability simplex has one attracting fixed point. This argument concerns population shares. A particular finite group can temporarily lose schedules.

## Is competition necessary?

For the seventh-order example, iteration gives the following limiting percentages.

| Access to the two half-units | Early | Middle | Late |
|---|---:|---:|---:|
| A sole finder can claim both | 61.24 | 24.81 | 13.94 |
| Reserve one for each reader | 54.63 | 29.80 | 15.56 |

Equal partition preserves the same total supply. A reader then earns exactly what it would against its own schedule. Diversity survives. Competition changes the mixture and is unnecessary for the initial split. In a separate abundance control give each reader two half-units per hit, doubling the available supply. Two sure hits now force an early read in every next block.

The [capture comparison](TRANSFER_YIELD.md) checks when the generated mixture pays and what matching can add.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferPrecharge.lean) verifies the threshold window, minimum income, path-count bounds, common-mass and contraction arithmetic, and the abundance control. The conditioning, coupling, fixed-point argument and independent-pair probabilities are on paper. [Python](../checks/verify_transfer_precharge.py) independently computes intake from signs, checks 72 pair paths and the redraw expansion at 51 flip rates, and iterates from three pure starts. Run `python3 -B checks/verify_transfer_precharge.py` at the root and `lake env lean Unification/Signalling/TransferPrecharge.lean` in lean/mathlib with imports built.

**Thesis.** What a receiver takes from its environment can change the timing of its next encounter. Distinct local histories can then sustain different behaviour among physically identical readers. The calculation leaves open whether those differences improve future capture or persist through reproduction.
