# Can the transfer itself supply a useful signal?

Two parties share two units. Each event moves one unit. A receiver with stock 0 must gain one and a receiver with stock 2 must lose one. At stock 1 it loses a unit with probability r and gains one otherwise. The other party always holds the complement. A transfer changes the balance before anyone interprets it.

**Thesis.** An early receiver could exploit an exchange it already has to handle. Both provision and withdrawal leave a physical record. The model assumes exchange and asks when reading that record can cover its upkeep. It does not derive the origin of exchange or establish an evolutionary sequence.

## What the balance buys

Suppose the receiver can prepare one of two routes, incoming or outgoing. Each unprepared transfer costs L units of a separate maintenance reserve. Preparation leaves the exchange law unchanged. A stock reader costs f per event above a clock that distinguishes the middle from either boundary. The clock cannot distinguish empty from full. Neither policy sees the next random choice.

The stationary weights of empty, middle and full are r/2, 1/2 and (1−r)/2. These satisfy detailed balance. Starting from empty the process alternates between middle and boundary, so use stationary probabilities or averages over complete pairs. Detailed balance concerns state transitions and supplies no free energy for the reader.

| Available distinction | Best probability of preparing correctly |
|---|---:|
| Fixed action | 1/2 |
| Middle versus boundary | max(r,1−r) |
| Exact balance | (1+max(r,1−r))/2 |

A reader confuses empty with full at symmetric conditional error e between zero and one half. It recognises the middle. It can ignore its report. At the boundary, either trust the report or always choose the more frequent direction. Trusting is better exactly when e < min(r,1−r). At the middle the two policies make the same decision. For positive L and nonnegative f the stock reader strictly pays for itself over the clock exactly when

    2f < L (min(r,1−r) − e).

At r = 1/2 and e = 0.1 it can spend up to 0.2 L per event before breaking even. At r = 0.9 the same error removes the premium. Free preparation in both directions would also remove it. The fee compares expected costs. The [finite reserve model](ECHO_RESERVE.md) derives when intermittent reading can sustain operation.

## Why three states matter for the timing example

Consider the [48-minute, three-window comparison](ECHO_PORTABILITY.md) in [Duveau et al. (2024)](https://doi.org/10.7554/eLife.88750). Require a single centred additive correction to reduce squared error for both experiments and all four counting choices. The state starts from a fixed distribution per medium, advances by the same stochastic matrix at each sample within the medium, and has fixed state-dependent readings. Randomness is independent of outcomes given the window. The two media may have separate transition laws.

For two states let a,b be the probabilities of next occupying state one from states zero and one. The probability update is a+(b−a)p. Consecutive mean reading increments therefore have multiplier λ = b−a in [−1,1]. This allows alternation. For window values A,B,C the relevant dot product is proportional to

    B+C−2A + λ(2C−A−B).

Allow a different multiplier and amplitude in each medium. For the same three comparisons as before, the three cyclic determinants are bilinear in the two multipliers. Their minima at the four corners exceed 11.219, 9.519 and 0.039 respectively. The [positive combination argument](ECHO_PORTABILITY.md) excludes strict improvement on all comparisons. Random variation adds squared error.

Three states suffice. Start empty and read before each of the first three transfers. To get expected readings A,B,C, read A when empty, B in the middle and (C−rA)/(1−r) when full for r < 1. The third reading has variance r(C−A)²/(1−r). This construction is fitted retrospectively. It uses an imposed initial stock and a calibrated signed correction. It does not identify a yeast mechanism or pay for resetting the initial stock.

## Holding the mean fixed while changing the noise

Use the previous ON and OFF corrections (0,−6,6) and (−2,1,1), each scaled by 1/200. The summed variance before scaling is 45r/(1−r). Averaging independent copies divides it by the copy count. The exact minimum counts for strict expected improvement on all eight comparisons at this scale are 1, 4 and 31 at r = 0.1, 0.5 and 0.9. A separate symmetric transition matrix with rows (13,7,4), (7,13,4) and (4,4,16), divided by 24, yields the same means with the readings in the checker but needs 3,063 copies. That comparator allows jumps and stays. It is outside the one-unit exchange law. Shrinking the correction sufficiently lets even one noisy copy help by a small amount. These counts depend on the specified designs and scale.

## Verification

[Lean](../lean/mathlib/Unification/Signalling/EchoRebound.lean) checks the two-state increment law and range, conservation, mean and variance identities, policy scores and upkeep comparisons. [Exact tests](../checks/verify_echo_rebound.py) use the earlier determinant argument and pinned tables, compare 99 exchange probabilities and four error levels, and enumerate the eight deterministic routes from reported stock.

```sh
curl -fLo fig2.zip https://pmc-oa-opendata.s3.amazonaws.com/PMC10990491.1/elife-88750-fig2-data1.zip
curl -fLo fig2s2.zip https://pmc-oa-opendata.s3.amazonaws.com/PMC10990491.1/elife-88750-fig2-figsupp2-data1.zip
python3 -B checks/verify_echo_rebound.py fig2.zip fig2s2.zip
cd lean/mathlib
lake build Unification.Signalling.EchoRebound
```
