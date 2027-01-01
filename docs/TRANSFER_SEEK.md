# Can a reader find the spending boundary without its address?

The [spending trace](TRANSFER_WRITE.md) assumed the reader knew where ordinary spending stops. Here it can inspect only its current position. It trains on repeated ordinary episodes before reading a new exchange. The reader still needs an ordered stock, a common direction and a way to keep its position.

## A local movement rule

Number the slots from zero. The first B positions are freshly replaced and the rest mature. Probe one slot. A release moves the reader left by one. Without a release, move right by one with probability r and otherwise stay. An attempted exit leaves the reader at the endpoint. No transition uses B.

With release probabilities 1/16 and 1/2, the expected displacement towards the boundary away from endpoints is (15r−1)/16 on the fresh side and (1−r)/2 on the mature side. Both point inwards for 1/15 < r < 1. Equating the two gives r = 9/23, maximising the smaller drift. Use r = 1/3 below for simple ratios.

## How close and how expensive?

First assume each step sees a newly prepared baseline with the same B. Write e for the current index minus B. Balancing probability flow across each neighbouring pair gives these stationary weights for j ≥ 0.

    e = −1−j    16 / (35 × 5ʲ)
    e = j        2 / (7 × 3ʲ)

Truncate at the physical ends and renormalise. There is no need to read e. The reader takes its current position as its estimate. The chance of landing exactly at B is only about 29%. Most of the probability lies very close to it.

Each step costs one observation. Starting at the left endpoint, the expected time to first reach B is at most 4B steps. At a fresh slot the expected time E to advance by one solves 5E = 16 + E_previous, taking the previous time as zero at the endpoint. The corresponding bound from the right is three steps per mature slot, from 3E = 6 + E_previous. For B = 42,935 the left-start bound is 171,740 observations. This is a first-passage bound. The reader does not know it has arrived, and the stationary calculation does not supply a finite stopping rule.

## Read an exchange after calibration

Freeze the position during the new exchange. Use the preceding n slots. Average the count likelihoods over the position error **before** choosing an action. This denies the reader access to the error itself. The calculation keeps offsets −48 to 48 and renormalises, omitting less than 10⁻²² probability. For each of 400 possible trades the baseline decision already knows the traders' two private cost changes.

| Width | Gain with known B | Gain with local calibration |
|---:|---:|---:|
| 1 | 0.050815 | 0.050597 |
| 4 | 0.121964 | 0.121777 |
| 16 | 0.192004 | 0.191976 |
| 32 | 0.200327 | 0.200288 |
| 64 | 0.199874 | 0.199726 |

At width 32 the estimated position retains about 99.98% of the additional decision value with known B. This comparison excludes the calibration cost. A single decision cannot be presumed to repay the search.

## When the probe rewrites the stock

Start at slot zero in a smaller 128-slot reserve with B = 64. Run 2,000 observations for each of 256 seeds. Under fresh baseline sampling, all 256 finished within four slots of B. If every released slot instead returns fresh and never matures again, none finished within four slots. The mean number of fresh slots rose from 64 to 124.5. This control is an extreme case. Intermediate rates of recovery are open.

The [repair budget](TRANSFER_RENEWAL.md) bounds the rate needed to maintain the reference.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferSeek.lean) checks the drift range and optimum, neighbouring flow identities, geometric arithmetic, crossing-time inequalities given the recurrences and a displacement bound. The Markov interpretation is on paper. The [check](../checks/verify_transfer_seek.py) averages the exact release laws over the truncated distribution and simulates the two controls. Run `python3 -B checks/verify_transfer_seek.py` at the root and `lake env lean Unification/Signalling/TransferSeek.lean` in `lean/mathlib` with the import built.

**Thesis.** A local reader can acquire a useful reference from repeated resource use. Its reliability depends on how quickly the environment restores the distinctions it consumes. The location emerges in this example. The movement rule and the separation of calibration from use are assumed.
