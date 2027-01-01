# Can a contact response invade while partners are being replaced?

At a price of 1/9 a rare [passive contributor](TRANSFER_OVERFLOW.md) gains in a population with long uninterrupted lives. Replace one reader in a thousand per block on average and that advantage disappears. A population already dominated by contributors can still resist rare nonpayers.

## Births and deaths within the encounter process

Keep the [two types and random rematching](TRANSFER_SPILLOVER.md). After each block each reader independently dies with probability d. Each vacancy draws a parent from the whole pre-death cohort in proportion to that block’s net intake. Offspring inherit the response and enter the loose pool. They take their second reading at tick two (early) or four (late) in their first block. Survivors use their own recharge schedules. A paid contact survives only if both partners survive. The charge is paid before deaths. No mutation or finite sampling is included. Net intake sets reproductive weights. This model does not debit a material cost for constructing offspring.

Each entry below gives the signs of two invasion tests in an effectively infinite population. A means only contributors invade the opposite resident, B means neither type invades, C means only nonpayers invade. Each test starts at a stationary single-type resident. Columns are independent cases.

| Replaced per block | Early, 1/9 | Late, 1/9 | Early, 0.112 | Late, 0.112 |
|---|---|---|---|---|
| 0.01% | A | A | B | B |
| 0.1% | B | B | B | B |
| 0.5% | B | B | B | C |
| 1% | B | C | C | C |
| 2% | C | C | C | C |

For early newborns at 1/9 the unique interior stationary contributor share lies between **1.83% and 1.86%** at 0.1% replacement and between **86.46% and 86.49%** at 1%. We have not proved that either point is the boundary between basins for arbitrary starting schedules or pairings.

## Why a neutral calculation tests selective births

First solve an auxiliary process where a death always renews the same type. For a current activation probability h of at least one contact, the focal reader stays paired with probability (1−d)²h, rematches on its own next schedule with probability 1−d−(1−d)²h and renews on the newborn schedule with probability d. This gives the same nine-state association solve as before with the exit rows adjusted. The contraction bound for released schedules is below 1/2 in all twenty cases.

At a single-type resident the auxiliary process is exact. For a rare type let K be the transition matrix of its surviving focal readers, including rematching into the resident pool. Each row sums to 1−d. Let r be the vector of expected net receipts, ν the newborn distribution over ordered schedule pairs and M the resident mean. Define the positive lifetime value

    H = d r + K H.

The geometric series converges since d is positive. Averaging over the auxiliary rare-type stationary distribution π gives πH = πKH + d νH, hence νH = πr. The rate calculated by renewing the rare type therefore equals its discounted lifetime return at birth.

Actual rare reproduction has linear operator B = K + d r ν / M. Under random matching the mass of new rare–rare pairs is quadratic in rare mass. Changes in resident receipts or loose shares also multiply rare mass in this linearisation. Consequently

    B H − H = d r (νH / M − 1).

All entries of r and H are positive. The minimum or maximum of (B H)ᵢ/Hᵢ thus bounds the growth or decay of weighted rare mass geometrically. This is a deterministic invasion test for introductions through the loose pool. It does not give a finite founder’s survival probability.

## Why equal rates locate stationary mixtures

At an interior stationary census, births of each type must exactly replace its losses. Proportional parent sampling then forces equal mean receipts. Conversely equality makes the auxiliary renewal flux exactly the actual newborn flux, so its stationary population is stationary under selection. This uses a common newborn schedule for each type within a case.

For the two interior calculations the [same derivative certificate](TRANSFER_SPILLOVER.md) checks that the contributor advantage increases strictly across 2048 intervals per case. The duration bounds also give strictly increasing census share. Opposite signs at the endpoints give existence and uniqueness, and rational bisection encloses each tie. No assumption of equilibrium before every birth is needed.

The [partner assignment argument](TRANSFER_INSTABILITY.md) proves convergence and opposite outcomes at identical census counts in two cases.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferReplacement.lean) checks the probability split, renewal cancellation, weighted drift and both sign implications after clearing denominators. The linearisation, renewal interpretation and stationary arguments above are on paper. The [rational checker](../checks/verify_transfer_replacement.py) checks the signs and interior enclosures. Run `python3 -B checks/verify_transfer_replacement.py` at the root and `lake env lean Unification/Signalling/TransferReplacement.lean` in lean/mathlib with imports built.

**Thesis.** How a population replaces its members can determine whether sensitivity to a resource transfer survives. Here turnover both interrupts contacts and changes the schedules of available partners. The model does not identify either effect alone as the cause.
