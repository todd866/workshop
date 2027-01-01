# Can one change in a receiver spread from rarity?

A receiver changes just one entry in its memory rule. It makes the same first decision as its ancestor. Every subsequent decision has lower expected error at one resource movement rate and higher expected error at another. In a finite population the advantage is small enough that a single founder usually disappears.

## The edit

Use the [exchange model](ECHO_EVENT_RESET.md) with free writes. The resident writes zero after the flag (both units at 00) and one otherwise. The variant writes zero after the flag and keeps the final phase otherwise. Only the blank with phase zero changes. These are tables 3 and 2. Both reverse the trace at start position 11 from bit zero and 00 from bit one. Both invert their final guess only on a flag with final phase one.

Start each contest with a uniform previous end position and the bit the resident would have written there. Each reader faces H successive exchanges. Positions persist within a contest. Choose an exchange uniformly afterwards. The correct reader gets the contested site, with a fair coin for ties. No reader receives a reward for its memory rule. Each contest starts afresh, so only the table is inherited.

## Why the first exchange misses the effect

Conditional on previous position 00 the initial bit is zero. Let a and b be the probabilities of bit zero at 01 (equally 10) and 11 respectively. The starting pair is (0,0). Stationary uniform positions persist independently of the rule in the sense that writes cannot change their marginal distribution.

The [exact checker](../checks/verify_echo_reset_invasion.py) expands the transition on the four corners of the unit square. The distribution is affine in a and b and propagation is linear. At gap probability 13/32 the resident error minus variant error is

    (80814 a − 84855 b) / 4194304.

At 3/8 it is

    (5022 a − 7911 b) / 262144.

After the first write both maps enter and preserve the rectangle 0.50 ≤ a ≤ 0.51 and 0.41 ≤ b ≤ 0.47. The first expression is strictly positive there and the second strictly negative. This covers every H ≥ 2 without assuming the variant starts in equilibrium.

## From an error gap to takeover

Draw two distinct sites uniformly. The winner replaces the loser. With no further mutation, count only contests between different rules. If Δ is the average error gap over the H exchanges, the chance of a variant win is (1 + Δ)/2. This follows by subtracting the two probabilities of sole success. Shared noise within a contest does not alter this identity given the same marginal errors.

Write A:B for up versus down odds. The first-step equation for takeover from i sites gives A(fᵢ₊₁ − fᵢ) = B(fᵢ − fᵢ₋₁). With endpoints 0 and 1, summing the increments gives f₁ = Aⁿ/Dₙ for n+1 sites, where D₀ = 1 and Dₙ₊₁ = Aⁿ⁺¹ + B Dₙ. Positive odds and fresh contests ensure eventual absorption.

| Gap probability | Exchanges scored from | One founder in 100 |
|---|---|---|
| Either | First only | 1% |
| 13/32 | First two, one chosen uniformly | 1.0404% |
| 3/8 | First two, one chosen uniformly | 0.8615% |

[Lean](../lean/mathlib/Unification/Signalling/EchoResetInvasion.lean) proves the rectangle and gap signs for all later exchanges given the affine coefficients, and the two comparisons of the fixation fraction with neutrality for every population size above one. The contest interpretation and first-step derivation are on this page. Python checks the coefficients and the two-exchange first-step equations at sizes 2, 10 and 100.

Run `python3 -B checks/verify_echo_reset_invasion.py` at the root and `lake build Unification.Signalling.EchoResetInvasion` in `lean/mathlib`.

The [context comparison](ECHO_CONTEXT.md) varies the association between the starting bit and position.

**Thesis.** The value of a memory edit can appear only after the exchange that writes it. These contests give the reader a fresh resource history each time. Passing on the parent's phase or letting competition deplete the resource may change the outcome.
