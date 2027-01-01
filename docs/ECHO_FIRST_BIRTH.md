# Will two rare changes ever meet?

One of 100 readers pays for a shared gate. A different reader has the memory rule that benefits from it. With no further mutation, the chance of ever producing an offspring carrying both changes is below five per million at the mixing rate that supported growth in the [infinite population](ECHO_LINKAGE.md).

| Mixing rate | Chance of at least one combined birth per million populations | Combined type when rare in the infinite model |
|---|---:|---|
| Half the growth threshold | 4.266 to 4.346 | Grows to first order |
| Twice the growth threshold | 16.530 to 17.362 | Declines to first order |

The faster rate raises the chance of a first birth more than 3.8-fold. Neither interval estimates how often the new type persists. Even if every birth succeeded, the first interval would still bound the chance of establishment at the slower rate.

## What changed?

Keep the earlier fee of 900000000, the two reader choices, and the same reproductive weights based on expected payoffs against random partners sampled with replacement. Now replace the population each generation with N = 100 independently drawn offspring. Each inherits both traits from one selected parent or, with probability r, draws the two traits from independently selected parents. There is no migration or new mutation. The initial 98 passive copiers and two different single carriers reproduce the initial frequencies of the deterministic example.

## How to count without waiting for a rare birth

Before the first combined birth let B and C count the two single types. After selection let their parental probabilities be x and y. A child carries both with probability h = rxy. The single-type probabilities are x−h and y−h. The chance of a first success in the next generation is

    H = 1 − (1−h)ᴺ.

Track the product BC only while the combination has never appeared. Its next expected contribution from this state is

    K = N(N−1)(x−h)(y−h)(1−h)ᴺ⁻².

Choose an ordered pair of distinct children, one of each single type. Every other child must avoid the combination. This last factor matters because paths stop contributing at the first birth. We never renormalise the surviving population paths.

For all 5,151 possible triples of pre-birth counts at each rate, [exact integer checks](../checks/verify_echo_first_birth.py) give

    K ≤ 0.991 BC
    L (BC−K) ≤ 10⁹ H ≤ U (BC−K).

Here (L,U) is (4266,4346) or (16530,17362) in table order. The checker also sums all surviving multinomial outcomes independently for population sizes 2 through 8.

[Lean](../lean/mathlib/Unification/Signalling/EchoFirstBirth.lean) proves that the inequalities survive weighting and addition after clearing denominators, telescope over every finite horizon, and give geometric decay of the remaining expected pair count. Thus the eventual probability lies between L and U times the initial product divided by 10⁹. The limiting step uses 0.991 raised to the horizon tending to zero. With one of each the product is one. With ten of each in the same population the bounds are a hundred times larger. The constants are specific to the two rates and population size.

Run `python3 -B checks/verify_echo_first_birth.py` at the root and `lake build Unification.Signalling.EchoFirstBirth` in `lean/mathlib`.

The [repeated supply model](ECHO_ARRIVALS.md) gives new single carriers a share of the available places each generation.

**Thesis.** A combination can be valuable once present and still be very unlikely to appear. Repeated supply, spatial association and larger populations are distinct possible ways of changing that constraint. This calculation assumes none of them.
