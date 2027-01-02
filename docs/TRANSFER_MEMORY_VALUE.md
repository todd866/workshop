# Can memory beat a timer at the same balance?

Two prospective partners have each completed one exchange and hold 207 ticks. One agreed to pool when doing so left its own access to a full search unchanged. The other needed the transfer to afford that search. Only the first decision reveals whether the partner will accept a tie again.

## A controlled comparison

Following the [timer control](TRANSFER_VOTES.md), change the vote to a one-step decision. Each member values access to the next full search at 198 ticks or more. W accepts ties and gains. S requires a strict gain. Both must consent. Use the independent returns and cap from the [insurance model](TRANSFER_INSURANCE.md). Compare keeping private proceeds with averaging the two balances before capping each at 270.

Draw two independent pairs, each with a W focal member and a candidate who is W with probability p. Start everyone at 270. Keep trials in which both pairs renew at 207. The only possible pre-cap balances are 342 and 72 in either order. Write c for the probability of one specified order before votes. When the candidate has 342, renewal requires W. When it has 72, either type accepts. Thus a qualifying candidate has a tie history with probability a = p/(1+p), and the other history leaves the prior p unchanged.

Allow a W chooser at 207 to pick either candidate freely for one fresh encounter. Score the chooser's access to a full search after that encounter. The two candidate types give access probabilities H = 0.829620 and L = 0.598410 respectively (rounded). The history values are H and pH + (1−p)L. A timer or random choice independent of history sees exchangeable labels. Preferring a recorded tie, choosing the first label on equal records, improves on that baseline only when the first candidate has no tie and the second has one.

| W prior | Both qualify | Blind access given qualification | With memory |
|---|---|---|---|
| 1/4 | 0.01295% | 69.09% | 71.86% |
| 1/2 | 0.01865% | 75.26% | 77.82% |
| 3/4 | 0.02539% | 79.66% | 81.07% |
| 1 | 0.03316% | 82.96% | 82.96% |

## What could this pay for?

The conditional gain is a(1−a)(1−p)(H−L), maximal at p = 1/3. If policies agree elsewhere, multiplying by the qualification probability c²(1+p)² gives c²p(1−p)(H−L), maximal at p = 1/2. Even there this amounts to about 4.79 extra full-search opportunities per million paired trials. Independent symmetric record flips at rate e multiply either gain by 1−2e for the unchanged policy. At half noise the advantage vanishes. Above half noise the policy favours the wrong history on average.

The [budget comparison](TRANSFER_MEMORY_BUDGET.md) counts every balance and charges the chooser.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferMemoryValue.lean) checks the evidence rule, choice and noise identities, positivity conditions and the two square identities for the maxima. In those choice identities high and low denote history values. The probability reduction above is by hand. The [exact checker](../checks/verify_transfer_memory_value.py) enumerates outcomes at the four priors and five noise levels from zero to one in quarters.

    python3 -B checks/verify_transfer_memory_value.py
    cd lean/mathlib
    lake build Unification.Signalling.TransferMemoryValue

**Thesis.** An exchange can both replenish a resource and reveal a partner's future willingness to share. The example assumes visible histories, stable rules and free rematching. It leaves the displaced member unscored and does not derive the origin of memory or a population equilibrium.
