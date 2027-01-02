# How often can a finite reserve support a reader?

A receiver can afford three probes now and still do better by searching less. In a 100-encounter example the optimal policy makes the full reader available for **56.04 encounters on average**. Even so, its chance of ending below the minimum operating balance is **69.4%** when ties favour the shorter search.

## Where the value comes from

Use the [first-hit search](TRANSFER_FORAGING.md) with initial packet value 13 and retention 2/3. Each encounter draws a fresh inventory independently. Consider one rare member among unconditional sharers. Its goal here is cumulative expected exchange advantage over always sharing. Search receipts pay for future observations. Exchange advantage cannot be spent on probes. This separates two accounts that were combined in the single-encounter comparison.

Before an encounter the member chooses a cutoff of one, two or three probes and stops at the first hit. It can condition refusal on the terminal observation. Let h(x) be the [rare-member linear coefficient](TRANSFER_SCARCITY.md), including stock probability. The contribution of refusal on j misses is

    m(j) = (22 / 8.98) Σₓ h(x) Pr(j initial misses | x).

The first hit after j misses contributes m(j) − m(j+1). All three hit contributions are negative. Only m(3) is positive among the four miss contributions, at about 10.225. Thus optimising the response gives zero exchange advantage for cutoffs one and two and a fixed positive expected advantage for cutoff three. Counting uses of cutoff three measures this objective in units of m(3). A use may end after a single hit. Shuffling fee burdens removes the advantage at every cutoff.

## What the balance permits

One unit equals nine ticks. A probe costs 45 ticks, a first hit pays 117, 78 or 52 ticks according to its position, and three misses pay nothing. The reserve starts full at 270 ticks and discards overflow. A member must be able to cover every probe it authorises. Below 45 ticks it stops permanently. There is no borrowing, idling or terminal reward.

| Policy | Expected uses over 100 encounters |
|---|---:|
| Longest affordable search | 54.24 |
| One probe below 173 ticks, three otherwise | 55.11 |
| One probe until full, three when full | 33.90 |
| Optimal by balance and time left | 56.04 |

With 100 encounters remaining, three probes are optimal at balances 147–152, one at 153–172, and three again from 173. With ten encounters left, three win everywhere they are affordable. These switches depend on discrete payouts and the horizon. The comparison with 173 uses a threshold suggested by the optimal table.

The [settlement model](TRANSFER_SETTLEMENT.md) lets gains and losses enter the reserve.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferSolvency.lean) proves a general finite-horizon Bellman verification lemma for integer tables. Nonnegative transition weights preserve continuation bounds, and an attaining feasible policy is optimal among time and state policies. The [exact checker](../checks/verify_transfer_solvency.py) derives the response signs, scales each horizon by the common probability denominator raised to that horizon, and compares all feasible actions at each balance. A separate forward propagation from full capacity matches the optimum and preserves total probability. The numerical instance is checked outside Lean.

    python3 -B checks/verify_transfer_solvency.py
    cd lean/mathlib
    lake build Unification.Signalling.TransferSolvency

**Thesis.** A population can retain the means to interpret an observation while intermittently foregoing its use. The example assumes a controller with free access to its balance and time remaining. It does not explain the origin of that controller or price its operation.
