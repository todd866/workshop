# Can exchange pay for a reader before its stock runs out?

A positive average return can coexist with almost certain shutdown. In this example the reader earns one credit per pair on average before capacity losses. Starting with 66 credits after construction, it survives every ordering of balanced blocks with capacity 120. Under independent draws with the same pair frequencies, only **0.131%** survive 1,000 pairs.

## Buying the first reader

Use one spendable balance. A transfer unit is 12 credits. Before construction the receiver accepts only the first offer in each fresh independent [inventory](TRANSFER_FLOW.md) and declines the second. Its balance moves up or down 12 with equal probability. It stops at six credits, too little to risk another debit. On reaching 78 it spends 12 to build the gate, leaving 66.

Starting with 18 credits, the probability of reaching construction is **one sixth**. Starting with 66 it is five sixths. Label levels 6+12i by i from zero to six. The success probability averages its neighbours with endpoint values zero and one, giving i/6. Six consecutive gains suffice to leave the interior, so the chance of remaining there vanishes geometrically. The average stopped balance equals the initial balance. Early successes come from fluctuations and are offset by failures.

Construction price, threshold and the available mechanism are assumptions. The threshold funds the worst-case guarantee below. For the balanced comparison a fresh block starts on construction. The independent comparison retains the original independent draws throughout. Survival figures below condition on construction.

## Operating from the same stock

Each pair draws twice without replacement from two positive and two negative offers. Each of the twelve ordered pairs of distinct labelled offers occurs once per balanced block in any order. In the independent control, each pair starts afresh and chooses one of the twelve uniformly. The receiver pays one credit upfront, accepts the first transfer and accepts the second only after a loss.

| Outcome | Count per balanced block | Final change | Largest temporary debit |
|---|---:|---:|---:|
| Gain first | 6 | +11 | 1 |
| Loss then gain | 4 | −1 | 13 |
| Two losses | 2 | −25 | 25 |

Check solvency after every debit. Clip surplus to capacity at settlement. The gate reads the difference in the [two-pool window](TRANSFER_FLOW.md). Charge fees and remove overflow symmetrically so they leave that difference unchanged. Allow a fixed, inaccessible baseline in each pool sufficient for the difference, and mixing after each accepted transfer. The financial constraint is on spendable total. The environment supplies fresh offers. Neither a closed material cycle nor the origin of the pools is assumed.

Each balanced block earns 12 credits before overflow, enough to repay the build in gross earnings. Always declining or always accepting the second offer earns zero before costs across a block. Other history-dependent policies might exploit the schedule. The calculation does not claim optimality against them.

## Why two thresholds?

For any block let L sum the magnitudes of negative final changes, S be its net change and D bound each temporary debit beyond its own negative final change. Here L = 54, S = 12 and D = 12. From balance b ≥ D+L with capacity C ≥ b, every prefix is safe and the ending balance is at least

    min(b+S, C−L).

Before any overflow, cumulative losses cannot exceed L. After the last overflow, the same bound applies starting from C. Hence C ≥ D+2L and S ≥ 0 restore readiness for the next block, even if losses cluster across the boundary.

Both bounds are tight here. Put two double losses before four loss-then-gain pairs. With 65 credits the last temporary debit fails. With capacity 119, put six gains before that adverse run and follow it immediately with another such run at the start of the next block. Even starting full fails. At capacity 120 and initial balance 66 the two blocks finish with 78.

The [shared-source model](TRANSFER_NETWORK.md) tests whether simultaneous differences between readers can replace balanced blocks.

## Independent control

At each step keep surviving mass by balance, branch with multiplicities 6, 4 and 2 and discard failed paths. Divide the surviving integer count by 12 raised to the number of pairs. From 66 with capacity 120 the survival probabilities are 89.511% after 12 pairs, 48.149% after 100 and 0.130824% after 1,000. Five consecutive double losses defeat even a full reserve. Independent nonoverlapping groups of five have a fixed positive chance of that sequence, so perpetual operation has probability zero. Any finite capacity has a sufficiently long adverse run.

[Lean](../lean/mathlib/Unification/Signalling/TransferCapital.lean) verifies the general reserve bound, the repeated-block guarantee for every permutation, the threshold witnesses and the rational hitting-probability equations. The probability interpretation and limiting arguments are on paper. The [checker](../checks/verify_transfer_capital.py) independently enumerates all 13,860 distinct orders of the three outcomes, tests smaller balances and capacities, and calculates survival by exact counts.

Run python3 checks/verify_transfer_capital.py and, under lean/mathlib, lake build Unification.Signalling.TransferCapital.

**Thesis.** An environment can support a durable reader by limiting how long losses accumulate. The same average flow can support only intermittent reading elsewhere. Whether interacting receivers can create this protection themselves remains open.
