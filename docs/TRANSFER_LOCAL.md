# Can a family learn from its own wait alone?

In the [repair queue](TRANSFER_QUEUE.md), a family compared every possible role using observations made even when it needed nothing. Here it measures only the time spent waiting on its own 58 requests. It can discard the total after one decision.

## One decision per sweep

Keep the fixed queue order and the [116 shared cues](TRANSFER_PATTERNS.md), each presented once in any order. A role stays fixed for the sweep. A family knows its position i, counting from zero. Each earlier family adds 29 units of waiting, plus another 29 if it uses the same role. A measured total above 29i + 14 therefore detects a clash even with an absolute error of 14 units in the total. At error 15 the readings possible with zero and one matching predecessor overlap.

Arrange the 115 roles in a common circle. Stay if there is no clash. Otherwise advance one place. The first user of each occupied role stays and every additional user moves. The decision needs one bit. The role, timing accumulator, rank and common cue schedule still require resources.

## Why the population settles

Once a role is occupied it remains occupied. If a role has two or more users after an update, the previous role must have had at least two before the update. Follow this argument backwards for 114 updates. All 115 roles would now be occupied, with one holding at least two users. That would require at least 116 families. The population has only 115.

Thus by sweep 114 there is one family per role. Starting together takes the full 114 sweeps. Forty seeded initial mixtures took 47 to 114. No family needs to observe a role that it did not use. The common successor rule is assumed. With identical users moving together and nobody staying behind, an initial crowd would simply circulate.

## Paying for the first sweep

Use the [pooled repair ledger](TRANSFER_MUTUAL.md). Let M be the population's constant margin per cue after paying for observation and operation, in units of one family's bill deviation. Assume 0 ≤ M ≤ 115, transferable balances and unlimited carry-over. A cue with w requests adds M + 115 − 2w to the pool.

After k cues at most 115 min(k,58) requests have occurred. The worst deficit therefore peaks at k = 58. The exact initial reserve guaranteeing a nonnegative balance for every start and cue ordering is

    58 (115 − M).

With everyone in one role and its 58 expensive cues first, equality is attained. At M = 1 this requires 6,612 units. Once roles separate, at most 58 requests occur together, so the same margin covers each cue with zero reserve. Every complete sweep adds 116M, so a single initial reserve suffices throughout learning. If M is negative, repeated complete sweeps eventually exhaust any finite reserve. This is a liquidity calculation. It does not price the machinery or explain how the initial reserve arose.

The [rank calculation](TRANSFER_RANK.md) shows why knowing queue position can bypass learning and when it can be inferred.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferLocal.lean) proves the detector, conservation, backward occupancy argument, maximum final occupancy and scaled integer reserve inequality. The passage from individual decisions to the count recurrence and the tight example are given above. The [exact check](../checks/verify_transfer_local.py) uses actual request rows, tests both error extremes, checks the first update after all 13,110 single substitutions in one assignment, and runs the convergence examples.

Run `python3 -B checks/verify_transfer_local.py` from the repository root. With the imported module built, run `lake env lean Unification/Signalling/TransferLocal.lean` from `lean/mathlib`.

**Thesis.** A shared resource can supply both a reason to listen and a physical signal. The waiting time that a user would prefer to avoid tells it when to change its behaviour. A viable mature population may still be unable to finance this process from its initial state.
