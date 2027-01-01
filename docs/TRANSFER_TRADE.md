# Can two users trade their way out of a trap?

The [private-delay experiment](TRANSFER_INCENTIVES.md) found two arrangements where no user could gain by moving one request. We enumerated every exchange in which two users each give up a cue used only by them within the pair and take the other's cue. The load on every cue stays fixed. Backup capacity is 29 and each alarm costs one unit.

| Starting point | Possible trades | Joint saving | Neither loses and one gains | Both gain |
|---|---:|---:|---:|---:|
| Trapped design | 5,610,059 | 0 | 0 | 0 |
| Trapped diverse population | 5,656,228 | 400 | 77 | 24 |

A zero in this table rules out an immediate improvement of the indicated kind. A sequence of neutral trades, a larger coalition or changes to the cue loads could behave differently.

## Why the pair can use its own costs

Split retained requests into those shared by both users and those exclusive to each. For cues they share, the traders exchange responsibility for the same alarms. They also exchange the same ordinary waits. Those changes cancel in their combined cost.

For each exclusive retained cue, only one user changes their participation in the corresponding pair of cues. The [single-user identity](TRANSFER_INCENTIVES.md) applies. A new repeat user faces an alarm exactly when adding them increases the number beyond capacity. Thus the change in both traders' combined cost equals the change in total excess over all cue pairs. Neither trader needs a count of distinct schedules or a desired target assignment.

## When a transfer matters

In the second population, users 19 and 66 exchanging cues 37 and 56 gave the largest combined saving, seven units. One lost three while the other gained ten. A payment of four units from the winner would leave gains of one and six. The best exchange benefiting both directly saved six units, with gains of two and four for users 23 and 107. Indices start at zero.

With transferable integer credits and no fee, all 400 joint savings could leave neither party worse off and at least one better off. Two strict gains require at least two units of joint savings. A fee paid by either participant reduces the available surplus by its amount. Transferability, enforcement and comparable units are additional assumptions. Waiting time itself cannot be handed to someone else.

## Who else waits?

For a cue pair with r repeat users, total backup delay is zero through 29 and r above 29. Consequently

    total backup delay = total excess + 29 × number of overloaded cue pairs.

| Traders | Combined cost change | Others helped | Others hurt | Net cost to others | Population cost change |
|---|---:|---:|---:|---:|---:|
| 19 and 66 | −7 | 26 | 38 | +29 | +22 |
| 23 and 107 | −6 | 21 | 55 | +87 | +81 |

The second trade reduced excess by six but increased the number of overloaded cue pairs by three. The 87 additional units of shared delay outweighed the saving. These are two examples selected for trader savings. They give no estimate of how often other users lose across all profitable exchanges.

The [threshold audit](TRANSFER_PIVOTAL.md) checks every exchange and derives the missing cost signal.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferTrade.lean) proves the cancellation given the split into common and exclusive costs, integer compensation conditions and the population delay identity. The [enumeration](../checks/verify_transfer_trade.py) reconstructs both endpoints, evaluates every eligible exchange and independently recomputes the full ledger for selected trades and periodic samples. Run `python3 -B checks/verify_transfer_trade.py` from the root and `lake env lean Unification/Signalling/TransferTrade.lean` in `lean/mathlib` with the import built.

**Thesis.** A shared resource can give two users a reason to cooperate while shifting costs onto the population that sustains them. Which relationships survive may depend on whether the users also experience the costs imposed on others.
