# What if the next exchange starts where the last one ended?

Carry both resource positions and the binary phase forward in the [relative phase model](ECHO_RELATIVE.md). A fixed alternating receiver eventually beats every tested history-free strategy. A one-bit record of the last flag beats that same alternating receiver much sooner. Both comparisons use expected cumulative balances.

## Which strategies are compared?

The two units cross independently with probability 7/8 per tick. Each exchange draws a fresh fair direction and lasts one or two ticks with equal probability. There is no gap between exchanges. Both units and the phase start in any of eight joint states. Readers cannot inspect the positions directly. As before, the flag reports whether the final position is 00.

- **Alternation.** The first trace reverses the direction at 00 for phase zero and 11 for phase one. The phase flips each tick. Reverse the observed trace only on a flag with final phase zero. Upkeep costs 1/4 per exchange.
- **No retained state.** Choose one reversing position and any of sixteen action tables on trace and flag. There is no upkeep. We allow a different choice for each initial state and exchange number, without access to intervening observations or positions.
- **Last flag.** Reverse the first trace at 00. Use the previous flag to undo that reversal, starting with a blank bit. Store the current flag for next time. Charge the same 1/4 as for alternation.

Each miss costs 10. Initial preparation costs and average storage charges cancel in the comparison because the direction is fair and the position process is shared. These are additive balances without closure or reproduction.

## Two crossovers

| Expected advantage, worst starting conditions | Earlier horizon | Later horizon |
|---|---:|---:|
| Alternation over the best history-free schedule | −0.0153 at 75 | +0.2047 at 76 |
| Last flag over alternation | −0.4717 at 8 | +1.4501 at 9 |

At 75 a fixed opponent that reverses at position 01 and always follows its trace still leads from position 00 and phase zero. At 76 even the best schedule falls behind from every start. The expected increment for that exchange is positive against every fixed action table from every state. All later increments are positive by averaging over transitions.

For the last flag the advantage follows directly from continuity. The event that reversed the current trace is exactly the event that set the previous flag. Only the first exchange lacks this information. After that the record corrects every reversal, so the advantage cannot decrease. The two crossovers compare fixed architectures under the same task. They do not establish optimality among arbitrary feedback systems.

## How reliable must the record be?

The eight-state transition has equal row and column sums. Under uniform stationary operation the alternating reader's return error is 1663/8192. Suppose the saved flag is independently inverted with probability e and the record costs an additional c per exchange. After initialisation the stated last-flag policy earns more when

    10e + c < 10 × 1663/8192.

At equal charges the crossover is about 20.3% corruption. The comparison keeps the decoding policy fixed. Real costs of writing, resetting and maintaining these devices are outside the model.

## Verification

[Lean](../lean/mathlib/Unification/Signalling/EchoContinuity.lean) checks exact correction, persistence of nonnegative increments and positive cumulative leads, and the stationary price comparison. The [integer checker](../checks/verify_echo_continuity.py) propagates all eight starts and 64 history-free alternatives with a common denominator of 8192 per exchange. It takes the minimum advantage separately at every exchange number before summing. This permits the opponent to adapt to the schedule but prevents it from learning the realised history.

The [history comparison](ECHO_HISTORY.md) allows resource movement between exchanges and lets a saved flag steer the next route.

**Thesis.** The value of a clock depends on the histories a competing receiver can retain. Here the environment carries a useful distinction from one exchange to the next. Remembering that distinction can outperform tracking phase.

```sh
python3 -B checks/verify_echo_continuity.py
cd lean/mathlib
lake build Unification.Signalling.EchoContinuity
```
