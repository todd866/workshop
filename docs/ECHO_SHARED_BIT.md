# Can the same bit serve as a record and an oscillator?

In the [stationary exchange model](ECHO_HISTORY.md), one reused bit can match or beat the best reader with a saved flag and an independently cycling bit at every gap crossing probability q. A second copy can improve accuracy when the phase starts from the flag. The extra saving is always below 0.20 resource units per exchange.

## What changes in the comparison?

Call the previous flag F and the parity of the elapsed ticks P. Each reader chooses a reversing position at the start, then predicts the direction from the trace, current flag and available state at the end.

| Reader | At the start | At the end |
|---|---|---|
| [Independent pair](ECHO_HYBRID.md) | F and a fair independent phase R | F and R XOR P |
| Reused bit | F | F XOR P |
| Reused bit with a copy | F | F and F XOR P |

The reused bit holds the previous flag through the gap, steers the route, then toggles once per tick. After the decision it takes the current flag. The reader cannot inspect the chosen route again at the end. The copy allows recovery of P. All readers know q. The phase change is reversible. Overwriting the bit with a new flag can lose information.

## Why a copy sometimes helps

The reused bit alone cannot distinguish a previous flag of zero with an odd delay from a flag of one with an even delay. Given a fixed route choice and the same visible inputs, a copy improves a decision precisely when the two histories strictly favour different actions. A tie in either history permits a common optimum.

| q | Independent pair error | Reused bit error | With copy error |
|---:|---:|---:|---:|
| 3/8 | 96663/524288 | 45239/262144 | 45239/262144 |
| 47/100 | 1663/8192 | 8311097/40960000 | 47/256 |
| 1/2 | 1663/8192 | 3167/16384 | 47/256 |

At q = 3/8 a best shared policy reverses the initial trace at position 00 after a blank flag and 11 after a set flag. It corrects the trace when the current flag is set and the final bit is zero. Keeping the copy adds nothing here.

At q = 47/100 the copy saves 791097/4096000, about 0.1931 units per exchange at ten units per miss. The full-range upper bound is 413445/2097152, about 0.1972. This brackets the largest possible saving without locating its exact maximum. An extra charge of 1/4 always exceeds it. These comparisons assume equal costs for routing and updating the existing bit. They give a budget for additional hardware, not a physical estimate of its cost.

## Verification over the entire interval

For each half of the q interval, the [exact checker](../checks/verify_echo_shared_bit.py) uses the same [movement histories](../checks/verify_echo_hybrid.py) as the independent reader. For a fair direction each final observation needs only a choice between following and reversing the trace. There are 256 shared policies. With a copy the 64 choices for each old flag can be optimised separately.

Each policy has three error coefficients conditional on refreshing zero, one or two positions. Their weights are (1−x)², 2x(1−x) and x² for x = 2 min(q,1−q). Policies dominated in all coefficients can be discarded.

For each remaining independent pair the checker finds two shared policies whose average error is no greater in every coefficient. The cheaper one therefore suffices at each q. Against each retained-copy policy, the checker subdivides the quadratic into intervals and finds a shared competitor on each interval. Bounding all three coefficients of the difference bounds the whole interval. No interpolation from the examples is needed.

[Lean](../lean/mathlib/Unification/Signalling/EchoSharedBit.lean) verifies the information loss and recovery identities, decision conflict criterion, averaging step, quadratic subdivision and coefficient bound. The finite policy comparisons use exact rational arithmetic.

The [event reset model](ECHO_EVENT_RESET.md) lets the update vary.

**Thesis.** A stored event can set the initial condition of a reversible process. Its value can then depend on the relation between past and present even when the original event cannot be recovered from the final state alone.

```sh
python3 -B checks/verify_echo_hybrid.py
python3 -B checks/verify_echo_shared_bit.py
cd lean/mathlib
lake build Unification.Signalling.EchoSharedBit
```
