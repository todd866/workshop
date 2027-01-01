# Can a receiver use an oscillator without resetting it?

A fair binary phase tells the reader nothing about whether one or two ticks elapsed. It can still help interpret an exchange if the initial phase helped route the trace. In this example a static bit and an alternating bit agree on every three-variable distribution and disagree on the best return action.

## A relative reference

Keep the [two moving units](ECHO_TRANSIT.md), crossing probability 7/8 and equal chances of one or two ticks. At the start of each exchange the direction H, position and phase R are independent and uniform. The trace X copies H except at one reversing position for each initial phase. Thus the trace is 75% accurate in either phase. The final flag U reports position 00. The final phase Y comes from applying the same binary function once per tick. The reader sees X, U and Y and must predict H.

Unlike the [fixed routing comparison](ECHO_TIMER.md), the reversing position can depend on R. The phase is already present at the first contact. No operation sets it to a preferred value. The model assumes fresh uniform initial conditions for each exchange.

Take position 00 to reverse the trace in phase zero and 11 in phase one. With alternation, seeing a flag and final phase zero leaves two possibilities. After one tick the initial phase was one, and reaching 00 from 11 takes two crossings. After two ticks the initial phase was zero, and both units must finish on their starting sides.

| Dynamics | Error probability given U = 1 and Y = 0 | Best action in that case |
|---|---:|---|
| Static | 2564/8192 | Follow X |
| Alternating | 5636/8192 | Reverse X |

The second numerator is 56² + 50². Each unit crosses with probability 56/64 in one tick and returns with probability 50/64 in two. The flag and phase combination occurs with probability 1/8. At all other readings the best action follows X.

## What a survey of triples would miss

For a fixed pair of reversing positions, changing from static to alternating preserves every triple among H, X, U and Y.

- Omit Y and the final phase update has no effect on the other variables.
- Omit U and the trace has the same accuracy in either initial phase at either delay.
- Omit H or X and the remaining direction bit is fair conditional on the entire position and phase history. The distribution of U and Y is unchanged.

Even the observed input distribution is identical. Which action pays depends on the joint law including the outcome. The best alternating design saves 1925/4096 per exchange over following X. A charge of 1/4 leaves a net gain of 901/4096.

## Can a population acquire the relationship?

Each individual inherits one construction bit, four bits specifying the two reversing positions, two update entries and eight action entries. Without construction, phase zero selects the route and response. All four update functions are available. The same budget of 24 pays the two storage charges, the miss costs and the optional phase charge. Each of fifteen edits flips one bit with probability u, exclusively. Reproduction is proportional to expected remaining resources.

Only two of 32,768 designs attain the highest return. Both alternate and use opposite corners 00 and 11, exchanging which phase selects each. In the deterministic population, from any nonempty starting mixture, the two together have over 95% at equilibrium for u = 0.0001. Unbuilt designs have over 54% at u = 0.002 and over 62% at u = 0.004. These are lower bounds, not estimates of a monotone trend.

## When static storage wins

Hold the average accuracy at 75% but allow both reversals to occur in the same phase. Across all 28 placements, the best static design saves 1125/2048 before the phase charge, exceeding the best alternating saving. The phase can now directly identify a less reliable trace. This control compares best decisions and is outside the inherited population above.

[Lean](../lean/mathlib/Unification/Signalling/EchoRelative.lean) checks the flag comparisons, unflagged bound, marginal identities and saving arithmetic. The [exact checker](../checks/verify_echo_relative.py) compares all triples at all 16 balanced routings, scores all designs and uses the [population certificate](ECHO_WIRING.md) for the three equilibrium bounds. Convergence uses the same primitive matrix argument on paper. All balances are positive, single edits connect the population and unchanged copying has positive probability.

The [continuous exchange model](ECHO_CONTINUITY.md) retains the end positions and phase, and compares a one-bit record.

**Thesis.** A clock can be useful through the relationship it preserves between contacts. Here it carries no stand-alone delay signal. The example assumes ticks, a readable phase and a specified price. It leaves the cost of physical coupling open.

```sh
python3 -B checks/verify_echo_relative.py
cd lean/mathlib
lake build Unification.Signalling.EchoRelative
```
