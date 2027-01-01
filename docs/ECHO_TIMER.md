# Can resource exchange pay for an inherited timer?

A receiver can benefit from measuring the delay between transfers and still lose to receivers that ignore it. The difference comes from what offspring must copy.

## What the receiver can change

Use the [two moving units](ECHO_TRANSIT.md) with crossing probability 7/8. The delay is independently one or two ticks with equal probability. The upstream flag marks the configuration that reverses the initial trace. There is no delay label.

The receiver can spend 1/4 of a resource unit per exchange to maintain a binary state. The first transfer sets it to zero. On each tick the same inherited function updates it. Without construction the state stays zero. The receiver chooses its action from the final state, local trace and upstream flag.

A construction switch, two update entries and eight action entries give 2,048 equally available designs. Each edit flips one entry with probability u, exclusively. Otherwise the design copies exactly. Expected unspent resources determine reproductive weight as in the earlier model. The price of 1/4 is an illustrative all-inclusive charge, close to the best possible timing saving of 1130/4096. The model supplies the ticks and the initial reference.

## The best response

Of the four binary update functions only negation puts the state in different positions after one and two ticks. The unique best built design alternates and follows the trace except when the flag is set after two ticks. Only then does it reverse the trace. The best design without a timer always follows the trace.

| Design | Best expected balance | Number attaining it |
|---|---:|---:|
| No timer | 65792/4096 | 64 |
| Timer | 65898/4096 | 1 |

The difference is 106/4096. A timing reference is essential. With an independent fair starting state every binary function gives the same distribution after one and two ticks. Even the best built design then loses the full maintenance charge relative to the best unbuilt one.

## What survives copying?

| Error probability per entry | Certified long-run share |
|---|---|
| 0.0001 | Over 95% use the unique best alternating design |
| 0.001 | Over 92% build no timer |

Every single edit removes the best timed design from its optimum. Without a timer, both update entries and four unreachable actions can mutate freely. The fractions of reproductive weight retained within the respective optimal groups are 1−11u and 1−5u. Multiplying by their balances reverses their ranking between these rates. That calculation motivates the comparison. The bounds above also include mutations entering each group from elsewhere.

[Lean](../lean/mathlib/Unification/Signalling/EchoTimer.lean) checks the binary dynamics, uniform phase control, entry penalties and retained-weight comparisons. The [integer checker](../checks/verify_echo_timer.py) enumerates the balances and applies the [equilibrium bound](ECHO_WIRING.md) to every parent column. The lower growth test uses the indicator of the best group within each target. Positive balances, single flips connecting all designs and positive copying probability give convergence from any nonempty starting mixture by Perron–Frobenius. That last argument is on paper.

The [relative phase model](ECHO_RELATIVE.md) allows the initial phase to route the trace without a reset.

**Thesis.** An exchange can fund the use of a reversible alternation as a clock. The result explains a selective advantage for timing relative to an event. It assumes a tick process and leaves the physical cost of establishing the reference open.

```sh
python3 -B checks/verify_echo_timer.py
cd lean/mathlib
lake build Unification.Signalling.EchoTimer
```
