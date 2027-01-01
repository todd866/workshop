# When must independent readers communicate again?

Five senders with one local bit each can reproduce a collective threshold decision without sharing a carry register. In a fixed example they need a final exchange in 5.11% of windows. That exchange raises accuracy by only 0.059 percentage points over the best decision based on the pulse count. Preserving a rule and improving its performance are different objectives.

## A shared count with private remainders

Use the [three-valued comparison](ECHO_CONTRAST.md). Each sender starts with zero carry. At each observation it adds the value 0, 1 or 2 to its carry, emits the quotient on division by two and keeps the remainder. The receiver counts all emitted pulses, without their identities. Let P be that count, m the number of senders, C the sum of the final carry bits and K the evidence threshold. Then

    total evidence = 2P + C,    0 ≤ C ≤ m.

If 2P ≥ K the answer is yes. If 2P + m < K the answer is no. Otherwise the receiver requests the bits in one final slot and accepts when C ≥ K − 2P. No independence assumption enters the identity. All senders must retain their bits until the query opportunity. The receiver needs a counter, a window boundary, a way to request a response and a way to count simultaneous pulses.

For m equal streams of length n, at given P the attainable C range from zero through min(m, mn−P). Indeed a sender reserving one unit of remainder can emit at most n−1 pulses. For any C in that range reserve C such senders and distribute P pulses within the capacities. Each resulting local sum is attainable. Thus the upper test can be tightened near saturation.

## Why the last slot matters

Take m = 5, n = 44 and K = 252. The only ambiguous totals are P = 124 and P = 125. Both possible answers occur at each total. The extra slot is also necessary in the worst case for any deterministic scheme with isolated causal encoders sending one bit each per tick, even if the decoder sees the individual histories.

Fix one sender's first 43 readings at zero. Its final map from three inputs to two outputs merges at least two values. Other senders can supply either 250 or 251 units, so the decoder must distinguish both cuts at 2 and 1 on that last input. The merged pair straddles one cut. Choose the corresponding other histories and hold them fixed. The receiver then sees identical transcripts for opposite verdicts. Feedback during sampling or an extra timing channel would change the premises.

## Does accuracy justify the exchange?

Use the frozen panel and equally likely targets A and B from the [contrast calculation](ECHO_CONTRAST.md). Each source produces 44 independent samples. Readers assigned to the same source receive identical streams. Different sources are independent. A correct action chooses voting for A and copying for B.

| Readers per independent source | Query rate | Mean extra pulses per window | Verdict changed vs discarding carries | Best accuracy from P alone | Exact rule accuracy |
|---|---:|---:|---:|---:|---:|
| 1, 1, 1, 1, 1 | 5.11% | 0.128 | 2.56% | 89.968% | 90.028% |
| 2, 3 | 5.22% | 0.131 | 2.62% | 78.631% | 78.702% |
| 5 | 10.93% | 0.273 | 5.47% | 71.558% | 71.741% |

For each observed count, the best count-only decision chooses the target with larger joint probability mass at that count. Applying the same comparison to (P,C) gives the same average accuracy as the exact rule in these examples. Extra pulses count ones only. Request signalling, waiting and the cost of maintaining the registers are excluded.

With independent sources and one unit of reward per correct decision, querying at P = 124 buys 0.005809 units in conditional expectation. At P = 125 it buys 0.017401. A flat price of 0.01 per query therefore favours asking only at 125 if accuracy net of that price is the objective. This would sometimes abandon the original verdict. The price has no assigned physical units.

**Thesis.** A population may retain fine distinctions locally and recruit them only when a collective decision depends on them. The model supplies the pulse code and the query mechanism. Correlated inputs leave the protocol exact while reducing how much it learns about the environment.

## Verification

[Lean](../lean/mathlib/Unification/Signalling/EchoResidual.lean) proves the pooled identity, the decision for arbitrary finite lists of streams and the obstruction to resolving both final cuts with one bit. The reduction from isolated senders and the attainable range are paper arguments. Run `lake build Unification.Signalling.EchoResidual` from `lean/mathlib`.

The [exact check](../checks/verify_echo_residual.py) enumerates short histories and convolves the finite distributions for each source grouping. It compares the independent case with the single stream calculation. Run `python3 -B checks/verify_echo_residual.py` from the repository root.
