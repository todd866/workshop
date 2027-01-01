# Can reversible dynamics build a sharper reference from weak agreements?

The [phase reader](ECHO_PHASE.md) used a prepared register. Consider a source of pairs of five-bin phases (A,B). Each phase alone is uniform. With probability b the pair shares a draw, otherwise the two draws are independent. Replacing B by B−A modulo five keeps the operation reversible. The difference has probability p = (1+4b)/5 of zero and q = (1−b)/5 of each other value. Its weak bias comes entirely from the supplied relationship.

## Concentrating agreement

Take three independent differences a,b₁,c. Use b₁ if it agrees with c, otherwise use a. Keep the two offsets b₁−a and c−a alongside this vote. The offsets tell us whether to subtract the first offset from the vote to recover a. Addition then recovers the rest. This is a five-state relative of [reversible majority compression](https://arxiv.org/abs/quant-ph/0703194).

For p > q, the vote also maximises the likelihood of a common unknown centre for three symmetric readings. Each match contributes a factor p/q, with ties broken by the first reading. This local argument does not imply that a tree of votes is optimal for a large batch.

A correct first reading is lost when the other two agree on the same wrong answer. An incorrect one is rescued when both others are correct. Thus the new probability is p(1−4q²)+(1−p)p². If each vote survives with probability r and is otherwise replaced by an independent uniform phase, the next bias equals

    b′ = r b (6+3b−4b²)/5.

A depth d tree uses 3ᵈ independent pairs. The noise step is an extra channel. The reversible vote alone does not implement that channel.

## Two different thresholds

The maximum multiplier for positive b is 21r/16, attained at b = 3/8. Below r = 16/21 every positive bias shrinks. Above r = 5/6 even arbitrarily weak positive bias initially grows. Between these values there is a minimum seed size. The two positive fixed points solve 4b²−3b+5/r−6 = 0. The map is increasing on [0,1], so iterates cannot cross a fixed point. At r = 0.8 the lower threshold is about 0.09549. Starting at 0.09 fades, while 0.10 grows toward 0.65451. Zero stays zero for every r.

These are depth limits for independent branches. A finite supply bounds the attainable depth. Reusing the same three votes as if they were fresh independent samples would invalidate the recursion.

## The resource ledger

For a degenerate register with a uniform equilibrium distribution, the relative entropy in nats is I(b) = p ln(5p) + 4q ln(5q). This also equals the mutual information in the original pair. Under [isothermal nonequilibrium free-energy accounting](https://arxiv.org/abs/1104.5165), preparing a pair from independent equilibrium at fixed endpoint energies requires at least kBT I(b) in average work. The source may instead supply the pairs already correlated.

A permutation of the complete registers preserves their joint entropy. The relative entropy in the selected output cannot exceed the total input relative entropy. The remainder includes correlations with the side registers. The phase shear can be undone after a nondestructive read if its controls remain available. The cost of supplying those controls, readout, resetting output memory and operating the physical device remains unpriced.

## Fixed supply, different allocations

Use 243 input pairs at b = 0.2 and 243 forecast trials, without vote noise. Divide the pairs into independent groups, giving each group as many trials as input pairs. Each group builds one reference and reuses it. Feed it into the five-bin circuit with offset zero and response one. Choose the best fixed count reader for each depth under equal condition frequencies. Future trials are independent conditional on that reference. There is no recalibration.

| Pairs per reference | Independent references | Mean accuracy | Standard deviation of batch accuracy |
|---:|---:|---:|---:|
| 1 | 243 | 52.73% | 3.20 percentage points |
| 9 | 27 | 53.57% | 3.29 percentage points |
| 27 | 9 | 54.22% | 3.47 percentage points |
| 81 | 3 | 55.07% | 3.89 percentage points |
| 243 | 1 | 56.08% | 4.58 percentage points |

For conditional accuracy X and g groups the variance is Var(X)/g + E[X(1−X)]/243. With one reference the chance of selecting a phase whose conditional accuracy falls below the uniform-reference baseline of 52.39% is 21.05%. Reusing it more often cannot average away that shared error. The 243 inputs contain 16.716 nats of relative entropy in total. The single selected register carries 0.803 nats.

**Thesis.** A collective reference can concentrate weak environmental agreements into a reusable signal. Independent references can diversify the risk of a persistent error. The model assumes access to correlated pairs and does not show how an early cell acquired them.

[Lean](../lean/mathlib/Unification/Signalling/EchoReference.lean) checks restoration, reuse through the shear, bias and peak identities. The threshold interpretation and entropy accounting are on paper. The [replay](../checks/verify_echo_reference.py) enumerates all 125 inputs, checks likelihood on a grid and calculates batch moments.

    (cd lean/mathlib && lake build Unification.Signalling.EchoReference)
    python3 -B checks/verify_echo_reference.py
