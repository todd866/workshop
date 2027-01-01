# Can an uninformative input become worth reconnecting?

Two exchange environments agree on every pair of measurements. In one, more than 70% of receivers eventually close a connection. In the other, more than 80% open it. The only change is how often an upstream trace coincides with a local error.

## What changes in the environment?

Keep the fair transfer and return of [paid storage](ECHO_STOCK.md). H indicates that the first preparation was correct. A local trace X gets H wrong with probability 1/4. An upstream flag U is set with probability 1/4. Draw H independently of the error E and flag U, then set X = H XOR E.

| | U = 0 | U = 1 |
|---|---:|---:|
| E = 0 | 1/2 + t | 1/4 − t |
| E = 1 | 1/4 − t | t |

For 0 ≤ t ≤ 1/4 the distributions of (H,X), (H,U) and (X,U) are fixed. In particular, U alone gives no clue about H. E is derived from H and X and is unavailable to the reader.

On an unflagged exchange the cheaper action always follows X. When U = 1 the error probability is 4t. Above t = 1/8 the cheaper action reverses X on flagged exchanges. The unique best table is then XOR. Below the threshold it copies X. At equality either action works on each flagged input. The expected reduction in miss costs from switching from copying to XOR is 10(2t−1/4).

## What evolves?

This variant of [mutable links](ECHO_LINKS.md) fixes two storage sites and lets the response to each input pair mutate independently. It replaces the chain decoder with four freely mutable action bits and one gate. A closed gate always reads the two entries for U = 0. An open gate reads the actual pair. All sixteen Boolean rules are available when open. The model supplies no preferred rule.

Both sites cost 1/8 each and each filled site costs another 1/4. Opening the gate is free. Each miss costs 10. Reproduction is proportional to the expected remainder from 24. Each of five possible bit flips occurs with probability 0.01, exclusively. The other 95% copy exactly. The model is deterministic and uses an infinite population.

| t | Guaranteed share from every starting mixture | Generations sufficient |
|---|---|---:|
| 1/16 | Closed above 70% | 220 |
| 19/160 | Closed above half | 137 |
| 21/160 | Open above half | 132 |
| 3/16 | Open above 80% | 107 |
| 3/16 | XOR below half | 57 |
| 1/5 | XOR above half | 134 |
| 1/4 | XOR above 60% | 89 |

These are bounds after the environment changes and at all later generations while it remains fixed. They apply even after repeated changes if each regime lasts long enough. At t = 1/8 changing the gate alone leaves each table's expected payoff unchanged. Symmetry under gate reversal and the unique positive equilibrium of the primitive update give equal gate shares there. The sampled bounds do not establish monotonicity across the whole interval.

## Verification

For a target fraction a/b, assign each target type the score b−a and each other type −a. Multiply each parent's expected offspring score by its remaining resources. Repeat this backwards calculation until every possible founder has positive score. Scaling weights to integers preserves signs. By linearity the same inequality holds for every nonzero nonnegative founder mixture. Intermediate normalisation changes only a common factor. Starting the same argument later proves persistence.

[Lean](../lean/mathlib/Unification/Signalling/EchoReopen.lean) verifies the three pair identities for integer weights, the optimal decisions, gate neutrality at equality and the positive sum for finite founder lists. The [exact checker](../checks/verify_echo_reopen.py) tests the tables on 41 environments and certifies the seven bounds over all 32 founder types. The extension to arbitrary real mixtures and convergence at equality are paper arguments.

The [conserved exchange model](ECHO_TRANSIT.md) derives the joint distribution from two moving units.

**Thesis.** A transaction can support a reader for a relationship that no pairwise survey would detect. Opening access and acquiring a specific interpretation are separate evolutionary outcomes. The joint error process is supplied by the environment. Its physical origin remains open.

```sh
python3 -B checks/verify_echo_reopen.py
cd lean/mathlib
lake build Unification.Signalling.EchoReopen
```
