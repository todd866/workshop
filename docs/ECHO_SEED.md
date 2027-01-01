# Can a population supply its own reference after withdrawal?

Yes in a finite model. A receiver can use a sample it already takes to establish which phase to protect. When memory is short, waiting for corroboration can cost more than it gains.

## No designated phase in the receiver

Keep the twelve units, five labels and [one vote over 36 updates](ECHO_TRIGGER.md). A copy reads one unit. A vote takes two extra reads and overrides the first if the extras agree. All reads sample uniformly with replacement. Each write redraws uniformly with probability 1/5 and overwrites one random unit. The original exterior sources are absent.

Start with an empty memory. Compare two rules.

* **First sample.** Store the first label read, copy it and vote on the first subsequent mismatch.
* **Confirmation.** Keep the last label as a candidate until two consecutive reads agree. Copy throughout this search. Lock their label and vote on the first subsequent mismatch.

After voting, copy for the rest of the run. Always vote on the last update if the vote remains unused. Before each new comparison, independently forget the stored label and its confirmation status with probability f. When empty, start again using the current read. Both policies use exactly 38 population reads and 36 writes over a complete run. Only the scorer knows the initial leader. Either rule can latch onto a rival.

## Exact outcomes

For each rule count the initially leading mixtures where it strictly beats the best fixed voting time for that mixture. There are 37 mixtures up to rival permutation. Continuous protection requires a strict lead throughout. Recovery scores only the final strict lead.

| Forget probability per update | Continuous, first | Continuous, confirmed | Recovery, first | Recovery, confirmed |
|---:|---:|---:|---:|---:|
| 0 | 37 | 37 | 37 | 37 |
| 1/2 | 37 | 37 | 37 | 37 |
| 9/10 | 37 | 4 | 37 | 9 |
| 1 | 0 | 0 | 0 | 0 |

These counts describe the direction of a difference, not its size. With reliable memory, confirmation beats the first sample in 35 mixtures for continuous protection and 36 for recovery. With 90% forgetting it beats the first sample in neither task in any mixture. The confirmation rule needs the candidate to survive long enough to see agreement and then a mismatch. Complete loss makes both rules identical to a vote at the deadline.

| Outcome with reliable memory | Best fixed | First sample | Confirmation | Supplied leader | Supplied largest rival |
|---|---:|---:|---:|---:|---:|
| Continuous, (11,1,0,0,0) | 64.33% | 69.00% | 69.22% | 69.62% | 63.41% |
| Recovery, (6,5,1,0,0) | 40.34% | 40.68% | 40.81% | 41.88% | 39.25% |

The last two columns start with an already locked reference. They illustrate the price of protecting a different phase. Maintaining the initial leader is a scoring convention. Whether that response remains useful depends on its environment.

## Why agreement can help

Freeze the population for a separate one-step comparison. Write p for the focal frequency and xᵢ for the four rivals. Take a reference independently of the next three reads. Let q be its probability of naming the focal phase and z the sum of rival reference probabilities weighted by their population frequencies. The change in proposed focal probability from gating an ordinary vote on mismatch is

    p (q Σ xᵢ² − p z).

A fresh population sample makes this exactly zero. If instead two independent samples agreed and their common label is stored, multiply the change by the agreement probability p² + Σ xᵢ² to obtain

    p² Σ xᵢ² (p − xᵢ).

This is positive for a strict leader with at least one rival. The frozen calculation does not give the law of the first repeated label in an evolving population. Earlier writes, search duration and forgetting all change that law.

## Verification and biological thesis

[Lean](../lean/mathlib/Unification/Signalling/EchoSeed.lean) checks the one-step identities. The [exact calculation](../checks/verify_echo_seed.py) tracks the marked rival separately even if its count reaches zero, checks its unmarked transitions against the earlier kernel and checks the deadline limit. Run `python3 -B checks/verify_echo_seed.py` and, from lean/mathlib, `lake build Unification.Signalling.EchoSeed`.

The population supplies the content of a protective record. The comparison mechanism, storage, deadline and initial asymmetry are supplied. The calculation leaves the energy cost of maintaining a record and the origin of the receiver open. A biological comparison should separate loss of stored information from corruption of the incoming signal.
