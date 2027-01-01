# Can a reader recognise a convention from continued contact?

An extra observation changes what the reader can learn. If it knows whether its partner paid to stay, it can recognise which of two established conventions is in use. A counter with four states suffices for the evidence. This does not estimate what contact is worth.

## A revealing event

Keep the [two conventions](TRANSFER_CONVENTION.md) and the [fresh-match marker](TRANSFER_RECEIPTS.md). The narrow convention pays after earning six half-units. The broad convention pays after five or six. Each pair has eight half-units available. The signal flips independently with probability 1/4 each tick.

In a two-block trial count one mark if all three conditions hold.

1. The reader earned exactly four half-units in the first block. It must rematch and will read early.
2. The reader earned exactly three half-units in the second block.
3. The partnership was retained at the end of that block.

The reader cannot pay with three. Its partner can have earned at most five. Continued contact therefore reveals that a five earner paid. The observer needs to distinguish paid continuation from a chance reunion. It never sees its partner's earnings.

Collect marks over 1,152 disjoint trials, saturating the counter at three. Use the broad convention next epoch if the counter reached three and the narrow one otherwise. Clear the counter. The two bits exclude the clock, the marker, the contact observation and the stored policy.

## What the extra observation buys

After three population updates from uniform schedules under each policy, consider readers receiving the marker in the following block. These are the exact conditional probabilities rounded to percentages, without recording error.

| Policy | Earn three next | Earn three and stay |
|---|---:|---:|
| Narrow | 23.234% | 0% |
| Broad | 23.485% | 3.278% |

Counting every receipt of three would count many cases where neither could maintain the bond. At the other extreme, if an otherwise unmarked trial independently generates a false mark with probability 0.001, a perfectly narrow population gets an 11.02% false broad classification rate. The three-mark rule needs reliable observations.

## Why both histories can persist

Use the same initialisation as the [receipt estimator](TRANSFER_RECEIPTS.md), including three updates and a first training epoch with the starting policy frozen. Use the 1,152-trial length for every epoch. The common fee is 0.0945. Within each of the two established neighbourhoods, following the local convention is the strict one-block best reply to that convention. We assume the two candidate rules are available. The reader learns which one is used.

The following bounds concern a deterministic large-population law with uniform rematching, independent fresh signal paths and payment errors confined to eligible earners. Suppose at most 1/12000 of readers use the other convention in the current epoch. Even under sorting at most 1/6000 of pair mass is affected, preserving the earlier invariant neighbourhood. Allow a further conditional probability of at most 1/40000 per trial that the recorded mark differs from the true event.

* The marker occurs with conditional probability at least 27/64 by the no-flip path. In a fresh match the probabilities of a three and five split in that order are 0, 3/64 and 12/64 against early, middle and late readers.
* At least 5/8 of endpoint mass rematches. Thus the probability contribution from partners following the wrong convention after a marker is at most (12/64)(8/5)/12000 = 1/40000. In a narrow population the conditional mark probability is at most 1/20000 including recording error.
* At the broad centre the rematching shares satisfy m+4l > 0.69. The same centred-score bound used for the earlier payoff, now with range four, allows a decrease of at most (4×8/5)(1/500+1/6000). This leaves at least 0.67. Including both errors, the conditional mark probability in a broad population is at least (27/64)(3×0.67/64−1/40000)−1/40000 > 0.013.

These bounds hold conditional on the focal reader's history before each trial. Three false marks in a narrow population have probability at most choose(1152,3)/20000³ by a union bound over triples. In a broad population couple each trial to a uniform draw conditional on its history. Its marks dominate independent Bernoulli draws at rate 0.013. The probability of fewer than three is at most the corresponding binomial tail. Both error bounds are below 1/12000, so the next epoch again satisfies the initial mass bound. This controls population fractions each epoch. It gives no permanent guarantee for a particular individual or a finite population.

The [horizon comparison](TRANSFER_HORIZON.md) tests whether a convention that readers copy remains individually profitable over time.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferWitness.lean) checks the inference, path counts, probability arithmetic, both integer tail inequalities and counter saturation. [Exact Python checks](../checks/verify_transfer_witness.py) verify the marker and path probabilities, centre margins, tail calculations and false-mark control. The conditional coupling and population induction are on paper. Run `python3 -B checks/verify_transfer_witness.py` at the root and `lake env lean Unification/Signalling/TransferWitness.lean` in lean/mathlib with imports built.

**Thesis.** A relationship can transmit a convention through the act of continuing. Recognising that act can sustain a familiar response with less evidence than the previous sufficient bound of 22 million trials for direct payoff estimation. Neither bound is a minimum. The observation channels and tasks differ. Copying a convention can also preserve it after a change in price has removed its advantage.
