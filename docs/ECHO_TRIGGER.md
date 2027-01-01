# Can the first sample decide when to spend the next two?

Yes, if the receiver retains a reference. In the twelve-unit [maintenance model](ECHO_SCHEDULE.md), a receiver that waits for the first mismatch beats a controller that knows all population counts but must commit before sampling. The timing of the decision changes which information is useful.

## A vote on demand

After withdrawal, keep the reference label separate from the twelve changing units. Take 36 updates. Each starts by reading one uniformly sampled unit. If it matches the reference, copy it. On the first mismatch use two more independent reads. If these agree, write their label, otherwise write the first. Once this vote is spent, copy for all remaining updates. If still unused at the last update, vote unconditionally. Each write is independently replaced by a uniform label with probability 1/5 and overwrites a uniformly sampled unit.

This uses 38 population reads and 36 writes on every complete path. A continuous-lead failure can be scored immediately even though the schedule can continue. The receiver performs up to 35 binary comparisons, retains the reference and tracks whether it spent the vote. The bit at each comparison concerns the current sample. There is no population count.

## What changes at equal read count?

Success probabilities in percent follow for the two starts already singled out in the [previous comparison](ECHO_SCHEDULE.md). Continuous success means the reference leads strictly throughout. Recovery requires a strict lead only at the end.

| Decision rule | Continuous, (11,1,0,0,0) | Recovery, (6,5,1,0,0) |
|---|---:|---:|
| Best fixed vote | 64.32839 | 40.34250 |
| Counts before drawing | 64.52442 | 40.62629 |
| First mismatch | 69.62113 | 41.88271 |
| Counts and sample match before deciding | 69.62127 | 42.47758 |
| Best fixed pair of votes, 40 reads | 65.17001 | 40.54621 |

For both objectives the first mismatch beats both the optimal pre-draw controller and all 630 fixed pairs in **all 37** initially leading count patterns up to rival permutation. With equal access to the match bit, an optimising controller that also sees counts strictly improves on the simple rule in every pattern. The comparison does not establish optimality of the trigger.

With independent 10% comparison errors, the trigger still beats the pre-draw controller in all 37 patterns for both objectives. At 50% errors it beats no fixed optimum. In that limit the decision is a random schedule independent of the labels.

## Mechanism and limits

Let p be the reference fraction and s the sum of squared rival fractions. Before the final redraw noise and away from the deadline, ordinary voting rescues a mismatch with joint probability (1−p)p² and spoils a match with joint probability ps. Triggering only on mismatch keeps the rescue and removes the spoilage. With comparison error e, the probability of proposing the reference is

    p + (1−e)(1−p)p² − eps.

The last term means e times p times s. Future opportunities matter because a rescue attempt spends the only vote. The one-step algebra alone does not prove the horizon result.

A receiver invariant under shifting all five labels cannot make a nonconstant decision from a lone phase. Comparing a phase with a stored reference survives a common shift. This distinction matters biologically. The original defenders are absent, but the receiver has been given a durable record of which response to protect. This experiment addresses maintenance conditional on that record. It leaves acquisition and maintenance of the record itself open.

[Biochemical sensing work](https://pubmed.ncbi.nlm.nih.gov/25554909/) motivates separating signalling noise from physical expenditure. Reusing a read saves a population query. Neither the energy of the comparator nor its error rate follows from this count. A response can persist even when its value to the organism has changed.

## Reproduction

[Lean](../lean/mathlib/Unification/Signalling/EchoTrigger.lean) verifies phase symmetry and the one-step identities. The [exact calculation](../checks/verify_echo_trigger.py) splits each transition by whether the first read matched and checks that adding the branches recovers the earlier kernel. It compares the maximum of two sums before sampling with the sum of two maxima after seeing the bit. It uses integer path weights, preserves the first read in the vote and enumerates both fixed schedules and all starting mixtures described above.

Run `python3 -B checks/verify_echo_trigger.py` and, from lean/mathlib, `lake build Unification.Signalling.EchoTrigger`.
