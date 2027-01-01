# Can a local record tell the boundary when to close?

A reader has paid for a second gate slot. The transfer flag is blank. That same reader writes zero. In the [four-type population](ECHO_LINKAGE.md), those three facts certify that someone both pays and uses selective memory. Four independent observations of two exchanges each suffice to certify a gain over every fixed balanced schedule tested in the [boundary model](ECHO_BOUNDARY.md).

## Why the records must stay paired

The copier writes one after a blank. The selective reader instead keeps the phase, which can be zero. Both write zero on a set flag. A payment alone could come from a copier. A revealing write alone could come from a nonpayer.

Imagine two readers facing a blank with phase zero. One pays and one resets selectively. If the payer is the selective reader, the combination exists. If the payer copies and the nonpayer resets selectively, it does not. Either way there is one payment and one write of each value. A local report can preserve the association before the boundary combines reports.

[Lean](../lean/mathlib/Unification/Signalling/EchoWitness.lean) proves that every sound single-record test on payment, flag and written bit can only report on this event. A feasible paid history without a report has exactly the output sequence of a copier on those flags. This result concerns certainty within the four types. It does not exclude probabilistic inference from other observations or errors if new rules enter the population.

## How many observations pay?

Before choosing the next batch, run n independent two-exchange trials for each of the 100 current readers. Each trial begins from the resident write and relocation law of the gate game. A paying reader always has a wide gate. Its two exchanges share state. Only the trials restart independently. These diagnostic trials do not alter reproduction or deplete resources. Charge for them separately below.

The [exact calculation](../checks/verify_echo_witness.py) propagates only paths with no revealing write so far. A paying selective reader escapes detection in one trial with probability

    m = 27852993781 / 68719476736.

Each reader reports once if any trial reveals the event. An ideal boundary admits two on any report and six otherwise. No combined reader means no report. If at least one exists, observing any specified one already gives sensitivity at least 1−mⁿ. This needs no independence between readers. The lower comparison in the earlier potential argument uses only this minimum because the adjustment for restricting entry when present has positive lower bound.

| Trials per reader | Minimum sensitivity | Lower bound on carrier-generations per 1,000 generations |
|---:|---:|---:|
| 1 | 59.47% | 2.558 |
| 3 | 93.34% | 4.075 |
| 4 | 97.30% | 4.378 |
| 5 | 98.91% | 4.514 |
| 6 | 99.56% | 4.572 |

The best fixed balanced schedule has an upper bound of 4.288. The comparison is in expectation over the first T generations for every T ≥ 20,000. Three trials leave the comparison unresolved by this bound. With six, even a further independent 3% chance of losing each positive report retains a certified advantage before costs.

## Price the detector

Value one combined reader present for one generation at one unit. Each generation incurs 100n trial charges. Divide the certified abundance gain over the fixed upper bound by 100n. Six trials maximise this conservative break-even price, about 4.75 × 10⁻⁷ units per trial. The checker compares one through six directly. Even substituting perfect detection into the same lower-bound formula cannot make seven or more trials beat six on this criterion.

This is a performance budget. It does not measure heat or biological fitness. The sensors must have access to their own payment and written bit, and the boundary must receive the logical OR of reports. Extra costs of maintaining detectors and collecting reports would have to fit inside the surplus. The evolution of that machinery remains open.

Run `python3 -B checks/verify_echo_witness.py` from the root and `lake build Unification.Signalling.EchoWitness` in `lean/mathlib`.

The [report window](ECHO_REPORT_WINDOW.md) uses one encounter per generation and keeps earlier evidence.

**Thesis.** A resource transaction can supply the evidence that controls later access. The useful distinction is who did both things, which can disappear when the separate counts are pooled.
