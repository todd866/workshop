# When is it worth keeping two rules?

A reader remembers one detail from its last encounter. Was the common stream idle? That bit tells it nothing about the current task label. It can still help the reader decide what two simultaneous positive flags mean.

## Same frequencies, different order

Use the [competing readers](READER_COINCIDENCE.md) with 60,000 or 180,000 other readers. Demand starts equally likely to be in either regime and stays in its previous regime with probability s. The task label is drawn independently and fairly each encounter. Apart from demand, encounters use fresh independent histories. The reader sees yesterday's idle indicator, never the demand count. It does not see today's idle indicator before choosing.

Keep the [exchange game](READER_BARTER.md) at 40% independent mismatch and half incidental visibility. The sender actively reports a positive. The receiver can select any of sixteen tables for each value of the remembered bit. Different tables incur a flat memory charge of 5 × 10⁻¹⁵ useful parcels per encounter. Listening costs 4 × 10⁻¹³ if either table needs the message. These are illustrative prices.

| Chance demand stays | After idle | After busy | Net gain over best fixed rule |
| ---: | --- | --- | ---: |
| 10% | XOR | OR | 1.0872 × 10⁻¹⁴ |
| 50% | OR | OR | 0 |
| 90% | OR | XOR | 4.9313 × 10⁻¹⁵ |

OR accepts either positive, including two. XOR accepts exactly one. In each row the best fixed table is OR. The winning pair differs from it on at most one entry. Checking all four sender tables confirms that paying to report a positive remains the sender's strict best reply in each row.

## Where the ranking changes

Let A and B be the signed advantages of OR over XOR in the two regimes, including their equal frequencies and the receiver's 0.6 share. Each equals the corresponding double-hit contrast times 3d/40, where d is the single-reader contrast. Write u and v for the respective probabilities of an idle stream averaged over task labels.

The contribution to the advantage from encounters after an idle stream is

    I(s) = [su + (1−s)v] A + [sv + (1−s)u] B.

The remaining contribution is A+B−I(s). Here A+B is positive and I increases with slope (u−v)(A−B). Switching from OR to XOR on just one branch pays when that branch's contribution is below minus the memory charge.

* Below a threshold between 0.303002 and 0.303003, switch after idle.
* Above a threshold between 0.807918 and 0.807919, switch after busy.
* Between thresholds keep OR. At either boundary the corresponding alternatives tie.

To see why other tables cannot improve these thresholds, consider an active sender. In each regime the signed differences of the four input probabilities in order 00, 01, 10, 11 are H−2d, d−H, d−H, H. Since H < d, the first three entries have the same strict signs in both regimes and after either cue. Only the last can switch. A receiver ignoring the sender can at best follow its own flag, since that marginal is unchanged and the cue is independent of the task label. Fixed OR already beats all such choices after listening costs, independently of s.

## What the comparison establishes

[Mitchell and colleagues](https://pubmed.ncbi.nlm.nih.gov/19536156/) studied microbial anticipation of environmental changes. Here the previous observation helps interpret a relationship between current inputs. The model supplies the memory and compares expected returns. It leaves open how the memory is acquired, whether the small gain survives population noise and what a physical implementation costs.

[Lean](../lean/mathlib/Unification/Signalling/ReaderRepertoire.lean) checks the slope, reversal and interpolation identities and monotonicity. The decision argument above is on paper. The [replay](../checks/verify_reader_repertoire.py) bounds the two contrasts and idle rates using outward-rounded powers. It checks the threshold inequalities and all 256 receiver alternatives at the three displayed settings at every corner of the four-dimensional uncertainty box. Payoff differences are affine in each uncertain coordinate separately.

    (cd lean/mathlib && lake build Unification.Signalling.ReaderRepertoire)
    python3 -B checks/verify_reader_repertoire.py
