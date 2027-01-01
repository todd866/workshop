# Who keeps a shared receiver running?

A family can benefit from knowing that two contacts draw on the same resource. Yet no family in this example would maintain the detector alone. Sharing the standby bill makes it possible. With 32 families per source, nine alarm deliveries per round suffice at every pool size above one. Eight fail at 99 sources.

## A subscription decision

Use the [recognition model](TRANSFER_RECOGNITION.md) with k ≥ 2 equally likely sources held fixed for one round. Each family has one recruitment budget and two independent probes. Opening a fresh source costs 1/8 of the remaining budget. The receiver detects half the duplicate pairs and gives no false alarms. A delivered alarm costs the recipient 5% of its remaining budget. A missed or dropped alert looks like silence. Only subscribers get a result. Decisions precede the draws and families maximise immediate expected recruitment. New sources become available after the round.

Standby costs a quarter of one budget, split equally across n subscribers. Without a receiver, declining to open is optimal. With one, open only on an alarm. In units scaled by 512k after removing a common class factor, a true alarm changes the duplicate contribution from 384 to 420 × 0.95 = 399. Hence with unlimited delivery the total advantage is

    n × [15/2 × (1−1/(4n)) − (480k−96)/(4n)] = (15/2)(n−16k+59/20).

The first profitable integer cohort has 16k−2 members. At k = 8 it takes 126 subscribers. A lone subscriber loses. With enough families, both universal subscription and universal abstention resist unilateral departures. Sharing explains how a receiver can persist while leaving its initial formation open.

## What has to scale?

Take n = 32k subscribers. Between families the probes and detection trials are independent. The number X of requests has binomial law with success probability 1/(2k), mean 16 and variance at most 16. Serve up to M requests uniformly among those received. By symmetry the expected count m = E[min(X,M)] gives each family delivery probability m/n, hence conditional detection m/32. The total advantage becomes

    (15k−15/128)m − 120k + 24.

Seven slots always lose. For nine slots the pointwise inequality

    28 min(x,9) ≥ 252 − (x−16)²

follows from the squares of x−2 and x−16 on the two branches. Averaging gives m ≥ 59/7, enough for strictly positive advantage. The exact binomial sum for eight slots gives a loss at k = 99. Since fewer slots cannot increase m, nine is the smallest fixed capacity that works for every k ≥ 2 in this design.

The receiver still screens 32k pairs. Even with unlimited delivery, adding a fixed positive fee per pair to the subscription fraction eventually costs more than the gross gain of 15/2 per family in scaled units. Only delivery capacity stays bounded. The calculation assumes free screening beyond standby and excludes incentives from future rounds.

The [exchange intermediary](TRANSFER_HUB.md) can advance the first standby bill and post a price before families decide.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferStandby.lean) checks the funding identity, clipping inequality, moment implication and aggregate payoff bounds over rationals. The probability and incentive arguments above are on paper. The [exact check](../checks/verify_transfer_standby.py) uses the payoff table and binomial lower tail for k = 2 through 128. Eight slots pay through 98 and fail from 99 through 128 in that sweep.

Run from the repository root with the recognition dependency built.

    python3 -B checks/verify_transfer_standby.py
    cd lean/mathlib
    lake env lean Unification/Signalling/TransferStandby.lean

**Thesis.** A resource transfer can tell a recipient something about its dependence on others. Two transfers can look equally generous yet leave the recipient exposed to a single failure. An incentive to pay for that distinction can arise before anyone has an incentive to send a deliberate message. The numbers describe a model and give no historical ordering of biological senses.
