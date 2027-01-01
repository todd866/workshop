# Can contributors pay for their own attachment?

In this example, yes, but the attachment that helps contributors enter does not protect them against an unattached noncontributor. The two types encounter different partners because they separate at different rates.

## Charge each founder family for cohesion

Keep the [sibling model](SIBLING_DISPERSAL.md) with independent repair histories and reproductive gain 1/8000. Each contributing sibling pays a fixed price per tether, even after a missed capture. This is an additional cost to the parent, separate from the surplus it transfers. Noncontributors build no tethers. The inherited number n is supplied. Each tether fails independently with probability f. A surviving tether keeps siblings together. If all fail, independent fair movement choices separate them with probability one half. Thus the separation probabilities are

    contributors       a = f^n / 2
    noncontributors    b = 1/2.

Rematch separated individuals uniformly within each parity class. If the contributor fraction in a class is p, the contributor fraction among separated individuals is

    q = pa / [pa+(1−p)b].

A contributor receives a gift with probability 1−a+aq. A noncontributor receives one with probability bq. The population-weighted sum is p, so the rule conserves transferred resources. Treating q as p would erase the dependence on who pays for attachment.

## When can a rare contributor spread?

Use the [previous matrices](SHARING_ENTRY.md). P is pooled reproduction without attachment costs, S individual reproduction and T the part of P funded by transfers. Let D be the charge for one tether in offspring units, distributed across offspring parity according to the same transition probabilities as the base contribution.

As p approaches zero, q approaches zero. The contributor matrix tends to P−aT−nD against S. An additional tether changes each entry by a(1−f)T−D. Once every entry decreases, all further tethers decrease growth as well. This allows a finite search over feasible counts without picking an arbitrary upper limit.

For f = 1/2 the exact comparisons give these inclusive ranges. The best count maximises growth when rare among the candidate contributor types. It need not beat the resident.

| Cost per sibling per tether | Best count | Counts that invade, original law | Counts that invade, adjusted law |
| ---: | ---: | ---: | ---: |
| 0.000001 | 26 | 22–58 | 21–66 |
| 0.0000025 | 25 | None | 24–25 |
| 0.00001 | 23 | None | None |

The two [failure laws](ROUTE_DIVERSITY.md) agree on every triple of potential message deliveries. At the middle price the four-way change alone makes a small range of attachment counts viable. None of these examples supplies a sequence of favourable single-tether changes starting from zero. The rates and prices are illustrative.

## Why the reverse invasion still works

For any finite n here, a is positive. As p approaches one, q also approaches one. An unattached rare noncontributor therefore receives a gift with probability approaching one half, however small a is. Its matrix S+T/2 beats even the uncharged P in both examples. Charging contributors for tethers only strengthens that result.

This is a large-population limit. At 25 tethers the separated pool is already half noncontributors when their population fraction within the class is only 1/(2^25+1). A small population may have no separated contributors available. With perfect cohesion (a = 0) the limiting argument fails. Mutual invasion alone does not determine the long-run mixture.

## Verification and biological use

[Lean](../lean/mathlib/Unification/Signalling/AttachmentEntry.lean) checks the per-tether increment, conservation under rematching, endpoint balance and the half-pool identity. The limiting argument is analytic. The [exact replay](../checks/verify_attachment_entry.py) compares growth by integer arithmetic with independent rational separators, checks the decreasing tail and finds the intervals above. Only counts with positive offspring multipliers are meaningful.

    (cd lean/mathlib && lake build Unification.Signalling.AttachmentEntry)
    python3 -B checks/verify_attachment_entry.py

A biological comparison should measure which lineages detach and who encounters them afterwards. The composition of the dispersed population can differ sharply from the population attached to a surface. Sampling only one of them can give a misleading estimate of access to shared resources.
