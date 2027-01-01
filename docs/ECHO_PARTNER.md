# Does staying with one partner make a defence more durable?

The effect reverses. Longer runs of the same input help when fixed sources are rare and hurt when they are common in the schedules tested here. Much of the apparent benefit of keeping a single partner disappears when every population receives the same exposure time.

## Receiver and comparison

Use [the withdrawal test](ECHO_RENEW.md). Twelve interior registers begin with no copies of the defence. Each of three reads independently draws from the interior with probability 3/5 and otherwise queries an exterior partner. Of eight partners, k always return the defence and the rest redraw uniformly per query. Keep the vote with probability 4/5, otherwise redraw uniformly. Overwrite one random interior register per update. Remove every partner after 48 updates. Count success if the defence leads strictly at removal and through 36 more interior updates. The kernel and outcome are unchanged across conditions.

First choose a partner uniformly with replacement for each block. Only exterior queries within the block share that choice. All entries are exact finite probability calculations rounded to percentages.

| Fixed partners | New partner per read | Per vote | Every 12 votes | One partner throughout |
|---:|---:|---:|---:|---:|
| 1 | 6.15 | 6.34 | 8.23 | 10.34 |
| 4 | 29.39 | 28.24 | 29.92 | 33.31 |
| 7 | 57.50 | 56.12 | 55.43 | 56.28 |

With one partner throughout, a fraction k/8 of populations encounter only a fixed partner. The result is the corresponding mixture of the two extremes of the previous experiment. Individual populations experience very different histories.

## Equal time with each partner type

Cycle through eight partners with the fixed ones together. Stay b updates with each, starting at a uniformly random point in the entire cycle. Each history gets exactly 6k updates with a fixed partner. Each tick has the same marginal probability k/8 of such a partner. Actual exterior queries remain random. The schedule changes their temporal correlations.

| Fixed partners | b = 1 | b = 2 | b = 3 | b = 6 |
|---:|---:|---:|---:|---:|
| 1 | 6.161 | 6.177 | 6.204 | 6.360 |
| 4 | 28.090 | 28.144 | 28.232 | 28.613 |
| 7 | 56.225 | 56.212 | 56.190 | 56.089 |

At k = 4 the effect of longer runs is about half a percentage point. Even the longest balanced run falls short of independent partner choice per read. The ordering effect survives the control but is small.

## Why one vote changes

Given the current interior, let p be the defence probability on one anonymous read, and a,b,c,d the rival probabilities. Sharing one randomly chosen exterior partner for a vote shifts the five probabilities by (4h,−h,−h,−h,−h). Here h = u = (8−k)/100 for a fixed partner and h = −v = −k/100 otherwise. The shift averages to zero. Expanding the [vote probability](ECHO_RENEW.md) gives the change before common noise

    uv [24 − 60p − 80(u−v)].

At k = 4 this favours the defence for p below 0.4 and suppresses it above 0.4. The same source can aid recruitment early and impede reinforcement later. This one-step comparison assumes fresh partner choice each vote. Across longer blocks the partner and current interior become dependent.

[Lean](../lean/mathlib/Unification/Signalling/EchoPartner.lean) verifies the identities. The [exact calculation](../checks/verify_echo_partner.py) checks the one-vote difference on visited states, reuses the withdrawal recursion and checks both independent and single-partner limits. Run `python3 -B checks/verify_echo_partner.py` and, from lean/mathlib, `lake build Unification.Signalling.EchoPartner`.

## Biological thesis

[Hansen and O’Shea](https://pmc.ncbi.nlm.nih.gov/articles/PMC4039373/) studied how yeast promoters respond to temporal patterns of Msn2. A distinct question here is whether a response remains under local control after input removal. The model predicts a reason to compare clustered and dispersed exposure across several input strengths. It cannot distinguish a persistent partner from a replay of exactly the same signals. Reads and writes are matched, while partner search and storage costs remain unpriced.
