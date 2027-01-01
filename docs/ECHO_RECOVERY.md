# Does the timing of a shortage matter at fixed total supply?

Two scarce updates in five can leave opposite long-run memories. Repeating shortages over a longer interval exposes a limitation of the same model. It misses the intermediate peak seen in a yeast stress experiment.

## Same number of writes available, different fate

Start the [shared supply model](ECHO_SUPPLY.md) at activity m = 7/8, phase bias b = 1/2 and report reliability 0.9. Start with one scarce round, give g abundant rounds, impose the second scarcity, then pad to five rounds with abundance. Every site has eight available slots in total. Leave supply abundant thereafter.

| Gap g | Bias just after second shortage | Bias at round five | Limiting bias |
|---:|---:|---:|---:|
| 0 | 0.226061 | 0.223220 | 0 |
| 1 | 0.234516 | 0.233307 | 0 |
| 2 | 0.243796 | 0.243557 | 0 |
| 3 | 0.253544 | 0.253544 | 1/2 |

The first shortage takes activity below 20/27 and bias into (1/4,1/2). During recovery activity falls by the [recruitment drift](DEFENSIVE_ECHO.md), while bias rises by the [phase drift](ECHO_SPACING.md). The next request probability F increases with activity. The second shortage therefore multiplies a larger phase output by a larger surviving fraction 1−F/2 as g grows. Three abundant rounds are sufficient for every longer gap here. Equal available slots do not imply equal consumption.

## A biological check that the model misses

[Mitchell et al., Science (2015), figures 1–4](https://pmc.ncbi.nlm.nih.gov/articles/PMC4721531/) compared yeast growth under changing osmolarity. At matched integrated exposure, growth was slowest among the 1, 8 and 32 minute oscillations at 8 minutes. The wider scan also placed the strongest growth inhibition near 8 minutes. The reported nuclear Hog1 signal integral per unit time peaked at 16 minutes. The authors related the response to repeated activation of an adaptive pathway. Changing feedback improved growth under oscillation and impaired it under primed or gradually increasing input. Growth and nuclear localisation are different measurements. These reported maxima alone do not establish a statistically resolved difference between optimal periods.

As a qualitative test, alternate h scarce and h abundant updates for 64 rounds, starting scarce. All schedules include 32 scarce rounds. Use the same initial condition as above. The final biases at periods 2, 4, 8, 16, 32 and 64 are approximately 0.07261, 0.05008, 0.02892, 0.02752, 0.02751 and 0.02751. Outward-rounded rational intervals separate them in descending order. All fall below the recovery threshold. If one uses lower final bias as a proxy for greater damage, this version gives no intermediate maximum. It has no mechanism for a new stress edge to recruit activity again. The experiment measured neither our phase bias nor supply of write slots.

## A minimal timing alternative

Suppose each cycle has h opportunities to recover, then h opportunities to respond. Independent events occur with probability p per opportunity. A cycle needs at least one recovery event. Count one start on the first response event and one completion on the second. Clear the counters between cycles. This assumes independent trials and ignores carry-over. Put

    q = (1−p)^h,   v = hp(1−p)^(h−1),   w = 1−q−v.

The expected rates per tick are (1−q)²/(2h) for starts and (1−q)w/(2h) for completions. Doubling h changes the sign of the start-rate increment according to (1+q)²−2. For completions, the sign for 0 < p < 1 follows

    w[(1+q)²−2] + (1+q)v(v+w).

Thus a completion rate can still rise when the start rate has begun to fall. At p = 1/4 the rates on the same six-period grid peak at 8 and 16 ticks. On all integer half-lengths 1 through 64 they peak at periods 8 and 18. For p = 0.27 those dense-grid peaks are 8 and 16, and for p = 0.30 they are 8 and 14. On the coarse grid every hundredth from 0.21 through 0.35 gives the same 8 and 16 pair.

These parameters were explored after seeing the paper. No conversion between ticks and minutes was estimated. Assigning a cost to starting and a reporter to completion is a hypothesis. The simple model shows that two peak locations alone cannot identify a high-dimensional mechanism. An informative comparison would hold the present cycle fixed and vary the preceding cycles. This alternative predicts no dependence on earlier cycles once the current recovery interval begins.

## Reproduce

[Lean](../lean/mathlib/Unification/Signalling/EchoRecovery.lean) verifies the doubling identities, recovery comparison decomposition and specialised drift. The order and limit arguments are on paper. Run `lake build Unification.Signalling.EchoRecovery` in lean/mathlib. The [Python check](../checks/verify_echo_recovery.py) uses exact fractions for paired shocks and event rates. For the longer trains it rounds outwards to 30 decimal places after each update using monotonicity of both votes and the negative effect of activity on bias. Run `python3 -B checks/verify_echo_recovery.py` in the repository root.
