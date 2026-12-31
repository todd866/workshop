# When does a more expensive reader gain ground?

A population can [afford a reader](READER_START.md) and still do better without it. The decisive question here is whether the reader lets its users earn supply from opportunities the incumbent leaves alone.

## The same contest for both types

Each individual meets one random opponent. If both claim the same opportunity, each keeps half its usual incremental receipts. Otherwise each keeps the full amount. Each pays its own costs. There is no prize for complexity. The model takes overlap probabilities as inputs and assumes the population pools earnings within each type.

The simpler activity earns 6 and costs 4 before competition. The timing reader uses [four thermal contacts](IMPERFECT_RESET.md) with one slip in 22. Once its residual error has settled at 153/14276 it earns 19050/3569 and retains 375/14276 after expenses. At overlap probability h each type loses h/2 times its receipts.

If both face the same overlap, **the simpler activity always wins**. Suppose instead that two users of the same type overlap with probability c, and unlike types never overlap. A rare mature reader beats the established population exactly when

    c > 28177/42828 ≈ 65.79%.

At c = 2/3 the incumbent breaks even. Allowing cross-type overlap z, the reader then gains when rare only if z < 125/12700, just under 1%. The reader needs access to a substantially different opportunity. This example does not derive that access from its internal structure.

## What happens as readers spread?

Keep c = 2/3 and z = 0. At reader fraction p, the reader meets competition with probability 2p/3 and the incumbent with probability 2(1−p)/3. The difference in their net returns is

    D(p) = (13488/3569)(125/17984 − p).

Under the assumed frequency update p′ = p + p(1−p)D(p)/4, the signed distance from the interior equilibrium is multiplied by 1 − (3372/3569)p(1−p). This lies strictly between zero and one for every interior mixture. The sequence therefore moves monotonically towards the equilibrium without crossing it. By continuity its limit must be fixed, and neither endpoint is reachable as a limit from that direction. The reader settles at **about 0.695%**. An absent type remains absent. This update compares mature populations and omits demographic noise and the cost of new entrants.

## How long must a founder survive?

Separately, hold the entrant rare, with no cross-type overlap. Start after the earlier activity has supplied 10.8 units, before competition begins. Pay one unit for construction and the heat of preparing a fair bit. The first message loses resources. Each subsequent round with initial error x and final error x′ contributes

    375/14276 − (1485/83)(x−x′).

The error terms telescope. The entrant can pay every bill, yet its cumulative return first exceeds the break-even incumbent on message **180**. A short experiment could therefore rank the two types differently from an assay of established readers. This comparison holds frequency fixed throughout startup. The two calculations leave open whether a growing population continually paying for new readers can sustain the same share.

[Lean](../lean/mathlib/Unification/Signalling/ReaderCompetition.lean) checks the payoff comparisons, the distance identity and factor bounds, the transient identity and entry financing. The limit argument above is analytic. The [exact replay](../checks/verify_reader_competition.py) checks the first crossing, the overlap boundary and 1,002 frequencies.

    (cd lean/mathlib && lake build Unification.Signalling.ReaderCompetition)
    python3 -B checks/verify_reader_competition.py
