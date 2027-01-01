# When does a nearly interchangeable code become advantageous?

In the [noisy reader game](READER_NOISE.md), reporting either positive flag (OR) and reporting exactly one (XOR) preserve nearly the same advantage. Change which encounters give the pair a common observation and their ranking reverses. The individual flag probabilities stay exactly the same in each environment.

## A shared stream under competing demand

Use the [original pair](READER_OVERLAP.md) with private draws along a common path. In environment i let hᵢ be each reader's hit probability and bᵢ the chance both hit. Give k other readers independent histories conditional on that same present environment, independent also of the pair. Each requests the shared stream if its flag is raised. If nobody requests it, both focal readers receive one identical flag drawn with probability hᵢ. Otherwise they use their original flags.

The rule never looks up the environment label to decide whether the stream is free. A shared flag has the same marginal law as a private flag. The chance of a double hit becomes

    Bᵢ(k) = bᵢ + (hᵢ − bᵢ)(1 − hᵢ)^k.

Write d = h₁ − h₀ > 0 and H = B₁ − B₀. With active positive reporting, OR and XOR have contrasts 2d − H and 2d − 2H. The OR advantage in partner choice probability is dH/4. The candidate contrast stays d.

| Other readers | Higher accuracy of the two |
| ---: | --- |
| 0–90,059 | OR |
| 90,060–1,214,454 | XOR |
| 1,214,455 onward | OR |

These rankings hold the sender fixed. At zero competitors the two observations are identical and an active report offers no extra information. At intermediate demand, a shared observation is more often available in the lower-hit environment. Two hits together can then favour that environment, even though one reader's hit alone favours the other. With very many competitors the stream is almost always busy in both environments.

## How much can the old alternative buy?

At k = 180,000 the XOR advantage is about 2.09 × 10⁻¹³ in correct choice probability. One encounter under these conditions offsets the expected accuracy cost of using XOR instead of OR in 6,016 original private encounters, but not 6,017. Both rules pay the same message and listening prices. This comparison holds the sender and task fixed. It does not establish that a population will preserve both variants or exploit such small gains.

Use the [exchange game](READER_BARTER.md) at 40% mismatch with independent parcel types and half visibility. Active positive reporting and XOR are strict best responses to each other at 180,000 competitors. In the original private game the corresponding pair uses OR.

**Control.** Give both environments the same sharing probability, equal to the mean of their two idle probabilities. This preserves overall sharing under equally frequent environments. Now H is a convex combination of the original positive double-hit contrast and d, so OR wins for any common sharing probability. In the matched control OR is the best reply to active reporting, but the sender prefers silence against OR. The same number of shared observations need not sustain the same communication.

[Stimulus-dependent correlations and population codes](https://pubmed.ncbi.nlm.nih.gov/19635014/) analyses how correlations that vary with the stimulus affect population information. The present example concerns a supplied allocation rule and a binary decision. The counts are properties of this synthetic law.

## Why there are no further crossings

The forward drop H(k) − H(k+1) equals A − B, where A = h₁(h₁−b₁)(1−h₁)^k and B = h₀(h₀−b₀)(1−h₀)^k. Both are positive. At the next step A shrinks by a larger fraction. Once the drop is nonpositive, all later drops are negative. Thus H first decreases and then increases, allowing at most two sign crossings.

[Lean](../lean/mathlib/Unification/Signalling/ReaderCoincidence.lean) checks marginal preservation, the ranking identity, the step implication and the common-sharing control. The preceding argument iterates the step on paper. The [replay](../checks/verify_reader_coincidence.py) brackets both crossings with outward-rounded powers using integer arithmetic. It checks all unilateral alternatives at the corners of the two-rate uncertainty rectangle. The score differences are affine in those rates.

    (cd lean/mathlib && lake build Unification.Signalling.ReaderCoincidence)
    python3 -B checks/verify_reader_coincidence.py
