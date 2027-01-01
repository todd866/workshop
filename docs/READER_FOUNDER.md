# Can a favourable reader edit spread before it is lost?

The [temporary switching excursion](READER_EXCURSION.md) identifies profitable edits at stationarity. Two limits matter. With freshly cleared flags an edit can pay even at home. Under independent replacement its advantage can be so small that a founder's fixation probability remains close to neutral over the entire contest.

## A finite start changes the ranking

Compare the reader for 1111 with a variant that also recognises 0011. Both begin each encounter empty. The environment starts in its stationary equal mixture. The two streams are independent conditional on the same current law as in the [switching model](SWITCHING_READER.md). All partners use one of these two rules. Each row holds switching probability h and mean retention L fixed throughout an encounter. L is rounded down to a thousandth from the corresponding singleton optimum.

| Conditions | h | L | Transfers for which the edit scores higher, checked through 100,000 |
| --- | ---: | ---: | --- |
| Home | 0.01 | 20,911.233 | 1–9,311 |
| Excursion, original retention | 0.04 | 20,911.233 | 1–9,346 |
| Excursion, adjusted retention | 0.04 | 10,130.496 | 1–100,000 |

This is an exhaustive finite check. No extrapolation beyond the last transfer is needed. A fresh flag at the start of each trial differs from a flag carried through a change of environment.

For hit probabilities p,q under the two laws and retention r = 1−1/L, let x,y be the conditional probabilities that the flag is empty. Start at x = y = 1 and update simultaneously by

    x′ = (1−p)[1−r+r((1−h)x+hy)]
    y′ = (1−q)[1−r+r((1−h)y+hx)].

Each row has nonnegative weights summing to at most one on the previous coordinates. Rounding each new coordinate down in units of 10⁻²⁶ accumulates at most n units of one-sided error by transfer n. The contrast x−y then has at most n units of error either way. The [replay](../checks/verify_reader_founder.py) checks each comparison with a margin above 2n units.

## A population bound for every generation

In a population of N families draw N offspring independently in proportion to expected partner choice scores. Keep the two rules fixed, with no new mutations or arrivals. Fresh encounters may have different lengths and retention settings across generations. In each generation the encounter uses one switching rate between a positive lower bound h₀ and 1/2. The candidate pool uses the same two rules and can vary in composition. Assume independent histories conditional on the shared present.

Write D = x−y. Subtraction gives

    D′ = (q−p)[1−r+r((1−h)x+hy)] + (1−q)r(1−2h)D.

Both rules have 0 < q−p ≤ 0.0000004. Hence 0 ≤ D ≤ M = 0.0000004/(2h₀) by induction. Each expected score lies between 1/2 and 1/2+M²/4. For current variant frequency f, write z for its probability in one offspring draw, u and v for variant and resident scores, and H(f) = f(1−f). Then

    z−f = H(f)(u−v)/[fu+(1−f)v],
    |z−f| ≤ s H(f),    s = M²/2.

The next frequency has conditional mean z and conditional expected diversity (1−1/N)H(z) by the binomial variance formula. Since H(z) ≤ H(f)+|z−f|, mean diversity contracts by at most a factor a = (1−1/N)(1+s) when a < 1. Put K = s/(1−a). Expected frequency plus K times expected diversity cannot increase. With the minus sign it cannot decrease. The [finite survival argument](FINITE_SURVIVAL.md#waiting-indefinitely) gives eventual absorption. Passing to the limit bounds the fixation probability between f−KH(f) and f+KH(f) for starting frequency f.

For a single founder in a million families the neutral probability is 10⁻⁶. With h₀ = 0.01, even allowing repeated excursions, the relative difference from neutral is below 0.0201%. With h₀ = 0.04 it is below 0.0013%. These bounds concern eventual fixation of this one edit. They do not cover repeated introductions, additional mutations, or competition between groups.

[Lean](../lean/mathlib/Unification/Signalling/ReaderFounder.lean) checks the contrast and drift identities, the diversity inequality and the telescoping bounds. The expectation and absorption arguments are on paper. The replay checks the finite histories and numerical bounds using integer and rational arithmetic.

    (cd lean/mathlib && lake build Unification.Signalling.ReaderFounder)
    python3 -B checks/verify_reader_founder.py
