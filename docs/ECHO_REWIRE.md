# Does selection build the loop when contacts can move?

Starting with stars alone, selection increases the frequency of triangles above the neutral fraction whenever the two triangle classes differ in accuracy and duplicate links are forbidden. Allowing duplicate links changes the answer. In the tested low-rewiring regime three copies of one comparison form a majority.

## Local moves

Keep four oscillators and three labelled contacts. Each contact compares the phase signs of two different oscillators with an inherited polarity and controls one pair of readers as in the [local phase loop](ECHO_LOOP.md). Each lineage gets a fresh trial. Expected offspring are proportional to accuracy. With probability r per offspring, choose one contact uniformly, keep one end at random and move the other to one of the two unused endpoints of that contact with equal probability. Redraw the moved polarity fairly. In the simple graph model reject a duplicate edge and keep the original polarity. In the unrestricted model accept it. Neither rule tests for cycles. There is no additional mutation.

## When duplicate contacts are excluded

The 960 labelled signed configurations comprise 192 stars, 576 paths and 96 triangles of each polarity class. Each forest yields three independent switches by successively removing leaves. Its accuracy is M, the average of the two triangle scores M+d and M−d.

| Starting shape | Star | Path | Even triangle | Odd triangle |
|---|---:|---:|---:|---:|
| Star | 1/2 | 1/2 | 0 | 0 |
| Path | 1/6 | 2/3 | 1/12 | 1/12 |
| Even triangle | 0 | 1/2 | 1/2 | 0 |
| Odd triangle | 0 | 1/2 | 0 | 1/2 |

Entries condition on making a proposal. The neutral stationary triangle fraction is 1/5 by symmetry. For 0 < r ≤ 1 and positive scores the four-class reproduction matrix is irreducible with positive diagonal. Normalised expected counts converge to the positive Perron vector from any nonempty start.

Write S,P,T for stationary star, path and total triangle fractions, D for even minus odd, g for mean accuracy, a = 1−r/2 and F = rMP/6. Then

    g = M+dD
    gT = a(MT+dD)+F
    gD = a(MD+dT).

Eliminating gives (g−aM)(T²−D²) = FT. Both triangle classes are present, so g > aM. Consequently (g−aM)(g−M) = ad²T implies g > M when d ≠ 0. Combining star and triangle balance gives

    6(g−M)(4−2r−4T+S) = 3rM(5T−1).

If T ≤ 1/5 the left side is positive and the right side nonpositive. Thus T > 1/5 regardless of which triangle class wins. This says nothing about a majority.

## What wins when links can repeat?

Keep the same moves and allow all 1,728 configurations. Three contacts on the same edge with the same polarity now switch together. Half the trials have three shared sources and half have none. Every architecture still shares 1.5 sources on average.

For the midpoint reader at 44 observations per member, accuracies with zero, one, two and three shared sources are 0.919527, 0.887549, 0.861171 and 0.839122. Both middle values lie below the line joining the extremes. Averaging this linear upper bound at the common mean proves that switching all three together maximises accuracy. The exact check also verifies this inequality for the reader discarding remainders. A hypothetical always-independent source arrangement scores higher but lies outside these fair comparisons.

For the midpoint reader the best class scores H = 0.879325 and the next best scores L = 0.876842 (rounded). If p is the stationary share of the best class, unchanged offspring give gp ≥ (1−r)Hp. Also g ≤ Hp+L(1−p). Thus p ≥ 1−rH/(H−L). At r = 0.001 this exceeds 64.57%. Only 12 of the 1,728 neutral configurations belong to this class. All shapes communicate by moving labelled endpoints one at a time, and unchanged offspring ensure aperiodicity at the tested rates.

## Numerical stationary shares from stars alone

| Reader at 44 observations | Proposal rate | Triangles, simple | Triangles, unrestricted | Three identical contacts, unrestricted |
|---|---:|---:|---:|---:|
| Discard | 0.1% | 20.82% | 0.85% | 72.17% |
| Midpoint | 0.1% | 21.86% | 1.13% | 67.88% |

At 1% rewiring the midpoint triangle share in the simple model falls to 20.018%. In the unrestricted model paths are the largest class at that rate. These are expected proportions in a linear reproduction model. Finite demographic drift and limits on how many readers a source can supply are absent.

**Thesis.** A hidden relationship can spread when the wiring is allowed to change. Whether it survives competition with simpler alternatives depends on the physical restrictions on sharing. A reason for distinct contacts remains to be derived.

## Checks

[Lean](../lean/mathlib/Unification/Signalling/EchoRewire.lean) checks the stationary eliminations, enrichment identity and inequality, and the sufficient majority condition. Enumeration and the Perron argument are separate. Run `lake build Unification.Signalling.EchoRewire` from `lean/mathlib`.

The [calculation](../checks/verify_echo_rewire.py) enumerates every signed configuration, phase assignment and move, verifies equal class transitions, neutral balance and exact accuracy inequalities, then iterates the class matrices in floating point until successive coordinates differ by less than 10⁻¹⁴. That stopping rule is not a certified error bound. Run `python3 -B checks/verify_echo_rewire.py` from the repository root.
