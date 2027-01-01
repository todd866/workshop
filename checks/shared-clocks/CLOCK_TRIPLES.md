# Can rare alignments support the same clock throughout a population?

[Lean](ClockTriples.lean) · [Exact checks](clock_triples.py) · Output · [Earlier seed model](CLOCK_SEED.md) · [First occurrence](CLOCK_TRANSFER.md)

[Delayed readout and the missing pulse](CLOCK_NOTCH.md) tests a stronger requirement. A constantly active output loses timing information. A six-site energy term can instead isolate a single recurring gap in this model.

**An infinite supply of local opportunities leaves the global outcome undecided.** In two populations, every participant gets one opportunity per cycle. The complete joint history of any specified pair has the same law in both populations. Change one relation among triples and the same cooperation rule goes from allowing every site to join to leaving almost every site out in probability, in the rare-seed limit.

This is a result about eligibility for a common convention. The microscopic phase shifts are reversible. Eligibility is defined by finite chains of support, without assigning a duration to a chain. The model supplies the network, the local rule and the phase alphabet. It does not derive a first clock, a frequency, a geometry or a thermodynamic preference.

## 1. What it means to spread without a global start signal

Take a countably infinite rooted tree. Every site can draw support from three children. Fix a candidate phase label a modulo P. A site with that offset is a seed for a. Other sites can join if enough of their children can join. The threshold is one with probability r and two otherwise, independently assigned at each site once and held fixed.

Use the **least closure**. A finite tree of supporting inputs ending in seeds is required. A circular or infinitely deferred promise of support never suffices. Depth counts layers of justification. An implementation using positive local delays would also need enough time for the signals to arrive.

There are two readings of the model.

* In a static configuration, test all possible a. The rule is invariant under a common relabelling of cyclic phase. No origin or elapsed duration is needed.
* On a sequence of unregistered changes, shift every offset by one and hold the chosen label fixed. Subtracting one is the inverse. Every site qualifies directly once in each period. This reading assumes a common ordered update. Repetition adds no new configurations after a period.

Each closure is computed afresh from its own seeds. Accumulating all seeds across configurations would instead make every site a seed within one period. This distinction matters for a proposed pre-existing substrate. A blank register that can retain a hit and one that immediately lets it go obey different laws.

## 2. Identical histories in pairs

Let L ≥ 3 be odd, P = L² and p = 1/P. At each sibling triple choose X,Y independently uniform modulo P, and put

    Z = 2Y − X + d    (mod P).

Use independent choices across families and an independent uniform root. Compare d=0 with d=1. Every pair of offsets is uniform on the product. Given Y,Z we recover X. Given X,Z we recover Y because 2 is invertible modulo P. The complete phase history is a function of the original offset, so the law of any pair of such histories agrees between the two populations. This statement concerns the input histories. The recruited outputs differ.

Adding the same shift to all three offsets preserves d, so both ensembles are stationary. At any a, two specified siblings are seeds with probability p². All three are seeds with probability

    t = p²   for d=0,
    t = 0    for d=1.

Given X=Y=a, the third site is either exactly at a or one slot away. With two inputs sufficient, a third simultaneous seed can be redundant. In fact the probability of at least two direct seeds is 3p²−2t. The arrangement with fewer triple coincidences supplies more distinct opportunities for cooperation.

## 3. The exact boundary

Write qₙ for the probability of failing to join using depth at most n, so q₀=1−p. Since a seed never fails, the conditional failure probability for a nonseed is qₙ/(1−p). Descendant data below the three children are independent of their joint seed marks and of one another. Two specified child failures have probability qₙ². The probability of three is

    B [qₙ/(1−p)]³,      B = 1−3p+3p²−t.

A one-input site fails if all three children fail. A two-input site fails if at least two fail. Multiplying by the probability the site itself is unseeded gives

    qₙ₊₁ = (1−p) [3(1−r)qₙ² − (2−3r) B (qₙ/(1−p))³].

This is a directed variant of bootstrap percolation. For the independent background and the regular-tree fixed-point method see [Balogh, Peres and Pete](https://arxiv.org/abs/math/0311125). The comparison here varies sibling dependence while fixing every individual and pair law.

Choose s = 1/L = √p and set

    r = (1−3s)/(3(1−s)),     uₙ = (1+s)qₙ,     c = (p³−t)/(1−p)³.

This deliberately puts independent siblings at the transition. Substitution gives

    uₙ₊₁ = 2uₙ² − (1+c)uₙ³,
    uₙ − (1+c)uₙ₊₁ = uₙ[(1+c)uₙ−1]².

**If t < p³**, each step reduces u by a factor at most 1/(1+c). Failure probabilities tend to zero. Every site has a finite proof almost surely, simultaneously for every candidate label, by countability. The proof depths need not have a common finite bound.

**If t ≥ p³**, u₀=(1+s)(1−s²) ≥ 1. On 1 ≤ u ≤ 4/3, the next value is at least 1 because 2u²−u³−1=(u−1)(1+u−u²) ≥ 0. Thus qₙ ≥ 1/(1+s). Failure events are nested, so their limiting probability q exists and satisfies the recurrence. For d=0 we have c=−p²/(1−p)². The positive fixed point with u≥1 solves u−1=pu/(1−p). Hence

    q = (1−s)/(1−2s²) = L(L−1)/(L²−2).

For any label there are infinitely many independent opportunities for failure on disjoint subtrees. For example, choose the vertices reached by a run of first children followed by a second child, with distinct run lengths. Their parents are distinct and the underlying family variables used in their subtrees are disjoint, including the variables determining their own marks. Thus the probability that *every* site joins is zero. Taking the union over P labels leaves it zero. No amount of cycling through these configurations fixes that failure.

| Period | One-input fraction | Failure probability at a given site, aligned triples | Shifted triples |
|---:|---:|---:|---:|
| 9 | 0 | 6/7 | 0 |
| 25 | 1/6 | 20/23 | 0 |
| 121 | 4/15 | 110/119 | 0 |
| 961 | 14/45 | 930/959 | 0 |

The rare limit varies r with p. Holding every site at two inputs as p tends to zero would lose complete recruitment in both ensembles. For each fixed L the two outcomes persist on a small interval of rules. At the displayed r the discriminant of the nonzero fixed-point equation has opposite strict signs. The larger positive fixed point in the aligned case lies strictly below the initial 1−p. Both properties persist by continuity, with a one-sided interval when r=0. The update is increasing on the physical interval by coupling the child successes with common uniform random variables. The iteration therefore cannot cross below the larger fixed point.

## 4. A finite width control and a reversible use

With no one-input sites, allow a window of m consecutive offsets in a period 9m, for odd m. The seed density is now fixed at 1/9. Set the window to 0 through m−1 by translation. For d=3m no three offsets fit. For d=0 the outer offsets must have the same parity, with the middle one their arithmetic mean. Thus t=(m²+1)/(2(9m)²). These cases again lie on opposite sides of p³. The interval of opportunity may itself encompass many phase positions.

Eligibility can enable an actual reversible copy. For a selected founder, direct the edges of a finite eligible connected region away from it. Add the parent's phase bit modulo two to each prepared zero target. Reversing the order of these same gates restores all targets. Every finite path in the fully eligible case admits such a transfer. A coordinated frequency, fresh targets, a way to choose one founder among many and a persistent physical implementation of the eligibility rule all require additional input. No single gate writes an infinite population. No claim of a first event in a stationary two-sided history follows. The [competition model](CLOCK_ORIGIN.md) explains why founders and conventions have different limits.

## 5. Verification

Lean checks 25 algebraic and scalar results, including the recurrence rescaling, the contraction, the lower barrier and the aligned limit conditional on the fixed-point equation. The probability construction, countable intersections and passage from nested events to the fixed point are analytical. The standard-library Python check enumerates all 2,348,774 free offset pairs across 22 ensembles. It checks the inverse maps, stationarity and triple probabilities, and compares direct enumeration with the rescaled recurrence at 374 rational settings. Printed limits are rounded evaluations of the formulas.
