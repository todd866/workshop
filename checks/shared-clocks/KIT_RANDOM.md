# When does competition favour a common clock under random contacts?

[Lean](KitRandom.lean) · [Exact checks](kit_random.py) · [Storage model](CLOCK_KIT.md)

Three sites have one slot per neighbour. Each completed pair of distinct
inputs produces two units of value and one local record. The next contact
is an independent uniform edge. After seeing it, pay c once to fill any
nonempty subset of the available slots at its ends, or skip for free.
Begin empty. No term in the objective rewards a shared record count.

| Cost | Optimal expected net per contact in the limit | Attaining policy |
|---|---:|---|
| 0 ≤ c < 25/29 | 4/3 − 62c/75 | Fill every available slot |
| c = 25/29 | 18/29 | Either policy |
| 25/29 < c < 2 | (6/11)(2−c) | Fill only pairs |
| c ≥ 2 | 0 | Skip |

The claim covers causal policies with private randomness and the full
past. Foresight is excluded. The repeating word in Clock Kit gives a
different answer even for some of these same prices.

## Why the record counts separate

Write xᵢ for outgoing minus incoming inventory at site i in clockwise
orientation. Its possible values are −1,0,1. A delivery on edge i at
the tail adds one to xᵢ and at the head subtracts one from xᵢ₊₁.
The record count Rᵢ is the minimum of the two cumulative input counts.

When only pairs enter, each shared edge count belongs to both endpoints'
sets {Rᵢ,Rᵢ+1}. Neighbours stay within one. All counts grow without bound
under the greedy pair rule because each minimum edge has room at both
ends and recurs almost surely.

Under unrestricted filling, any long run 0101… gives the middle site at
least k−1 records in 2k contacts. Each outer site completes at most one.
For each k the word recurs almost surely by independent disjoint trials.
Hence the record differences are unbounded in absolute value almost
surely, even though each site has the same mean long-run production.
The growth is visible in fluctuations too. Three times each site's count
plus its occupied slot count has conditional mean increment 2/3. For a
pair, the difference of these corrected counts is a martingale. Its
conditional increment variance is at least 2/3 except at the relative
state (−1,1) on their shared edge. There the shared contact, with
probability 1/3, empties both, restoring variance on the next trial.
Consequently its mean square grows by at least 2/9 per two contacts.

## Exact upper bound for arbitrary controllers

For accounting credit each accepted input immediately. Subtract the
final number of occupied slots (at most three) to recover completed
value. For a potential h on the 27 inventory states score each action by

    accepted inputs − cost paid + h(next) − h(current).

For each edge take the maximum over actions after observing that edge,
then average the three maxima. A constant result g gives an expected
upper bound Ng + h(start) − E h(end) in N contacts by telescoping.
Equality up to bounded inventory and endpoint terms suffices for the
long-run claim. Three prices certify the entire table.

* At zero use h = −(occupied slots)/3. Each available input adds either
  2/3 or 4/3 to the score according as it fills or completes. Each vertex
  contributes 4/3 summed over its two possible incident contacts. Thus
  the mean maximum is 4/3, and omitting an available input loses at least
  2/3 on that contact.
* At 25/29 use the following integer values of 29h. Rotate states
  cyclically or reverse their order and negate all entries together.

| Representative | 29h |
|---|---:|
| (−1,−1,−1) | −39 |
| (−1,−1,0) | −25 |
| (−1,−1,1) | −25 |
| (−1,0,0) | −12 |
| (−1,0,1) | −15 |
| (−1,1,0) | −21 |
| (0,0,0) | 0 |

  Filling all available slots maximises score at every edge. The three
  maximal scores sum to 54/29 in each state. When the coordinates sum
  to zero, filling only pairs also maximises each score. That subspace
  contains the empty start and is preserved by paired actions.
* At two use h=0. A single delivery loses one, a pair or skip scores zero.

Interpolate potentials and maxima linearly between consecutive prices.
Every action obeys the interpolated upper bound. The policies in the
table attain the relevant endpoint maxima on their reachable states,
so the interpolations are exact.

## A necessity statement, with its quantifier

Suppose a controller stays within a fixed expected cumulative deficit of
the optimum at every horizon. The sum of its expected losses from each
edge's maximal score is bounded, by the bounded potential and inventory.

Below 25/29 the loss per omitted available input is at least
(2/3)(1−29c/25). Almost surely only finitely many available inputs are
missed, so the long-run word argument still forces unbounded record skew.
Above 25/29 and below two each single delivery loses at least
(c−25/29)/(2−25/29). There can almost surely be only finitely many
singles. Hence record differences remain bounded by one plus their total
number. Positive limiting optimal yield is attainable by the pair rule.
The expected-deficit premise alone is about an ensemble. Matching just
the limiting average permits sparse exceptions and does not give this
finite-deviation conclusion. At equality both behaviours are optimal.

## Scope

The result selects a property of the records under a specified production
law. The edge process, slot capacities, symmetric charges and complementary
inputs are premises. Contact index counts opportunities, not seconds. A
shared count does not determine a unique causal order among individual
events or produce an arrow without the supply and consumption boundary.

Lean checks the critical potential, maximisers and average, the local
fluctuation identities and both interpolation formulas. The telescoping
and probability arguments are analytical. Run python3 -B kit_random.py
for 675 exact edge/action checks across all three prices and 540 runs
from all initial inventories. No sampled simulation sets the threshold.
