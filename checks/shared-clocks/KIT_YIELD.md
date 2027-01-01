# Can a shared clock pay for recruiting its next neighbour?

[Lean lemmas](KitYield.lean) · [Exact calculations](kit_yield.py) · [How a stalled triangle joins](KIT_GRAFT.md)

The earlier model supplied each new link with a fixed number of offers.
Here each link has to pay for every offer from the work it collects
during its own admission trial. Failed offers cost the full price.

**In this model a local choice determines whether recruitment can continue
to arbitrary depth.** A new oscillator copies the turning sense of a
randomly chosen endpoint with probability h. Otherwise it picks a fair
sign. At an offer price of 11/9 the critical copying probability satisfies

    0.57542803768 < h* < 0.57542803770.

At or below h* the probability of reaching depth n tends to zero.
Above h* it has a positive limit from every funded offer type.
Existing groups can keep operating after they stop recruiting.
This is a threshold for the specified population and price.

For any given proposed wiring, all values of h give the same power
distribution for **every single transfer and every consecutive pair
of transfers** during the trial. The expected work entering each
account is unchanged. What changes is the distribution of accumulated
work across whole payment thresholds.

## What does the third exchange change?

Suppose two endpoints fire alternately and their link is used twelve
times. Each use delivers either 1 or 1/4 unit to the accessible output.
With random initial angles there are three equally likely offsets.

| Turning senses | Work in the three cases | Whole offers at 11/9 |
|---|---|---|
| Same | 7.5, 7.5, 3 | 6, 6, 2 |
| Opposite | 6, 6, 6 | 4, 4, 4 |

Both means are six units. The mean number of affordable offers changes
from four to 14/3. The unused energy stays in each account. This example
occurs on edge 12 for the proposed words LR, RL, RL.

A high reading followed by a low reading can return to high on the
third reading if the two moves cancel in relative phase. When the
relative angle advances in one sense at each move, the high reading
cannot return that soon. A pair of readings two moves apart can also
see the distinction. We do not claim equality at arbitrary lags.

## Where does the work come from?

Use the [triangle trial and joining rule](KIT_GRAFT.md). The ordered
edges are 01, 12 and 20. A site fires when both incident switches point
to it, then advances those switches. The offered link supplies a copy
of 01 to replace a stalled triangle's old word. Each trial draws its
stalled triple independently and uniformly from the 128 triples that
initially have no move. The old word is retained. A trial can attach
after thirteen uses of 01. It joins when its donor returns to the
corresponding local cursor. Failed trials neither join nor send offers.

Each proposed vertex j has a sign σⱼ and a phase in thirds of a turn.
The phases start independently uniform in {0,1,2}. Each time j fires,
its phase advances by σⱼ modulo three, after the readings. These are
increments per local use. Elapsed time never schedules a firing.
Both endpoints use the same convention for reading a cyclic angle.

At each use of either side link, its two phases produce unit complex
numbers z and w. A fresh pair of inputs (z/√2,w/√2) supplies one unit.
The normalised sum and difference mixer produces (z+w)/2 and (z−w)/2.
Its inverse is the same mixer. The first output supplies work

    W = |z+w|²/4 = (1+cos(phase difference))/2,

which is 1 at zero difference and 1/4 otherwise. The other output
carries 1−W. Both side links draw their own packets, even if one site
activates both. A stalled offer can use at most twelve moves after
replacement. A successful trial needs at most 39 moves since the third
site cannot fire more than twice in a row. Thus 39 pairs per side
suffice for every trial. The thirteen joining units on 01 come from a
separate supply. They are spent on joining and never enter either side
account.

At admission, a side with work g sends one offer on each of its first
⌊g/c⌋ uses, debiting price c before each trial, with the current cyclic
word as the template. The side keeps its own balance. No pooling, loans
or refunds are allowed. No later deposits are made on that link. The
old link receives no new allowance. More available work extends the
same sequence of offers.

The operation needs fresh material, initial phases, phase-sensitive
couplers, charging and payment hardware, trial isolation, a usable
output port and storage. The mixer and phase shift have inverses.
Retaining the output packets and transaction history can distinguish
states that a scalar work account merges. A scalar account alone cannot
reverse the mixing. This model accounts for the allocation of energy
to offers. It does not derive the cost or construction of the apparatus,
explain its low-entropy inputs or establish an autonomous perpetual
source of work.

## Why do the short records agree?

Condition on all three proposed words. The firing list up to stall or
admission is independent of the angles. The two starting side
differences are independent uniform residues, since each pair has three
preimages among the 27 initial angle triples. Every use of a given
side adds either +1 or −1 to that side's relative phase. A sign change
in a single increment permutes the offsets by reflection. Thus the
two consecutive powers have the same distribution for either choice.

The two sides depend on different starting differences, so the same
argument covers a pair of consecutive full moves even when both sides
fire. The code compares all eight sign assignments over 256 distinct
proposals and every position, including stalls. It also checks adjacent
readings on one link after omitting idle moves. Across the whole family
tree the distribution of proposed words can change. The equalities are
conditional on the wiring within a trial.

## How can a group recruit at all?

Start with a single paid offer from a live link. The descendants of
an offer are all the offers its two new links can pay for. Each gets a
type determined by the sending word at that use and, for inheritance,
the relationship of the endpoint signs. Failed trials produce an empty
list. Within each list the counts and types can be highly correlated.
Given these types, future trials use independent inputs.

The [merge argument](KIT_GRAFT.md) ensures that admitted triangles can
operate together over every prescribed finite depth, with service of
enabled trials and pending joins. For each fixed positive c, branching
is bounded. Descendant depth orders the analysis and puts no order on
separate branches. The limit uses arbitrarily much fresh substrate.
Neither a finite completion time nor unlimited growth on a finite
supply follows.

### Control with a fixed sign assignment

First supply the same ordered triple of signs in the local roles of
each new trial. In this control roles can reset at a join. The next
section removes that reset for the endpoint signs. Each line covers
its simultaneous sign reversal.

| Signs 0,1,2 | Largest price allowing continuing descent |
|---|---:|
| +,+,+ | 11/9 |
| +,+,− | 6/5 |
| +,−,+ or −,+,+ | 17/14 |

Equality at each listed **price** still permits growth. Costs higher by
any positive amount remove offers from a finite list. At 11/9 with
all signs alike, one paid offer has a limiting survival probability
between 0.0577% and 0.1220%, depending on cursor. This is a small effect
near the boundary. With these terms, restricting further reproduction
to equal-rate links alone or to unequal-rate links alone makes the
expected count contract in every allowed row. The comparisons discard
the other offers and do not redirect their work.

Each row of the fixed-sign experiment has 288 equiprobable outcomes.
There are 32 remaining word pairs after removing the stalled edge, each
with four possible old words, and nine pairs of phase differences.
Let M be the matrix of expected child counts. The checker supplies
positive integer columns w and verifies entry by entry

    M w ≥ 1.0001 w at the boundary price,
    M w ≤ 0.9999 w immediately above it.

At the right limit, drop one purchase precisely at positive exact
multiples of c. Monotonicity in the number of affordable offers
extends these checks to all prices. To see the second inequality's
effect, give each child its weight. Expected total weight tends to
zero and each survivor has weight at least one.

For the first inequality, all possible lists weigh at most 10,000.
If child survival probabilities are at least wᵢ/100,000,000, induction
on a list of weight s bounds its chance of any success below by
s/100,010,000. Averaging closes the induction in depth. Lean verifies
both bounds given the stated moment and list hypotheses.

### A new site copies just one neighbour

Now give each site a persistent sign. The offered edge carries the
signs of its two actual endpoints, with the first relabelled 0 and
the second 1. Site 2 copies a uniformly chosen endpoint with probability
h, otherwise choosing a fresh fair sign. This choice precedes any test
of operation. If the endpoints agree, the probability of matching them
is (1+h)/2. If they disagree, the new sign is fair for every h. No site
tests whether its neighbours agree. Future offers keep the resulting
endpoint signs. Each trial still starts with fresh phase offsets. The
saved bit is the sense of rotation, not an inherited absolute angle.

At c = 11/9 group the eight cursor indices in [word order](kit_graft.py)
as (0,1), (2,6), (3,7), (4,5). Take these four classes first with
equal endpoint signs, then with unequal signs. Simultaneous reversal
conjugates the angles. The checker verifies equality of the whole
projected offspring distributions within each class at h = 0 and
h = 1, hence for their mixtures.

Write A and D for the two four-column blocks in these four rows.

    84 117 105 93     81 117 105 93
   174  51  54 57    168  54  54 54
    87  24  27 30     84  27  27 27
    84  30  27 27     81  27  27 27

The mean offspring matrix in this order is

    576 M(h) = [ (1+h) A    (1−h) D ]
               [       A          D ].

With equal signs a matching third site yields two equal-sign links.
A mismatch yields two unequal-sign links. With unequal signs one new
link has each kind. The lower row of blocks uses the enumerated cursor
laws. Its equality to the upper row at h = 0 does not follow from
sign counting alone.

### Why the copying boundary is sharp

After removing a positive common factor and reversing sign, the
determinant of 576(I−M(h)) is

    P(h) = 859901 h⁴ + 547334437 h³ + 134730263144 h²
           + 697139938560 h − 445869785088.

It is strictly increasing for nonnegative h. The endpoint signs at
the bracket above are opposite. At the unique root, the cofactors
along the first row give a vector v with M(h*)v = v. The code checks
the polynomial identity before evaluating any interval. Bounding
each monomial on that bracket proves that all eight entries of v
are positive and that the first four entries of M'(h)v are positive.
The other four are zero.

Consequently M(h)v differs from v in a single direction for h on
either side. Every row has positive access to the first column, so
M(h)²v is strictly larger in every coordinate above the root and
strictly smaller below. In the smaller case use the weighted count
argument every two generations. In the larger case let G(p) be the
vector of probabilities of at least one surviving child given survival
probabilities p. For a realised list L the probability is

    1 − product over j in L of (1−pⱼ).

The averaged expression is a polynomial with derivative M at zero.
Thus G(G(εv)) > εv for sufficiently small positive ε. Monotonicity
from the all-ones vector gives a positive lower bound for every depth.

At equality any nonzero limiting survival vector p would be a fixed
point by continuity. The matrix is strictly positive there, so every
entry of p would be positive. Every row permits at least two children
together. Their subsequent independent trials give positive probability
of joint survival, hence p < M p strictly. Choose the index maximising
pᵢ/vᵢ. At that index M p cannot exceed p, a contradiction. Equality
at the copying threshold therefore gives extinction of recruitment.

For the numerical survival bounds in the fixed-sign control, the
replay checks G(l) > l and G(u) < u on two positive rational columns.
The first is a lower bound by iteration. If a fixed point p exceeded
u anywhere, let r = max pᵢ/uᵢ > 1. Thin successes independently by
1/r. The chance of keeping a success when there was at least one is
at least 1/r. Hence p/r ≤ G(p/r) ≤ G(u) < u, contradicting the
maximum. This avoids treating a rounded iteration as a limit.

## What has been established?

Run `python3 -B kit_yield.py` beside `kit_graft.py` using Python 3.10+
and the standard library. It checks the traces, costs, offspring rows,
growth certificates, survival bounds, determinant and cofactor signs
with integers and fractions. Use Lean 4.36.0 with mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and run
`lake env lean -DwarningAsError=true /path/to/KitYield.lean`.

The 15 Lean theorems cover reflection and the third reading, the
twelve-use example, the recurrence and moment bounds for fixed signs,
the polynomial bracket and monotonicity, strict propagation, and the
critical contradiction. The finite rows, their interpretation as
physical trials, and the intervening probability arguments are not
one end-to-end Lean proof.

The threshold describes an inherited local sign with a supplied
copying probability. It neither proves that h will evolve upwards nor
requires a preferred global handedness. The missing biological step is
a mechanism that constructs, maintains and pays for copying itself.
