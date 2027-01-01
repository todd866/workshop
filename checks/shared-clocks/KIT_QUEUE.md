# When do local exchanges select one consistent clock around a loop?

[Lean](KitQueue.lean) · [Exact checks](kit_queue.py) · [Predictive competition](KIT_PATCH.md) · [Earlier winding test](CLOCK_WINDING.md)

Keep each device's phase between exchanges. This changes the winner
of the earlier game. When the devices agree often enough, a cheaper
response to the current signal earns more than the predictor. But even
perfect local exchanges can leave an integer discrepancy around a loop.

For three sites with two initial phase differences, both ways of joining
lose exactly two offers. On the very next opportunity the expected net
work from new settlements is **at least 13/24** for a consistent count
and **at most 5/16** for a count that slips by two. No site reads the
discrepancy. It changes which sites can act with finite storage.

The result depends on the rule governing access to the two ports.
Even a weak persistent bias can favour an offset that grows in
proportion to population size. Every neighbouring pair can still
agree. A shared rhythm and a shared count are different achievements.

## Keeping the same devices

Take n ≥ 3 sites. Each has a fixed balanced circular word of length 2a,
where a can vary by site. One post
advances it one position, from sign d to sign x. It can offer that
transition separately to either or both neighbours on a ring. Each
side of a link holds at most one waiting offer. Opposite offers settle
in order as soon as both are present. Either offer may be omitted,
and a full side must omit its offer if the site posts. A site can
also wait. Count two potential offers per post even if both are skipped.

Use the [previous cell and price rules](KIT_PATCH.md) at settlement.
A fresh independent disturbance z of probability 1/4 swaps two cells
and changes the probe to y = x XOR z. The local Boolean rule f(d,y)
may swap the cells again. The final draw pays each participant one
unit exactly when the two residual bits z XOR f agree. Charge 3/16
per settled incidence if f uses d and 1/4 per commanded swap.
The same reserve as before can cover the charges. Swaps conserve
the stock across both cells. Inversion needs retained controls.
The probe and disturbance are local to the port. They arise after
the two offers have been selected, precluding sorting by future noise.

For alternating signs the predictive equality rule X corrects z
exactly. On two X endpoints the net mean is 3/4 each. The raw rule
R acts on y and leaves residual x. On two aligned R endpoints the
residuals agree, even when both are one. With balanced signs the mean
cost is 1/8, leaving **7/8 each**. This comparison concerns useful
work after fees. Both pairs recover the same gross energy.

### Can a raw patch invade?

Use the earlier ring of patches of L devices. Suppose R-R edges
agree on a fraction α of settlements. Test complete cycles with equal
contact counts, so each marginal is balanced. R-X edges then match
half the time. The scores of an isolated R patch and the adjacent
X patch in an X population are

    R    [(L−1)(α−1/8) + 3/8]/L
    X    [(2L−1)·3/4 + 1/4]/(2L).

The raw patch wins precisely when 8(L−1)α > 7L−6. Ten members need
agreement above 8/9. At perfect alignment three members suffice.
Independent fresh starts give α = 1/2 and the invasion fails.

This is a comparison of contact yields. Inheritance of a word by
itself conveys no initial phase. The remainder studies what a
population must do to sustain the high yield. It does not assume
that a mutant automatically inherits successful alignment.

## What high work per post forces

Compare arbitrary orders of posts, omissions and waiting with fixed
words and rules. At each settlement use the conditional expected net
work given the posted signs. Let P count possible incidences, W sum
the two-end work over settled pairs, D count incidences still waiting
or permanently omitted, U count all possible incidences with a rule
other than y or its complement, and M count mismatched pairs of raw
residuals. Write E = 2 times the sum of the half-lengths. Then

    16 W + 12 D + U + 32 M ≤ 14 P + E.

To prove it, assign each possible incidence a budget in sixteenths.

* The two raw rules transmit x or its complement. Their budgets are
  15 for residual zero and 13 for one, exactly the expected net
  work on a match. A mismatch loses 32 across the two ends.
* Give all other rules 14. Memory costs at least three and an
  unconditional swap costs four. With unconditional inaction the
  residual is fresh noise, so even its best independent partner
  matches it with probability at most 3/4. Every non-raw incidence
  therefore loses at least one against its budget.
* An unsettled or omitted incidence earns zero. Its budget covers
  12 and any applicable non-raw loss. A balanced word deviates from
  its mean budget by at most a over a prefix on each of its two
  ports, giving E.

The benchmark is attainable up to a bounded error. Start all sites
with the same alternating sign and the raw rule. Post at any site
with both of its outgoing slots free. No offer is omitted and equal
indices pair, so there are no mismatches. At most n incidences wait
at any prefix. Their missing budgets and the bounded prefix imbalance
are the only differences from 7P/8. The queue argument below shows
that a site is always available in this construction.

Consequently, keeping W within a constant of 7P/8 at every prefix
bounds total omissions and mismatches. Adjacent post counts differ
by at most one plus the omissions on their link. If posts continue
on a finite connected ring, every site must advance indefinitely
and every permanent rule must be raw. The same eventual exclusions
hold almost surely under a uniform expected deficit at every fixed
post horizon. Apply the inequality in expectation to the increasing
counts of permanent losses. Matching a limiting average alone
allows infinitely many sparse losses.

After the final loss, the raw sign words at each link agree up to
an index shift forever. Periodicity extends this equality to the
entire words repeated indefinitely. Their common least period
divides every word length. If the lengths have greatest common
divisor two, balance forces alternation. With a larger common factor,
a longer common word can also attain the bound. The argument uses
one sign per post on both ports, fixed rules and one-slot storage.
It prices wasted offers at every finite horizon. It does not derive waiting
from unconstrained oscillators.

## Where a common count can fail

Take alternating raw residual signs. Orient links from i to i+1
for bookkeeping. Let qᵢ be the number of pending offers from the
left minus those from the right, in {−1,0,1}. After omissions end,

    qᵢ = Nᵢ − Nᵢ₊₁ + sᵢ,
    sᵢ = right omissions − left omissions,
    H  = sum qᵢ = sum sᵢ.

Here N counts local posts since the empty boundary. The left post
with index j pairs with right post j+sᵢ on the eventual tail.
Following those pairings around the ring returns to j+H. A single
integer label for every matched row exists exactly when H = 0.
Indeed, choose one origin and successively add sᵢ. The last origin
agrees with the first precisely in that case. A different starting
origin just translates the labels.

Write pᵢ for the next sign at site i. To keep matches perfect we need
pᵢ XOR pᵢ₊₁ = qᵢ modulo two. A post at i changes the adjacent queues
(a,b) to (a−1,b+1) and toggles pᵢ. It preserves the condition and H.
The condition implies even H. A lossless forward move needs a ≥ 0
and b ≤ 0. Except for all +1 or all −1 there is such a pair around
the ring. This follows by finding a nonnegative entry followed by a
nonpositive entry. Thus |H| < n permits ongoing service without a
specified first site. Neighbour counts stay close even for H nonzero.

### The same start, the same preparation cost

Initially post once per site in any order. On an edge with different
starting signs omit the offer at exactly one end. Agreeing edges
settle immediately once both post. Each mismatched edge needs at
least one omission to align its subsequent alternating streams by
index. If k edges disagree, k is even. Each independent choice of
the omitted side contributes ±1 to H. At minimum omission cost the
number of ways to reach H is binomial(k,(k+H)/2). An extreme choice
with |H| = n jams.

For instance start with signs 1,0,0. On the two mismatched edges
choose opposite omission directions for H = 0, or the same direction
for H = ±2. Both choices give perfect subsequent matches, unbounded
service and the same limiting work per accepted post. Only the former
gives an integer clock consistent around the loop.

## Which histories use scarce attempts efficiently?

Now distinguish a **chance to post** from a successful post. Choose
one site uniformly for an attempt. Wait if blocked. If both sides
are empty, or both neighbours have offers ready, post. When only
one neighbour has an offer and the site is unblocked, post with
probability 1/2. Every site uses the same rule. The post order is
random. No oscillator reads a global step number. This sampling law
supplies ordered attempts. It cannot explain where order itself comes from.

For the three-site start above, enumerate the possible two-packet
configurations. In the closed sector the next attempt settles at
least 1/3 of a pair in expectation. With H = ±2 it settles 1/6.
The paired raw work lies between 13/8 and 15/8. This yields the
first-attempt gap of at least **11/48** after identical startup work.

### All ring sizes

The uniform distribution on queues at fixed H is stationary for
this forward process. In units of half an attempt let g(a,b) be
twice the posting probability, zero outside the legal square.
Outgoing weight minus incoming weight is

    g(a,b) − g(a+1,b−1) = a−b.

Summing round the ring gives zero. The undirected graph is connected
at fixed H. Treat qᵢ+1 as the load of a capacity-two box. Adjacent
unit transfers along a cut path can pack the leftmost boxes first
from any state. Equal incoming and outgoing weight then makes the
directed graph strongly connected, since a source component could
have no outgoing edge. Hence the finite-chain long-run mean from
every start equals its uniform mean. All-jammed sectors are singletons.

At fixed H ≥ 0 and k nonempty queues there are
binomial(n,k) binomial(k,(k+H)/2) configurations. Counting ordered
neighbour pairs gives the conditional chance of a post

    F(n,H,k) = [4n(n−1) + (4−6n)k + 3k² − H²] / [4n(n−1)].

The terms before expansion are the empty-empty count, half the
mixed count and the positive-negative count. At fixed H this
decreases strictly in k at spacing two. On raising H by two the
weight of each k is multiplied before normalisation by

    (k−H)/(k+H+2).

This factor increases with k. Reweighting toward lower values of F
cannot raise its mean, by the pairwise covariance inequality.
Moreover F itself falls by (H+1)/(n(n−1)) at each k. Reflection
gives the same result for negative H. Thus the long-run fraction of
successful attempts decreases strictly with |H| among even sectors.
The bounded backlog and balanced posts convert each successful post
to a long-run mean of 7/4 useful units.

| Sites | H = 0 | H = 2 |
|---:|---:|---:|
| 3 | 3/7 | 1/6 |
| 4 | 8/19 | 3/10 |
| 5 | 20/51 | 19/60 |
| 8 | 136/369 | 67/196 |

A population of rings copying their omission choices in proportion
to this mean yield selects H = 0 from positive initial share.
Alternatively flip a uniformly chosen omission direction during
reassembly, keeping only strict improvements in mean yield. From
nonzero H exactly (k+|H|)/2 of k flips help. Every accepted edit
reduces |H| by two. Expected proposals to reach zero are at most
|H| from the initial choice. No edit requires reading H, but this
comparison assumes access to the mean yields and fresh assembly.
Within a running lossless ring H is conserved and cannot repair itself.

## How much bias can a common count withstand?

Change the two mixed posting probabilities from 1/2 to 9/10 at
(1,0) and 1/10 at (0,−1). Uniformity still holds. In ordinary
probability units the local imbalance is a difference of a function
taking values 0,1/10,1 at −1,0,1. But on six sites H = 2 now earns
29/75 successful posts per attempt, exceeding 18/47 at H = 0.
A preference for one orientation can favour a persistent offset.

Let the two mixed probabilities be 1/2+b and 1/2−b, with |b| < 1/2.
The same balance proof uses the three values 0,1/2−b,1. Let Zₘ(h)
count strings of m entries from {−1,0,1} summing to h. Equivalently,
it is the coefficient of x^h in (1+x+x⁻¹)^m. At winding h the
successful fraction is Aₕ + b Bₕ, where

    Aₕ = [3 Zₙ₋₂(h) + Zₙ₋₁(h)] / [2 Zₙ(h)]
    Bₕ = h Zₙ₋₁(h) / [(n−1) Zₙ(h)].

Fix two adjacent entries. The two always-served pairs each leave
n−2 entries summing to h. The mixed cases leave sums h−1 and h+1.
Add the two mixed counts using the trinomial recurrence. Subtract
them using the coefficient identity

    Zₘ₋₁(h−1) − Zₘ₋₁(h+1) = h Zₘ(h)/m.

This follows by summing the first letter over words of sum h.
All m positions contribute equally. Consequently B₀ = 0 and B₂ > 0.
The exact bias at which winding two ties zero is

    b₂(n) = (A₀ − A₂) / B₂.

When this exceeds 1/2, no allowed positive bias reaches the tie.
For six sites the crossing is 35/94. The table compares just these
two sectors. The last column separately maximises over all even
windings at a fixed 55/45 split.

| Sites | Bias to tie | Sites × bias | Best winding at 55/45 |
|---:|---:|---:|---:|
| 6 | 0.372340 | 2.23404 | 0 |
| 40 | 0.055649 | 2.22596 | 0 |
| 100 | 0.022394 | 2.23941 | 2 |
| 256 | 0.008772 | 2.24571 | 6 |
| 1,024 | 0.002196 | 2.24891 | 22 |

### A sharp two-sector limit

The limiting formula is **n b₂(n) → 9/4**. Here the power of n in
the threshold is −1. The coefficient depends on how we measure
bias. Using the difference between the two port probabilities
doubles it. There is no matrix multiplication exponent in this argument.

Put Cₘ = Zₘ(0), eₘ = 1−Zₘ(1)/Cₘ and dₘ = 1−Zₘ(2)/Cₘ. Rows are
symmetric and nonincreasing away from zero by induction under
convolution with three ones. Thus 0 ≤ eₘ ≤ dₘ. The preceding identity
at h = 1 and the trinomial recurrence give

    dₘ = (3−eₘ)/(m+2)
    Cₘ/Cₘ₋₁ = 3−2 eₘ₋₁
    eₘ = (dₘ₋₁−eₘ₋₁)/(3−2 eₘ₋₁)     for m ≥ 1.

In particular m dₘ → 3. The bounded sequence uₘ = m eₘ satisfies
uₘ = 1−uₘ₋₁/3 + o(1). Subtract 3/4 and take the limsup of absolute
values to get uₘ → 3/4. Hence

    dₘ = 3/m − 27/(4m²) + o(m⁻²).

For fixed j = 1,2 we get Cₙ₋ⱼ/Cₙ → 3^(−j) and
n²(dₙ₋ⱼ−dₙ) → 3j. The difference between the h = 0 and h = 2
ratios Zₙ₋ⱼ(h)/Zₙ(h) is exactly

    (Cₙ₋ⱼ/Cₙ) (dₙ₋ⱼ−dₙ)/(1−dₙ).

Substitution gives n²(A₀−A₂) → 3/2 and n B₂ → 2/3. Dividing
proves the stated limit. At fixed small bias the advantage from
direction grows relative to the advantage from loop closure.

### Can the winning offset grow with the population?

Yes, if a sufficient range of starting windings is available. For
any sequence h/n → r, put p equal to the limiting fraction of empty
queues under the uniform law at h. The exact ratio of successive
counts at k+2 and k occupied queues is

    4(n−k)(n−k−1) / [(k+2)²−h²].

It decreases in k. At k/n → u in the interior it tends to
4(1−u)²/(u²−r²), crossing one at u = 1−p, where

    p = (√(4−3r²)−1)/3,     r² = (1−3p)(1+p).

For any fixed distance from the crossing, the ratios on each tail
are bounded away from one in the appropriate direction. Comparing
each tail to the counts halfway back to the crossing gives geometric
decay over a number of steps proportional to n. Thus k/n concentrates
at 1−p. The endpoints |r| = 1 follow directly from k ≥ |h|.

The conditional service fraction adds b h(n−k)/[n(n−1)] to F.
Taking the bounded average and using the equation for p gives

    G(r,b) = (3p²+p)/2 + b r p,
    6(1+p) [G(r,b)−1/3] = r [6 b p(1+p) − r(2+3p)].

Zero winding density gives 1/3. For any fixed 0 < b < 1/2,
choose even h nearest n b/2. Then r = b/2 and p ≥ 1/4. The bracket
is positive because 12p²+9p−2 > 0. This beats every sequence with
h/n → 0 by a positive limiting margin. Consequently, if all even
sectors compete, the winning |h|/n stays bounded away from zero.
Negative bias reverses the direction. A prepared ring with just two
initial differences cannot access those extensive offsets by flipping
its two omission choices. The claim needs enough initial differences
or a mechanism for creating new ones.

## The same corrections carry private change

Use the actual parity of the two actuator commands as a phase mark
at both ends of a settled edge. With aligned signs this bit equals
the XOR of the two disturbances. It is one with probability 3/8.
Independent settlements supply independent marks under the queue-only
rule. This extra recording rule is supplied. It needs no new random
input. Apply its two incident marks by XOR to each site's phase
increment, optionally toggling once per local post as well.

In a closed row every mark appears twice. The collective XOR is
exactly the parity of the fixed toggles. With one toggle per site
on an odd ring this gives an alternating collective phase. A row
still supports all 2^(n−1) increment patterns of the specified parity.
Given one edge mark the increments recover the other n−1 by walking
along the row. Their joint entropy is at least (n−1) h₂(3/8) bits,
where h₂ is binary entropy. Private variation here comes from the
disturbances, with a reversible update conditional on their records.

For a finite nonempty XOR of increments to cancel all marks it must
include both ends of every selected pairing. Following these pairings
around the ring repeatedly translates indices by H. A finite set
cannot close if H is nonzero. In a closed ring the cancelling sets
are unions of whole rows. Any other finite selection has at least
two uncancelled marks since the number of boundary marks is even.
Each has signed mean 1/4, so the more likely parity has probability
at most **17/32**. This bound concerns fixed parities of increments,
conditional on a schedule independent of the noises. It makes no
claim about arbitrary nonlinear predictors or measurements of the
actuators. Use rows beyond the preparation boundary.

The [earlier winding model](CLOCK_WINDING.md) used fair marks. Here
the marks are biased. The stronger independence conclusion for all
partial histories does not carry over.

## Verification and limits

Run `python3 -B kit_queue.py` here and check `KitQueue.lean` with
Mathlib. The script covers 4,096 contact cases, 5,050 invasion
comparisons, 9,828 preparations, 14,755 queue states, 55,764
transitions, 3,258 mailbox histories and 135,057 parity checks.
It verifies the stationary formulas by enumeration through nine
sites, compares two counting methods through 80, and checks the
recurrences and two-sector crossings through 1,024.

The 29 Lean theorems cover local bounds, queue balance, the finite
reweighting argument, strict comparison given the shell counts,
the first-attempt calculation and scalar consequences for marks
and repair. They also verify the bias crossing, limiting profile
identity and strict advantage at r = b/2 given its defining equation,
and the limit quotient given both input limits. Queue connectivity,
the counting law, concentration, the input asymptotics, the
asynchronous interpretation and the entropy argument are analytical.

These are different comparisons. Work per accepted post favours
matching and limits count drift. Work per available attempt can
also select a common integer origin up to translation. The random
attempt law, prepared stock and forward service polarity remain
assumptions. The construction supplies no cosmological time scale
and does not derive the thermodynamic arrow from reversible motion.
