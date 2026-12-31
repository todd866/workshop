# Can a shared clock grow and carry different messages in the order of arrivals?

[Lean proofs](KitCarrier.lean) · [Independent finite checks](verify_phase_order.py) · [Reproduce the result](#what-was-checked)

Related result — [two signals that agree on every three-reading distribution can favour opposite clock rules](../four-readings/).

Two sites can agree on **which exchange comes next** while the order in
which they reach it still depends on a private rotor. For example, suppose
a sender alternates between two positions and a receiver cycles through
three. Their six joint positions each hold two units of work. After five
visits only one remains full. A receiver that knows its own starting
position can narrow the choice to two cells. The first arrival tells it
which one to pick, doubling its expected return from one to two units.

There are two steps in this finite model. Competition over fuel can
select a growing network with a shared count in its core. A separate,
supplied local rule lets that core carry messages. The competition pays
for recovered fuel, with no bonus for synchrony. We have not derived how
the messaging rule arises. If the two rotors can take one more joint
step, they recover the same work without a message.

**Scope of the evidence.** Lean checks the decoding and both work tables
directly. The growth guarantee combines a mathematical argument, a finite
enumeration and Lean lemmas. The Python replay also includes one smaller
example of growth from six to fourteen sites. Its eight successful
additions illustrate the argument and do not estimate the failure probability.

## Which events form a clock?

Give each site a period in {1,2,3,4}, an independent fair first sign p
in {0,1} and five further alternating offers. Initially, equal signs
settle together. On a mismatch
one offer stays and the other is skipped. A D gate keeps the sign named by
a fair latch. A C₀ or C₁ gate keeps its prescribed sign and pays to change
the latch when necessary. Each link starts with its own independent latch.

Write qᵢⱼ = 1 for a pending offer from i, −1 for one from j and 0 for
agreement. After xᵢ extra posts at each site, i may post when xᵢ < 5 and
qᵢⱼ + xᵢ ≤ xⱼ for every neighbour j. A post settles incoming offers and
otherwise leaves outgoing ones. Allow any maximal legal sequence. A cycle
of pending offers freezes its members because none can post first. In the
absence of such a cycle, consider the sites with the smallest post count.
As long as this count is below five, a site among them with no outgoing
initial +1 edge to another minimum can post. Such a site exists by
acyclicity, and neighbours with larger counts cannot block it. The finite
budget of posts therefore suffices for every site to finish.

A common count on a set of links requires hⱼ − hᵢ = qᵢⱼ. Paired posts then
have the same label k − hᵢ for local post number k. In a region of C₀
gates take hᵢ = pᵢ. For C₁ take hᵢ = −pᵢ. No common posting priority or
time interval enters this definition. Local succession, starting signs
and the direction in which fuel is spent are supplied.

Each potential link has a prepared 4 by 4 bank. An addressed cell swaps
its contents into an empty collector. A full cell gives two work units
(64 tickets), an empty cell gives zero. The first settlement uses the
initial port positions. On subsequent settlements both positions advance
by one modulo their respective periods. One implementation reflects each
position modulo its period for an incoming sign of one, then applies the
same reflection under a correct prediction and finally adds one. With
sign zero it just adds one. A predictor of alternating signs is supplied.
Local changes can be undone with
the displaced information, counters and move identities retained. Stock,
blank collectors, retention and replenishment are resources.

## How do founders compete?

A test packet uses four fresh deployments. Cross two choices of whether
to complement all first signs on one side with two choices of whether to
complement every latch. Draw independent fair signs and latches for the
base case. Each arm separately has the original law. Arms within a packet
are correlated. This balanced test requires linked replicas and a choice
of sides. It needs no ordering of the four arms.

Charge 336 tickets to open a link, two for the predictor and eight per
switch move per deployment. Under full service, two arms make five visits
and two make six. A prescribed gate moves exactly once across all four.

First probe each potential link on its own, flipping one endpoint. Open
it only on a positive packet return. Period three against two or four
visits 22 fresh cells across the four arms, since the joint period is at
least six. All other period pairs visit at most 16. The probe therefore
gives exactly a complete bipartite graph between period three and periods
two or four, with period one idle. The code groups by period after checking
this equivalence. Probes have separate funding. Their surplus cannot
subsidise deployments. On the admitted graph full service pays

    64 × 22 − 4 × 338 − 8 = 48 tickets for each prescribed gate
    64 × 22 − 4 × 338     = 56 tickets for each D gate.

Start with 524,288 independent proposals, each with six independent
uniform periods and a uniform choice of C₀, C₁ or D per admitted link.
Test each on 6,144 independent packets. Each packet must repay its own
capital with a strictly positive balance. The surviving proposal with
the largest total return occupies the patch. An empty patch earns zero.

* At most nine links fit. Eight or fewer earn at most 448 per packet.
* A shortest directed cycle has length four. Signs alternate on a cycle,
  so any longer cycle has a directed chord between vertices three steps
  apart, contradicting minimality. Its four frozen links lose five visits
  each in that arm, costing 1,280 tickets against a ceiling of 504.
* For a 3 by 3 mesh safe at every start, at most four gates are D.
  The script exhausts all 3⁹ designs. A design is unsafe exactly when
  a rectangle can keep one sign on its diagonal and the opposite sign
  on its other two links. This characterises a possible directed
  four-cycle. The 18 maximisers have the following form. Choose one pivot per
  side. Put C₁ at their intersection, D on the other links incident
  to a pivot and C₀ everywhere else, or interchange C₀ and C₁. These
  18 layouts earn 464. The four ordinary sites share a count.
* Any unsafe layout admits a square with alternating retained signs.
  In the first arm, the four site signs alternate with probability 1/8.
  Conditional on this, at most three D gates need specified latches,
  or all four are D and two choices of orientation work. The chance
  of a loss is at least 1/64 per packet.

A true winner has probability p = (20/512)(18/3⁹) = 5/139968 per proposal.
The first factor counts the choices of three period-three sites and the
two possible periods at each other site. Missing all winners or allowing
even one unsafe nine-link challenger to survive has probability at most

    (1 − p)^524288 + 524288 (63/64)^6144.

## How does the same group grow?

Choose either side before fresh sampling. With N sites present give each
incumbent on that side 1024 N offers. For each offer count the donor's
switch payments d on one fresh display. Independently test a child
that copies the donor's entire row of gates and period on the current
network, with fresh initial conditions. Charge the child for its own b
new links to the opposite side in one packet. Transpose for a column.

Competing responses can accept or decline each value of d. A single bit
can carry that decision. Sender and receiver must agree on its meaning.
Every accepted placement must pay for itself. Among solvent responses
maximise total receipts after expenses, with zero for declining. On every
observed d the winner accepts exactly when all offers at d pay, since
adding a profitable class strictly increases the score (`chosen`).
Unused responses can be inherited. Add any approved tested row to the
actual group and run the next contest on the enlarged group.

An ordinary donor has one D gate. Its copy preserves the two stars and
earns 48b + 8 on every packet. Indeed, a rectangle missing at least
one pivot contains a constant row or column of prescribed gates. A
rectangle containing both pivots has opposite prescribed signs on
one diagonal. Neither can make a directed cycle. A pivot has just one
prescribed gate. Its
copy can jam against the original pivot and two ordinary opposite sites,
with probability at least 1/64 in the first arm. Any cycle must contain
the child because the old network is safe. The child then makes no extra
posts, losing at least four visits per new link in that arm. A loss of
256b exceeds the full packet ceiling of 56b.

Conditional on the donor's sign, each prescribed gate moves independently
with probability 1/4. A pivot shows d = 0 or 1 with probabilities 3/4 and
1/4. For each low reading a pivot offer therefore both shows that reading
and fails with probability at least 1/256. A fixed ordinary donor has at
least two prescribed gates, hence shows d ≥ 2 with probability at least
1/16. With both low counterexamples and one high reading, the winning
response admits precisely the observed d ≥ 2, and at least one child
enters. This preserves the original two pivots and grows the core by one.

Conditional on all preceding successes, the chance of missing any of
those three events is at most 3 (255/256)^(1024 N) ≤ 3 (1/50)^N.
For **any prescribed finite number of additions**, the combined failure
probability, including the founder search, is bounded by

    1/50000000 + 524288 (1/50)^24 + 3 (1/50)^6 × 50/49 < 10⁻⁷.

The guarantee spends many trials and requires separate capital for each.
Pooling changes the answer. In the smaller run below, pooling receipts
by reading would also admit d = 1 at all eight steps, because its total
was positive even though some trials lost money. The competition assumes access
to completed test outcomes, template copying, room to grow and a decision
between responses. It gives no autonomous deadline for a stalled network
and no convergence theorem for a mutating population.

## What can vary within one count?

Fix a successful layout and all its signs and latches. On each side,
group ordinary sites by their initial q to the opposite pivot. Its fixed
sign and that q determine each member's sign. Within each class the sites
have identical queue constraints to every neighbour and identical h.
Pair them within classes. At most six ordinary sites and two pivots are
left out. Thus there are at least ceil((N − 8)/2) disjoint pairs.

Supply a local arbiter for each pair i, j and an ordinary opposite
receiver w. At equal post counts, give i first place if its current
port position at w is zero, otherwise give j first place. When counts
differ allow only the lagging member of the pair. Unpaired sites are
unrestricted. With equal constraints, readiness of a leader implies
readiness of the laggard. At a tie both have identical readiness.
Consequently this restriction always leaves a move when one existed.
All sites finish, with the same exchange counts and gross fuel return.
This comparison excludes the cost of pairing, arbitration and reading.

The receiver observes which member arrives first at each matching post.
Write z for i's private starting residue, m for its period and lag = 1
if qᵢw = −1, otherwise 0. At a ready tie after x posts, i has already
settled x visits if qᵢw = −1 and x + 1 otherwise. Only visits after the
first advance the port. The resulting five-bit message is

    bit(x) = 1 iff (z + max(0, x − lag)) mod m = 0,    x = 0,…,4.

Every residue occurs among the shifts for m = 2, 3, 4. Knowledge of
m and lag therefore makes z recoverable, regardless of the order of
unrelated posts. Independent initial residues give at least
`2^ceil((N − 8)/2)` distinguishable message collections at fixed common
count, exchange pattern and gross work. Full collector addresses can
also reveal residues. The messages expose information already present
in the starting conditions.

If continued with the same clocks, pairs and advancing rule, each word
is periodic after the initial lag. The joint period divides 12. Many
independent initial choices here coexist with short recurrence. This
does not establish a high-dimensional attractor or sustained generation
of fresh information.

## Can arrival order pay for itself?

After L visits let w make one indexed draw from the **same** bank within
the reachable m by r rectangle. It knows its own starting offset u and
period r, the sender's period, the lag and L. The sender's offset z is
uniform and hidden. Suppress collector addresses and any further joint
rotor step. The used cells are

    ((z + t) mod m, (u + t) mod r),    0 ≤ t < L.

Every receiver coordinate occurs at least floor(L/r) times, with distinct
sender residues, and some coordinate attains this minimum. Averaging over
z, the optimal single blind address earns 2 (1 − floor(L/r)/m). Randomising
cannot improve a maximum. Decoding the order permits choosing t = L,
which yields two units whenever L < mr and zero otherwise.

| Sender m | Receiver r | Visits L | Best blind work | Work using order |
|---:|---:|---:|---:|---:|
| 2 | 3 | 5 | 1 | 2 |
| 2 | 3 | 6 | 0 | 0 |
| 3 | 2 | 5 | 2/3 | 2 |
| 3 | 2 | 6 | 0 | 0 |
| 3 | 4 | 5 or 6 | 4/3 | 2 |
| 4 | 3 | 5 | 3/2 | 2 |
| 4 | 3 | 6 | 1 | 2 |

For m = 2 the first bit alone distinguishes both offsets. With two
five-visit and two six-visit arms, the extra gross work averages 1/2
unit per arm for this link. A fixed per-arm charge below that amount
leaves a gain to a group receiving the benefit. An intact joint rotor
allowed one more step finds the same cell automatically. Communication
has value here when the receiver must act separately. Neither control
establishes a benefit to the sender in isolation.

## What was checked?

From the repository root, with Python 3.12 and the repository's Lean
environment installed, run

```sh
python3 -B checks/phase-order/verify_phase_order.py
(cd lean/mathlib && lake env lean -DwarningAsError=true ../../checks/phase-order/KitCarrier.lean)
```

The Python code uses only the standard library. The exact checks
cover period admission, founder probabilities, all 19,683 complete
3 by 3 gate layouts (17,701 explicit defaults and 18 best designs),
the scalar bounds, all 18 reference words, and every address in the
table. One six-site winner gives 3,808 sign, latch and paired offset
assignments checked under both posting priorities. A separate 100-site
layout carried 47 paired messages. Shifting each sender offset changed
every message, while reversing outside priority changed none. Removing
arbitration made the fixed-priority record insensitive to those shifts.

The smaller run uses seed 314159, 200,000 founder proposals, 512 packets
per contender and 256 offers per donor per addition. It skips contenders
whose upper bound cannot beat the incumbent. It grew from 3 by 3 to
7 by 7, alternating sides. This run illustrates the mechanism. The
probability bound above uses the larger analytic trial counts.

The 27 Lean theorems were checked with Lean 4.36.0 and mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. They cover packet
arithmetic, solvent choice, numerical
probability bounds, local progress, phase decoding, recurrence, pair
counting and both work tables. The network reduction, sampling argument,
interpretation of the message and induction over successful contests
are mathematical arguments here. They have not been joined into a single
Lean proof. No biological, cosmological or thermodynamic identification
is assumed.
