# Can a shared timing code spread without a shared clock?

[Lean lemmas](KitRelay.lean) · [Exact checks](kit_relay.py) · [Within one group](KIT_DEFER.md) · [Public starting example](https://github.com/todd866/workshop/tree/91cf350639dfedb564e978ca91ee7e5dd1a1426e/checks/phase-order)

Two groups may agree on what it means for A to arrive before B and
still disagree about which exchange they have just completed. A spare
post at the sending end can make both kinds of agreement profitable.
Move it to the receiving end and only the code still pays.

On a path of 64 groups, each represented by 256 competing copies,
the sender arrangement gives an **85.65%** stationary probability of
one consistent count for all starts. The probability that everyone
uses one timing code is **0.20%**. These are exact model probabilities
rounded for display. They describe a distribution over conventions,
not the time to reach it.

## What is being inherited?

Use one of the matched strategies from the [waiting contest](KIT_DEFER.md)
in each district. We condition on having such a strategy. Each district
has two period-two senders A and B with independent fair initial rotor
residues, and a period-three receiver. Senders share a fair initial
posting sign p independent of their bank addresses. The receiver's
initial sign r is independently fair. Every sign alternates on posting.

The eight heritable types combine a receiver polarity c with a code
u = (port, residue). The named sender waits on its first additional
post if its own starting residue equals the named residue. The other
sender is always eager. A fair local choice settles priority when both
are eager. Either way the chosen first sender has precedence until it
posts. The receiver guesses the named residue if the other sender
led, its complement otherwise, and zero for the remaining bank.

Every receiver faces its own senders and those in neighbouring districts.
A sender posts to all of its receivers at once. A connector e between
districts i and j either preserves the names of both signs (0) or
interchanges them (1) in both directions. Home links use 0. The
connector leaves the A and B names and bank addresses alone. Those
shared names, the wiring and the local ordering machinery are inputs.

## Which exchanges can have the same number?

Let ⊕ denote XOR. A receiver keeps sign c on a mismatch. The initial
pending offer on either link from i to j is

    qᵢⱼ = (1 − 2cⱼ)(rⱼ − (pᵢ ⊕ eᵢⱼ)).

A positive value means a pending sender offer and a negative value a
pending receiver offer. Equal signs settle at once. With X and Y
additional posts at the individual sender and receiver, the queue is
q + X − Y. A sender may post if all its queues are nonpositive and a
receiver may post if all its queues are nonnegative, subject to the
stock and first-arrival rules.

A common count assigns integer heights so paired posts k at height h
have label k − h. Both senders at i must have the same height hᵢ
because they share a home receiver and a posting sign. The home
receiver has height hᵢ + qᵢᵢ. Hence

    hⱼ − hᵢ = Jᵢⱼ = qᵢⱼ − qⱼⱼ = (1 − 2cⱼ)(pⱼ − (pᵢ ⊕ eᵢⱼ)).

The two directions agree exactly when either cᵢ ⊕ eᵢⱼ = cⱼ or
pᵢ ⊕ eᵢⱼ = pⱼ. On a tree these edge tests suffice by propagation
from an arbitrary root. With b incompatible polarities the chance of
accidental success for fair signs is 2⁻ᵇ. One root sign and all edge
XORs specify the original signs bijectively.

On any connected graph, agreement for **every** start requires all
polarities compatible. Conversely set hᵢ = pᵢ ⊕ cᵢ when they are
compatible. This solves every edge equation. Around a loop the sum of
the J values modulo two equals the number of flips modulo two, since
each p appears twice. **An odd loop cannot have a common count for
even one start**, regardless of the codes. A consistent count orders
exchange labels and leaves room for different arrival orders within one
label. It determines neither elapsed durations nor a complete chronology.

## What earns fuel?

Test two neighbouring districts alone, including their home links.
Each of the eight links has nine additional posting allowances, split
5 and 4 between its ends. A post consumes one allowance at every
incident port. In S the sender has five, in R the receiver has five.
Both have 72 port allowances and different numbers of possible site
posts (28 and 26). We price ports here. Site costs, gates, sensing
and renewal are externally provisioned.

Every maximal legal history reaches at least four posts at each site,
even on a larger graph. At a minimum count below four, a blocked
minimum site needs another minimum site with an initially pending
offer from the blocked site. These dependencies have no cycle.
All queues at any receiver have the same weak sign initially, so that
receiver cannot both send and receive a strict dependency. A ready
but deferred twin can be replaced by its equally ready partner before
either has posted. Thus a move remains.

The long end can make a fifth post precisely when every initial queue
there is favourable or zero (nonpositive at a sender, nonnegative at a
receiver). Necessity follows from the short end's cap. For sufficiency
it can post once every neighbour reaches four if it has not already
posted five times. A zero queue allows this post but earns no extra
settlement from it. On a given link, settlement count is

    4 + [q = 0] + [long end posts five and q ≠ 0].

For S a given link can profit from a fifth post when q = −1, a
one-quarter event. Conditional on that, the other receiver always
permits the post if the polarities agree after translation, and permits
it with probability one half otherwise. For R the event q = 1 also
has probability one quarter, and all other queues at that receiver
then permit posting. The mean visits per link are therefore 4.75
for compatible S and all R, and 4.625 for incompatible S.

Each link has six cells indexed by the two residues. At each settlement
after the first, advance both residues by one, using the protected
rotations in the [starting model](KIT_CARRIER.md). All four or five
visits pay 64 tickets apiece. Then the receiver can index the cell
corresponding to step 5, counting from zero, with its guessed sender
offset. A correct guess pays another 64. A wrong guess lands on the
already depleted step 2. This assumes no further joint step is
available. Letting the joined rotors advance once more would make
guessing unnecessary.

Write D = 1 for matching codes, −1 for opposite residues at the same
port and 0 for different ports. The two guesses for a sender pair pay
64 + 16D on average. This follows by enumerating the two independent
residues and the local priority coin. The home pair always pays 80.
Adding ordinary work on the receiver's four links gives the mean
receipt W in tickets. The table gives W/16.

| Allocation and polarity | Same code | Different port | Opposite residue |
|---|---:|---:|---:|
| S compatible | 86 | 85 | 84 |
| S incompatible | 84 | 83 | 82 |
| R either | 86 | 85 | 84 |

The score counts cells drawn. Agreement appears in the **derived**
means. No extra payment is made for matching a convention.

## Can these conventions spread?

Use a rare mutation contest with M ≥ 2 copies per district. Choose
a district uniformly and introduce one copy of a uniformly chosen
different type. Resolve this contest before introducing another.
Neighbours stay fixed. At a mixed encounter each side is equally
likely to try to copy over its rival. To succeed a parent must fund
one independent ticket request for **each** neighbour. Each request
uses a fresh two-district test with independent inputs, asks for a
uniform slot from 1 through 1536, and succeeds if that slot is covered
by the parent's receipt. This ceiling is four links times at most six
draws times 64. A receipt can wait for the others.

This separate funding rule is important. A single deployment with
shared signs across neighbours would not in general give a product.
If x and y are the resident and mutant products of incident table
entries, the upward to downward ratio is y/x, since all normalising
factors cancel. Solving the biased walk between zero and M copies by
summing its successive differences gives single-copy fixation

    F(x,y) = 1 / Σⱼ₌₀…ᴹ⁻¹ (x/y)ʲ,
    F(x,y) / F(y,x) = (y/x)ⁿ,    n = M − 1.

The stationary weight of a type assignment is the product of its
edge table entries to power n. Indeed after cancelling unchanged
edges, the detailed balance identity is xⁿ F(x,y) = yⁿ F(y,x).
Every type is accessible and failed invasions give self loops. This
law is for the chain at completed contests, without a claim about its
mixing time. The choice of district, opportunities for copying,
independent tests and the rare mutation limit are supplied.

On a tree the root type is uniform. For any parent, an outgoing
edge has one child with the same code, two at a different port and
one opposite, for each polarity. Each row sum is constant, including
on flipped edges. Summing from the leaves therefore gives independent
edge *categories* with probabilities proportional to these weights.
Polarity and code on the same edge need not be independent.

Write a,b,c,d,e for 86ⁿ,85ⁿ,84ⁿ,83ⁿ,82ⁿ respectively, using letters
here only for masses. Set T = a+2b+c and define

| Arm | Incompatible mass B | Total S₀ | Same-code mass U |
|---|---:|---:|---:|
| Sender | c+2d+e | T+B | a+c |
| Receiver | T | 2T | 2a |

With L edges the probabilities of universal consistency, consistency
for a fresh start, a single code and both universal consistency and
one code are respectively

    (T/S₀)ᴸ,   ((T+B/2)/S₀)ᴸ,   (U/S₀)ᴸ,   (a/S₀)ᴸ.

| 64 districts | M | One count for every start | One code | Both |
|---|---:|---:|---:|---:|
| Sender | 256 | 0.856507 | 0.001986 | 0.001700 |
| Sender | 512 | 0.999622 | 0.726686 | 0.726412 |
| Receiver | 512 | 2⁻⁶³ | 0.726686 | 0.726686 × 2⁻⁶³ |
| Receiver | 1024 | 2⁻⁶³ | 0.999199 | 0.999199 × 2⁻⁶³ |

Here is a separation that persists with increasing size. In the sender
arm take L = 2ᵏ edges and M = 1+40k. Then

    Pr(no universal count) ≤ 4 (4/5)ᵏ,
    Pr(one code)           ≤ 4 (4/5)ᵏ.

The leading relative weights for a polarity defect and a code defect
are (84/86)ⁿ and (85/86)ⁿ. Doubling the edge count while adding 40
copies contracts the first expected defect count and grows the second.
The Lean theorem `separation` proves the two bounds from the product
formulas. By a union bound, one common count with at least two
different codes has probability approaching one. At fixed M, by
contrast, even the chance of universal consistency goes to zero as
the tree grows. These are size comparisons, not stages of a trajectory.

## What if the wiring itself can change?

A fixed odd loop cannot be repaired by changing the district types.
Give each edge its own M copies of a two-way sign adapter and allow
a mutation that interchanges the two labels. The switch itself is a
permutation. Each competing adapter draws one fresh test on that
edge using a randomly chosen endpoint's receipt. Symmetry gives the
same table. If district and adapter contests are chosen with fixed
positive probabilities, the same balance proof applies to their joint
state. Copying still requires an external mechanism.

For a cycle of N districts, sum over each adapter's two orientations
given the district polarities. One agrees and one disagrees. The
common factor 2ᴺ for choices of district polarity cancels. Let A
and D be four-by-four code matrices with entries given by the
compatible and incompatible rows raised to n. Matrix multiplication
sums the intermediate codes around the cycle. With Z = tr((A+D)ᴺ),

    Pr(universal) = tr(Aᴺ)/Z,
    Pr(odd loop)  = (1 − tr((A−D)ᴺ)/Z)/2.

The second expression weights each defect by −1. Each polarity
appears twice in the loop, so defect parity equals flip parity.
A row with weights x for self, y for each other port and z for the
opposite has eigenvalues x+2y+z, x−2y+z, x−z, x−z by sums and
differences within each port. At N = 64 and M = 512 the sender
probability of odd parity is 0.000383684. In the receiver arm it is 1/2.

### Can an initially incompatible loop recover in finitely many attempts?

Freeze the district types at **any** assignment. In the sender arm
each adapter has lower and higher weights l and h with h−l = 2 and
h ≤ 86. Write p = F(l,h), q = F(h,l) and ρ = 42/43. Then

    p ≥ 1−l/h ≥ 1/43,     q/p = (l/h)ⁿ ≤ ρⁿ,      p+q ≤ 1.

The last inequality follows by keeping the first two terms of each
fixation denominator. With bⱼ the probability an adapter is wrong
after j local mutation proposals, regardless of its initial state,

    bⱼ₊₁ = (1−p−q)bⱼ + q,      bⱼ ≤ ρⁿ + ρʲ.

For 64 edges, M = 512 and 512 proposals per edge, failure anywhere
has probability at most 64(ρ⁵¹¹ + ρ⁵¹²) < 0.0008. **Success exceeds
99.92%** even from an odd loop. The proof uses no common order of
proposals across edges. Evaluate the state after the specified number
at each edge, with independent trials and no adaptive stopping.
Proposals can fail, and the number of individual copying attempts to
resolve one proposal is random. This is a bound at a checkpoint.
It does not imply permanent fixation.

The checker also calculates the special case of one initial defect
and identical codes after 400 proposals per edge on a 64-cycle.
For an initially bad edge the chance of being good is
p/(p+q) times (1−(1−p−q)⁴⁰⁰). For an initially good edge add
(1−p−q)⁴⁰⁰ to this expression. Multiplying over independent edges
gives 0.999535 for S and about 6.68 × 10⁻¹⁵ for R. The neutral
adapter in R changes by drift, with p = q = 1/M.

## What remains unresolved?

The geometry of the count uses posting signs. Each district can still
have four choices of its pair of independent bank residues. All 4ᴺ
initial choices give the same count test and ordinary gross receipts
at fixed signs. They can change arrival order and the final indexed
draws. This is extensive initial freedom. It does not establish an
attractor with extensive independent dynamics or indefinitely
regenerated private information.

The tests assume inherited districts, matched local strategy pairs,
ports and fresh prepared banks. They do not derive new clocks from a
timeless equilibrium. The local rotations and sign permutations are
reversible. The directed resource, replication, disposal of histories
and renewal are separate physical obligations. No entropy or heat
bound follows from the ticket ledger. The within-group waiting cost
in the previous contest is not charged to these equal-complexity
competitors. A joint contest allowing those strategies to be lost or
replaced could have a different outcome.

## Reproduction and verification

Run `python3 -B kit_relay.py` in this directory with Python 3.10 or
later and [kit_defer.py](kit_defer.py) from revision `94ba6f7fa`.
The Python checker counts maximal orders by memoising reachable
states, including all first preferences in 1,024 service cases.
It checks 104,448 small path and loop assignments and 331,776 balance
comparisons. It uses rationals and outward rounding for the 400-proposal
example. Floating point is used for display only.

From a Lean 4.36.0 project with mathlib at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, run
`lake env lean -DwarningAsError=true /path/to/KitRelay.lean`.
The 19 public theorems cover the path and parity tests, the terminal
queue formula, the two fuel tables, the balance algebra, the scale
inequalities and the adapter recurrence bound. The passage from legal
histories to terminal queues in general graphs, the copying protocol,
the stationary product law and the cycle trace calculation have written
arguments and finite checks. They have not been formalised end to end.
