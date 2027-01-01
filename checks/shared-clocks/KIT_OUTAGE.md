# Can hidden shortages select a shared clock without scheduling the sites?

[Lean](KitOutage.lean) · [Exact checks](kit_outage.py) · [Previous queue model](KIT_QUEUE.md)

Give four sites independent starting phases. A link can pay to choose
which neighbour goes first or rely on fixed wiring. No one scores
synchrony. The competitors divide the useful work they recover from
paired offers, less their own switching expenses.

**Changing only a four-site relationship reverses the winner.** In one
environment an even number of sites receive extra stock. In the other
an odd number do. Each environment is uniform on its eight possibilities.
Any three sites have exactly the same joint supply law in both environments.
The two best arrangements have the following expected net work, excluding
a common preparation return.

| Supply | Fixed alternating wiring | Local phase readers | Advantage of reading |
|---|---:|---:|---:|
| Even parity | 329/64 | 163/32 | −3/64 |
| Odd parity | 91/32 | 93/32 | +1/16 |
| Independent | 511/128 | 4 | +1/128 |

With probability t of the odd environment, the readers win precisely
for **t > 3/7**. The winner on either side beats all other layouts in
the stated five-choice game. The winning readers establish a consistent
count from every initial phase assignment. The best fixed wiring can
leave a two-count discrepancy around the loop.

There is no sequence of random attempts here. The completed work is
independent of the order in which permitted exchanges happen. We still
choose a boundary with stock to spend and a direction in which to use it.

## The physical and accounting assumptions

Keep the signs, one-slot queues and paired fuel cells of the
[earlier game](KIT_QUEUE.md). Write pᵢ for site i's first binary sign.
Each post flips its sign for the next post. Local indices start at zero
for the preparation offer. The label k below counts subsequent posts
at that site only. All links use the same raw response to a disturbed
sign. At a matched settlement each endpoint of sign x gets one unit.
It commands a swap if x XOR z is one, with independent disturbances
of probability 1/4. A swap costs 1/4. The two residual signs agree,
so the two-unit cell returns to the draw port. Net pair work is 15/8
in expectation for x = 0 and 13/8 for x = 1.

An edge with equal first signs settles them and starts empty. Otherwise
it leaves one pending offer and skips the opposite one. Each link
chooses its own rule. Use qᵢ = +1 for a pending offer from i to i+1,
−1 for the opposite direction and zero for an empty link.

| Rule at a disagreement | Action |
|---|---|
| Fixed left or fixed right | Always keep that end. Either wiring is free. |
| Free | Leave an independent fair switch in its starting position. |
| Read zero or read one | Keep the end showing the selected sign. Pay 1/4 only if the fair switch moves. |

The mismatch test and the signs at both ends are available locally.
A reader incurs the expected fee (1/2)(1/2)(1/4) = 1/16 per link,
since the starting signs and the initial switch positions are independent
fair bits. Fixed layouts may be chosen jointly in advance, including an
alternating pattern around the ring. Fixed wiring gets no information
about the actual signs. All five choices have the same preparation
settlements on agreeing edges. We omit those common receipts. The
preparation can be described by edge conditions with no central sweep.
Each post needs both incident links to be prepared.

Each site has a finite number of extra posts available. Posting uses one
unit of that stock and supplies one offer to each neighbour. The only
legal change at i, with a = qᵢ₋₁ and b = qᵢ, is

    (a,b) → (a−1,b+1)     if a ≥ 0 and b ≤ 0 and stock remains.

It settles one pair for a = 1 and one for b = −1. In particular (0,0)
can post into two empty slots, settling nothing. No omissions are allowed
after setup. Unused offers get no credit. Every execution runs until no
such change is possible. Sites need neither a timer nor a random turn.

The change is invertible given its site and the paired records, including
the starting switch setting, skipped inputs, used stock and swap controls.
Allowing both moves and their inverses freely would permit indefinite
backtracking. Only the stock-consuming orientation enters the yield
calculation. The stock limits access to fresh fuel cells. This is a
resource model with stated prices, not a derivation of those prices or
a closed thermal cycle.

## Why every legal order gives the same result

Let xᵢ count posts already made and Lᵢ be initial stock. The current
queue is qᵢ+xᵢ−xᵢ₊₁. A feasible vector of post counts satisfies

    0 ≤ xᵢ ≤ Lᵢ,
    xᵢ ≤ xᵢ₊₁ + 1−qᵢ,     xᵢ₊₁ ≤ xᵢ + 1+qᵢ.

View the two constants as costs of directed steps. Let d(i,j) be the
least path cost from i to j. The greatest feasible vector is

    mᵢ = minⱼ (Lⱼ + d(i,j)).

Every path bounds xᵢ by its cost plus the stock at its end. The minimum
itself satisfies the inequalities by extending paths by one step.

If xᵢ < mᵢ but i cannot post, a neighbour j must be blocking it at
equality. Then xⱼ < mⱼ too. Following blockers can cycle only on
zero-cost edges. On a ring that requires all q equal to +1 or all
equal to −1. Those two starts are jammed even if every site has stock.
In all other cases a short site can advance. Finite stock ensures every
maximal run ends at m. Lean's `advance` uses a decreasing rank along
zero-cost dependencies as the acyclicity witness.

Link i settles the minimum of mᵢ plus any left pending offer and mᵢ₊₁
plus any right pending offer. The two local streams pair in order.
Both the number and the signs of the settlements are fixed. With noise
indexed by link and pair, even their realised payments are independent
of the interleaving. This fact relies on offering both ends together and
having no timeouts, discretionary skips or side effects on later signs.

## The count that emerges

A left post k pairs with the right post k+qᵢ whenever both exist.
A joint row index k−hᵢ therefore needs hᵢ₊₁ = hᵢ+qᵢ. A closed assignment
exists exactly when H = sum qᵢ is zero. The two neighbouring prerequisites
of a post in row t belong to row t−1 when present. This reconstructs
layers of a partial order. Posts on one layer need not be simultaneous.

If every link keeps the end showing zero then qᵢ = pᵢ₊₁−pᵢ. We can use
hᵢ = pᵢ. Every post in row t shows the same sign, t modulo two, starting
from independent phases. For four extra posts everywhere, rows 1, 2
and 3 are complete for every start. More stock permits more rows. The
[paired disturbance argument](KIT_QUEUE.md#the-same-corrections-carry-private-change)
can run on these rows because the stock decisions do not inspect the
disturbances. Producing a durable record of those marks still requires
the specified recording rule.

By contrast, fixed directions +,−,+,− applied to first signs 0,1,1,0
leave q = (1,0,1,0). Every settled pair agrees, yet H = 2. Local
agreement does not guarantee consistent row numbering.

## A shortage tests the whole loop

For an n-cycle let one site have zero extra stock and give the others
at least 2n each. This suffices because the path bound from the depleted
site caps every other count. Cut the ring at that site. For multiple
depleted sites apply the same argument on each intervening arc.

In one arc of length l, let S be the sum of its queue entries, Z the
number of empty queues, e = (l+S) modulo two and

    T = sum over i = 0,...,l−1 of (l−1−2i) qᵢ,
    V = l² − S² + 2T.

Each post reduces V by four. Thinking of qᵢ+1 as the load in a box of
capacity two, a post moves one unit right. At rest the empty boxes
precede the full ones, with at most one partially full box between.
Exactly e queues then have qᵢ = 0 and V = e. Thus the total posts P
and settled pairs R satisfy

    4P = V − e,       4R = V + e − 2Z.

The second identity counts two new offers per post plus the change in
pending offers. Lean proves both identities for arbitrary valid lists
and every maximal sequence, including the existence of a finish.

For a uniformly located single shortage, the mean of T is zero because
each queue appears in every position. If k links initially disagree,
then H is even and

    E[P] = floor(n²/4) − H²/4,
    E[R] = floor(n²/4) − H²/4 + k/2 − floor(n/2).

For the same initial disagreements, a two-count slip costs exactly one
settled pair on average. This counts gross exchanges. The sign-sensitive
net work is calculated separately below.

Several shortages can distinguish two zero-winding starts. Compare
(1,1,−1,−1) and (1,−1,1,−1) with depleted sites 0 and 2. The first
settles zero pairs. The second settles four, or zero with all arrows
reversed. For each arc, pairing a start with its sign reversal cancels
T. At fixed disagreement locations, S has fixed parity, so the best
paired yield minimises S². Alternating the nonzero queue directions
around the ring attains |S| ≤ 1 on every arc at once. If two consecutive
nonzero directions agree, a cut isolating just those two shows a strict
loss under this paired comparison. A single specified cut can favour
one orientation. The tilt term matters.

## Which strategy wins the four-site contest?

Draw the starting phases independently of the stock. Each funded site
has four extra posts and each unfunded site has zero. Draw stock
uniformly conditional on either parity of the number funded. For every
assignment to any three sites, exactly one choice of the remaining bit
has the requested parity. Thus even an arbitrary mixture preserves the
uniform law on every triple.

Enumerating all 5⁴ link layouts gives the table at the top. For odd
probability t, the all-read-zero margin over alternating wiring is
(7t−3)/64. Checking all competitors at 0, 3/7 and 1 suffices because
each payoff is affine in t. The only maximisers at the crossing are
the readers and the two rotations of alternating wiring. Randomising
over layouts before seeing the inputs cannot beat that envelope.

The advantage comes from partial service. With all four sites funded
both leaders earn 28 units before switch expenses. With none funded
both earn zero. Conditional on a mixture of funded and unfunded sites
under independent stock, the readers win by 5/112 after expenses.
**The resource advantage occurs when a complete fresh row using a new
post at every site is impossible.** Selection favours a rule capable
of keeping a common count even when exploiting that full count is
unnecessary for the task.

The margin is small. Replace the independent stock draw with probability
c by one shared fair draw for all four sites. This preserves each
individual supply law. The net margin becomes (1−33c)/128. At c > 1/33
fixed alternating wiring beats the readers. Charging for every
disagreement instead of every physical change also reverses their
ranking. An additional reading fee above 1/512 per link erases the
independent-stock lead.

### What does this share with the transfer game?

The four-report calculation
varies errors across three successive ticks. Here the four bits are
spatially distributed stock, with no sequence of attempted posts.
Both models admit the same diagnostic. Average out everything except
the four bits and call the resulting payoff difference D. Under the
uniform law put

    μ = E[D],    γ = E[D (−1)^(sum of bits)].

The even and odd margins are μ+γ and μ−γ. Thus their signs differ
strictly exactly when |γ| > |μ|. A sum of terms each missing any one
of the four inputs has γ = 0 by pairing opposite values of that input.
For the clock contest μ = 1/128 and γ = −7/128. For the three-tick
report contest compare sending on zero with sending on zero or one.
The reported margins at a tenth clean trials are 1.775 and −1.375
surviving starts, giving a midpoint 0.2 and half-difference 1.575.
The common clean component shifts the midpoint and scales the noisy
contrast by 0.9. The reported two-tick control has zero fourth-order
contrast. This comparison uses the counts in the linked note. We
have not independently verified the transfer experiment.

## When can individual costs coexist with population success?

Use independent stock. Compare the read-zero rule with independent free
switches. This is a two-type inheritance calculation. Jointly prewired
teams remain a separate group competitor. Each of the four link owners
shares a quarter of the ring's return before paying its own fee. A common
reserve greater than 1/4 ensures positive fitness and cancels from
differences. Copying is proportional to expected net receipts plus
reserve, with faithful transmission and fresh preparations.

| Readers on the four links | Gross work × 2,048 |
|---|---:|
| None | 7,560 |
| One | 7,607 |
| Two adjacent | 7,934 |
| Two opposite | 7,598 |
| Three | 8,206 |
| Four | 8,704 |

At reader frequency f with three independently sampled partners, the
expected additional gross work from a focal reader, in table units, is

    M(f) = 47 + 504f + 3f² − 56f³.

Its personal advantage is M(f)/8192 − 1/16. Since M(f) ≤ 498 this
is strictly negative even near fixation. This is an average over
partners. Joining two opposite readers can pay individually by 3/256.

All-reader groups earn 79/256 more than all-free groups after fees.
Suppose a fraction u of groups copy one sampled founder into all four
roles. The rest draw four founders independently at frequency f.
Both modes preserve the marginal type frequency at assembly. The
expected fitness difference between readers and free riders is

    Δ = u(79/1024) + (1−u)(M(f)−512)/8192.

The rare-type limit is positive exactly when u > 465/1097 (42.39%).
At or above this threshold every positive interior frequency increases
under proportional copying. Continuity and strictly positive fitness
then force convergence to fixation. A resident population has a strict
advantage near fixation for u > 7/323. No mutation or spontaneous
appearance from zero frequency is claimed. With a general mean charge
per disagreement, the interval (249/2048, 33/256) gives both a strict
individual disadvantage under random grouping and a win over the best
fixed wiring. The physical change rule above charges 1/8 on average
per disagreement.

## Verification and scope

Run `python3 -B kit_outage.py` and check `KitOutage.lean` with Mathlib.
The exact checker traverses every legal continuation with memoisation.
It compares terminal receipts with an independent shortest-path and
ordered-pair calculation. It covers 29,523 valid arcs through length
nine, 1,633 ring starts and 166,263 nonempty shortage masks through
seven sites, 625 layouts with 160,000 phase and stock cases, 7,874
distinct four-site states, and 10,403 frequency and assortment checks.

The 36 Lean theorems cover the arc dynamics, exact work counts, paired
and averaged identities, count closure, progress under acyclic zero-cost
constraints, parity completion, and payoff and invasion comparisons
given the table. The geometry of the cut, the probability model,
the table enumeration, the interpretation of the switches and the
population limit are separate arguments. The experiment supplies
finite local stock, alternating binary strokes, access to signs, copying,
group boundaries and a stock-consuming direction. It establishes neither
a universal arrow nor an autonomous origin of the first oscillator.
