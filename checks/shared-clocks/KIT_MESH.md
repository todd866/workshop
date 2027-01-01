# Can a shared clock core form without a supplied network?

[Lean lemmas](KitMesh.lean) · [Exact checks](kit_mesh.py) · [Previous four-link experiment](KIT_JOINT.md) · [Posting rule](KIT_OUTAGE.md)

A group can gain from a change that costs one member. Once the change
has spread, a new member maximising **only its own return** adopts the
group's convention. Its private rotor keeps turning independently of
the incoming kicks. The objective pays for fuel recovered. It gives
no reward for matching phases, having a common count or forming a group.

For N ≥ 6, every optimal pure design in this model has a core of N−2
sites whose paired posts always admit a common integer count. The other
two sites still complete **every** exchange. At N = 100 the probability
that all sites admit a count is about 2.85 × 10⁻¹³. Requiring a count
on every start sacrifices just 0.6491% of optimal expected net work.

This is an optimisation result, an invasion result for entrants and a
constructive route through group competition. It does not establish
convergence from every initial population. The starting energy gradient,
a reversible local rule, local posting direction and the criteria for
copying or accepting designs are inputs. There is no common tick.

## What competes?

Each of N sites chooses one rotor size in {1,2,3,4}, shared across its
ports. Any subset of unordered pairs may be connected. There are no
given classes, leaders, port priorities or allowable neighbours. Degrees
can grow with N. Every **potential** pair has the same prepared 4 by 4
array of fuel cells, two units each, even if idle. Unused cells remain
full. A link costs 21/2 per trial. We compare expected gross receipts
minus expenses, with reserves to cover bad trials. These are model
prices. No heat bound or physical conversion factor is assumed.

Each site offers an independent fair sign p and alternates on its own
next five posts. Equal first signs settle immediately. On disagreement
one offer stays, the other is skipped. A gate is fixed before the trial.

* D leaves an independent fair latch alone.
* C₀ or C₁ keeps the indicated sign and pays 1/4 if the latch must move.
  Each has expected expense 1/16 including agreements.

There is no free access to a named end, a rotor size or a shared
random seed at the gate. The designer may specify a different gate
for every link. A skipped offer and the old switch state can be kept
in the environment. The model charges the move even if it can be undone.

Let qᵢⱼ be +1 for an initial pending offer from i to j, −1 in reverse
and zero otherwise. After xᵢ extra posts at i its current value is
qᵢⱼ + xᵢ − xⱼ. A post at i requires xᵢ < 5 and all its outgoing
values ≤ 0. A post increments xᵢ, settling every incident incoming
offer and otherwise leaving an outgoing one. Any maximal legal order
is allowed. The local move is reversible with the receipts, counters
and identity of the move retained. Fresh stock and empty collectors
supply the asymmetry. The accounting does not show how to prepare them.

A directed cycle of initial +1 entries freezes all its members. None
can be the first to post. Conversely if there is no cycle, the uniform
target of five posts is achieved. Apply [KitJoint.uniform_finish](KitJoint.lean)
with cost 1−qᵢⱼ and a topological rank decreasing along +1 entries.
More generally the terminal counts are unique. Each legal post stays
componentwise below any terminal vector y by induction. At a first
crossing, xᵢ = yᵢ < 5 and a neighbour that blocks i at y would already
block it at x. Compare two terminal vectors in both directions.

A **common count** means hⱼ−hᵢ = qᵢⱼ on each link in the chosen
subnetwork. Starting with post zero, post k at i pairs with k+qᵢⱼ at j
when both are served. They have the same row k−hᵢ. In a C₀ region
hᵢ = pᵢ works, and in C₁ use −pᵢ. Sites there can label their own
rows with one initial bit and a local counter. A count identifies
matching events and their order. It specifies neither simultaneity
nor durations. Five posts bound this experiment. The same offsets
work for any uniform stock, while the economic optimum may change.

## Why protect private rotation?

Each port starts at a uniform residue of its site's size, independent
across sites and of signs and latches. Copies at one site may start
together. A settlement swaps the contents of the addressed pair of
residues into a fresh empty collector. A revisit earns zero. The first
visit uses the starting residues. For later visits both ends apply

    q' = 1 + Rₓ(R꜀(q)) mod m,    R₀(q) = q, R₁(q) = −q.

Here q is a rotor position, x the incoming settled sign and c one
command shared by that pair. Each step permutes positions. A blind
controller has any preset five commands. A sensor costing 1/16 can
choose the tape from the first settled sign. Neither controller reads
positions, skips, scheduling, settlement counts in advance or extra
side information. There are no additional translations.

Settled signs alternate. Predicting x and setting c = x leaves both
rotors advancing by one. Sizes 3 paired with 2 or 4 have joint period
at least six. Full service then earns two units on each of five or
six visits, mean 11. This uses different periods and works at **all**
starting offsets. In particular, even one independent offset per site
leaves at least 2ᴺ internal starts for the same sign and pairing record.
A full record of collector addresses could expose these offsets. This
is retained state diversity, without a claim of N independent frequencies.

A blind tape loses at least 1/2 in mean gross receipts compared with
the ceiling. On equal starts 00 and 11 its mismatch words complement
one another. A pair of consecutive mismatches returns both rotors to
their earlier positions. If neither word has such a pair, the first
four entries alternate and give a four-step return. See
[KitInvasion.blind_pair](KitInvasion.lean) applied to the product group.
If service stops short the loss is already present. At least one of
the two starts, of probability 1/4, loses two units. Even for a sensing
tape, any error lies in an adjacent pair of steps. Two errors give a
return. A single error in that pair makes the composition fix either
zero or one on both rotors. Every prefix permutes the starting offsets,
so a positive fraction revisit. Both first signs occur with six visits
under full service. Thus attaining the ceiling requires correct prediction.

Other pairs lose money even with an arbitrary allowed tape. A size-one
end limits visits to four fresh cells. For (3,3), equality of the initial
positions has probability 1/3 and is preserved, giving at most three
cells in that case. For two sizes in {2,4}, initial agreement modulo
the smaller has probability at least 1/4 and is preserved, leaving at
most four addresses. Else the mean number is at most 5.5 since the
offsets are independent of the signs. Gross receipts are at most
2(4/4 + 3 × 5.5/4) = 41/4 in the latter case and at most 28/3 for
(3,3). All fall below 21/2. Such links cannot raise the service ceiling
on any productive link or rescue a directed cycle.

## Which connections pay?

Write a for the number of threes and b for the number of twos or
fours. Type one is outside both. Productive candidates form an a by b
rectangle. Work below is in **units of 1/32**. A paid gate with
prediction and full service earns 12 after all charges. D saves 2.

A present square is risky if its four gates can retain a checkerboard
of signs. Three D corners allow this for any fourth gate. With
probability 1/8 both rows start with one sign and both columns with
the other. A checkerboard then gives a directed cycle. With at most
three D gates the conditional chance is at least 1/8, and four D gates
allow two of sixteen outcomes. Each edge in such a square therefore
loses at least 10/64 = 5/32 in mean gross work. Choose one witness
square per exposed edge. Linearity of expectation avoids double
counting losses on an edge. No independence of jams is needed.
The blind-tape loss above occurs on agreements and can separately
pay for the missing sensor in the upper bound.

Let H count absent productive links, T count present links in one or
more risky squares and F count D links outside every risky square.
Overcredit every risky link with the saving from D. Then

    32 E[net productive work] ≤ 12(ab−H) + 2(F+T) − 5T.

Two rows sharing a safe D can only have further safe D entries where
the other row has holes. Otherwise three free corners can complete a
cycle. Remove the shorter of two such rows. Its safe count is at most
one plus its holes. If no two rows overlap, the safe count is at most b.
Induction gives F ≤ a+b+H. Hence any H ≥ 1 falls strictly short of
12ab + 2(a+b−2). With no holes and a,b ≥ 2 the sharp bound is
F ≤ a+b−2. In the graph of safe D edges, any row or column of degree
at least two has only degree-one neighbours. The components are stars
or isolates and at least two components are necessary. Equality for
a,b ≥ 3 forces two stars covering all vertices, one centred on each side.
These are the counting and equality arguments in [KitMesh.lean](KitMesh.lean).

## What does every winner look like?

For a,b ≥ 3 the full upper bound requires T = 0 and equality in the
star count. Call the two centres pivots. Every ordinary-to-ordinary
gate must be opposite the pivot-to-pivot gate, since the other two
corners are D. Up to a global exchange of signs the only pattern is

| | Pivot column | Every ordinary column |
|---|---|---|
| Pivot row | C₁ | D |
| Every ordinary row | D | C₀ |

No square can form a checkerboard. A longer directed cycle alternates
site signs, so all rows on it have one sign and columns the other.
Every chord across classes is present and oriented. A chord of a
shortest cycle of length above four would shorten it in one direction.
Thus the pattern serves all links. Its predicted return attains the
bound. There are 2ab pure gate layouts for fixed labelled classes.

When the smaller side has size at most one, the bound 14(N−1) is
strictly beaten by even the two-star construction with a split of
2 and N−2 for N ≥ 6. Otherwise adding an isolated site to a class
increases the bound. Moving a member from the larger class to the
smaller increases ab until their sizes differ by at most one. The
balanced layout attains the resulting maximum

    32 E[net work] = 12 floor(N²/4) + 2(N−2).

The conclusion is robust to replacing 21/2 by a link price strictly
between 41/4 and 171/16. The paid baseline then exceeds 6 in these
units, enough to cover the maximum savings from a first hole and each
further hole. The two-class split follows from the rotor menu, trial
length and prices. It is not a selection theorem for primes.

## Can it form and spread?

**Group formation.** Start with mixed pairs, each using a D gate and a
predictor. The expected surplus of one such pair is 14 units. Permit
two mixed groups to combine and reconsider their gates. For sizes
(m,n) and (r,s) their combined prior return is at most
12(mn+rs)+2(m+n+r+s), including groups with one site on a side.
The two-star layout on their union earns at least 12(ms+rn)−4 more.
Even charging two units per existing gate in the smaller rectangle
can be covered because ms+rn ≥ 2√(mnrs) ≥ 2 min(mn,rs).
For that reconfiguration claim, take two *existing two-star layouts*,
keep the larger one's pivots, and relabel the smaller as ordinary.
For arbitrary prior layouts the gain comparison allows free rewiring.

**A local barrier.** Take one full D row and all other entries C₀.
This serves everything. At fixed classes, full graph and predictors,
no strict improvement is possible by changing one or two gates.
Increasing the number of free gates in two edits must leave that row
free. Any extra D then exposes a square, costing at least 20 units
against at most four saved. Three edits suffice. Pay for C₁ on one
entry of the free row and release two C₀ gates in that column to D.
This restricts the choices of the safe two-star construction and
therefore serves all links. One owner loses two units, two owners
gain two each. Total gain is two. Free the rest of that column one
gate at a time for further gains. In a 3 by 3 group the three edits
already finish the job. Starting with uniformly paid C₀ gates, the
first free row itself can be built by strictly profitable single edits.

**Individual recruitment.** Freeze an optimal group with a,b ≥ 3.
An outsider owns the revenue and pays the costs of its own new links
only. It may choose either productive class, any subset of links and
any gates or tapes. Against b opposite sites its expected net is at
most 12b+2. Two safe D choices would make three free corners with
the old pivot row, which has only one paid entry. So F ≤ 1 on this
new row. The same loss argument, counting only its own exposed links,
forces zero holes, zero risk and one free link at equality. A free
link to an ordinary column would give three D corners with any other
ordinary column and the pivot row. The free link must go to the pivot.
All other gates must oppose the pivot-to-pivot choice. This is exactly
the extension as an ordinary core member. It achieves the bound.

Thus an entrant strictly prefers the smaller class when the sizes
differ, with either choice optimal at a tie. A balanced seed stays
balanced, the original pivots need no changes, and the core gains one
member per entrant. The gate row is forced for a given class. Either
size on the {2,4} side remains available. See `recruit_cost` and
`inherited_row` in Lean. The recruitment rule assumes access to the
expected returns of alternatives, or competition among those alternatives.
It specifies no leader or instruction to copy the incumbent convention.
A path of profitable changes and a best response are weaker than a
fixation or learning theorem for a noisy, finite population.

## How often is the count universal?

Take the core as C₀, so hᵢ = pᵢ there up to translation. A spoke to
pivot z requires either h_z = p_z or h_z = 2−3p_z. The latter occurs
on a disagreement with the reverse latch, with probability 1/4.
Conditional on the pivot bit these demands are independent over
ordinary neighbours. Thus a pivot with k neighbours fits precisely
when all demands coincide, with probability

    A(k) = (3/4)^k + (1/4)^k.

The two tests use disjoint random inputs. Given success, each h_z+p_z
is independently zero or two with equal probability. The C₁ link
requires these sums to agree. Write u = A(a−1), v = A(b−1). The
largest subset admitting offsets on its induced links has distribution

| Sites | Probability |
|---|---|
| N | uv/2 |
| N−1 | u+v−3uv/2 |
| N−2 | (1−u)(1−v) |

Indeed, either compatible pivot extends the core. Any deletion of
one site leaves at least one pivot with all its ordinary neighbours,
and the remaining ordinary core is connected. When neither fits,
no choice of a single deletion succeeds. The probability for all N
lies between (3/4)^(N−2)/2 and 2(3/4)^(N−2).

**The price of a guarantee.** In a full rectangle, universal consistency
for every start forces a uniform paid sign. To see why, put a lone
minority sign at one corner vertex of a square. Its two incident
links must have the same preference because the other two differences
are zero. Repeat at every vertex. Any D on a present square spoils
the guarantee. Even with holes, a D belongs to (a−1)(b−1) potential
squares, each with a hole. Each hole belongs to as many squares and
covers at most three free incidences per square. Hence at most 3H
free gates are possible. Sacrificing links loses more than it saves.
Small classes are again dominated. The best guaranteed score is
12 floor(N²/4), a loss of (N−2)/16 in original work units.

## Where does the argument fail?

* If every link may retain the size-three end on disagreement for free,
  all pending edges point from the same side. There are no jams. This
  beats the optimum above and need not give a count. For example,
  q on two rows can be (1,0) and (0,1). Named endpoint preferences
  are an extra resource in this comparison.
* The anonymous gate result extends in **value** to independent random
  tables using the fair latch and a fresh fair socket orientation. If
  r is the chance to keep zero on disagreement, the move probability
  is at least |r−1/2|. The same output distribution is obtained by
  choosing the favoured paid gate with probability |2r−1| and D
  otherwise. The latter costs no more. Condition on all independent
  gate choices to bound the mean by the pure optimum. Correlated
  wiring, timing information or position feedback require new bounds.
* The resource scales with potential contacts. A fixed per-site budget,
  geometry, failures of prediction or a depleted reservoir can change
  the result. The input signs already alternate locally. Persistence
  of a convention over recruitment is distinct from generating local
  oscillations or a thermodynamic arrow from an unordered substrate.

## What was checked?

[KitMesh.lean](KitMesh.lean) contains 27 checked statements. These
cover finite counting, equality structure, gate constraints, scalar
payoff comparisons, recruitment, spoke identities and probability
bounds. The fuel reduction, stochastic interpretation, cycle argument,
assembly path, three-edit barrier and complete optimisation proof above
include analytic steps outside Lean. Use Lean 4.36.0 with mathlib
fc4f59e577fe and the local [KitOutage](KitOutage.lean) and
[KitInvasion](KitInvasion.lean) imports available.

Run `python3 -B kit_mesh.py` from this directory. The checks cover
6,400 paired trajectories, all 262,144 layouts on a fixed 3 by 3
partition including holes, and 43,648 candidate entrant rows. The
layout search evaluates the proved upper bound and checks its tight
cases using the actual queues. It does not simulate every losing layout.
All 18 maximisers serve every start in both tested posting orders.
The 18,432 starts give universal probability 25/128 and probability
9/64 for exactly four compatible sites. Extra checks cover 3 by 4,
4 by 4 and 3 by 5. The arbitrary-size claims use the arguments above.
