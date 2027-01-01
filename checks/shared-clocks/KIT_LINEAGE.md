# Can local spending tell a population whom to copy as a shared clock spreads?

[Lean lemmas](KitLineage.lean) · [Exact checks](kit_lineage.py) · [Network and fuel rules](KIT_MESH.md)

**The member earning the most is the worst one to duplicate.** In
the [two-star network](KIT_MESH.md), that member profits from occupying
a unique position. Duplicating it can freeze its own offspring.
An ordinary member earns less but passes on a working arrangement.

A sender sees only the number of switches it paid to move during one
deployment. A receiver gets one bit and can authorise or decline a
copy. Neither sees its expected payoff, a role label or the rest of the
network. The two tables are inherited together. Among *all* such tables,
maximising the expected fuel of the new branch gives these decisions on
a square network with b partners per site.

| Partners b | When to copy |
|---|---|
| 3 to 6 | Always |
| 7 to 12 | After at least one payment |
| 13 or more | After at least two payments |

The last rule adds only ordinary sites. They inherit the clock core's
convention and keep their own rotor offsets. No site has to identify
the core. The bit explains **when to copy**. A separate channel has
to transfer the wiring itself.

## What was selected?

We also let the sender and receiver tables compete on realised receipts.
For a 13 by 13 network there are 8,192 possible sender tables and four
receivers. Only two of these 32,768 codes maximise expected return.
They give the signal opposite meanings. A much larger family avoids
copying the vulnerable role while sometimes allowing growth.

The rows below are stationary probabilities across independently evolving
populations under the rare-mutation contest defined below. M counts
carriers of a decision rule. The physical trial always has 13 partners.

| M | Excludes both risky records and sometimes copies | Exact optimum | Jam per opportunity | Mean net work | After shuffling receivers |
|---:|---:|---:|---:|---:|---:|
| 1 | 12.494% | 0.0061% | 1.20931% | 0.9627 | 0.9627 |
| 1,000 | 63.596% | 0.9163% | 0.22024% | 3.7183 | 0.9628 |
| 10,000 | 99.625% | 4.3804% | 0.002268% | 3.8298 | 0.9627 |

The high probability concerns a behaviour shared by many codes. Even
at M = 10,000 most tables differ from the optimum on some records.
At M = 1 there is no within-population selection. Increasing M can
reduce the frequency of copying ordinary sites too, because occasionally
they produce an ambiguous record.

For each input, across the stationary ensemble the transmitted bit
is exactly fair. Complement every sender output and exchange the two
decoder entries. This preserves every realised action, fitness and
stationary weight. Randomly taking a receiver from an independent
population keeps both marginal distributions. Now acceptance is
independent of expenditure, with probability the average fraction of
ones in the decoder. Multiplying that fraction by the always-copy
return gives the last column. The pairing carries functional information
that the pooled signal frequencies omit. There is no claim that the
bit is uninformative *within* a given code.

## Physical experiment

Keep the prepared fuel cells, independent first signs, five subsequent
posts, gate costs, predictive controllers and full bipartite layout of
[KIT_MESH](KIT_MESH.md). Rows have size three, columns size two or four.
Transpose for a new column. There are a existing rows and b columns,
both at least three. Call the exceptional row and column pivots.
Ordinary-to-ordinary links keep sign zero, the two pivots keep one
between them, and all remaining links use independent fair switches D.
Exchanging both sign names changes no conclusion.

1. Select a uniform row as donor. During a fresh deployment count d,
   the number of its links that actually pay to move a switch. The
   sender can read that local tally. No trial ever moves a gate twice.
2. Send one bit. If the receiver declines, no new link opens and
   incremental return is zero. If it accepts, retain the donor and
   add one copy of its gate choices, including which gates are D.
   Physical signs, latches, fuel and rotor positions start afresh for
   this second deployment. Nothing is copied from its future inputs.
3. Count **only the new row's** fuel less its own link, sensor and
   switch costs. No bonus for a shared count or penalty for jamming
   other people is added. Resident operation is common to all decisions.
   The contest evaluates prospective copies on separate fresh networks.
   Actual expansion below uses the resulting rule.

The bank, allowed moves, type of controller, paired inheritance,
uniform draw and access to an outside option are supplied. The sender
does not get to inspect the template it can cause to be copied. Both
the 13-input table and smaller tables are decision spaces. A two-mark
threshold itself can run with a saturating counter. Additional costs of
transfer, storage and classification are omitted. The fully informed
alternative would copy only an ordinary donor for b ≥ 5.

## Why a successful donor can have unsuccessful children

Use units of 1/32 work until stated otherwise. At full service a link
earns 12 with a paid gate or 14 with D. The ordinary and pivot donor
returns are therefore

    O = 12b + 2                  P = 14b − 2.

Copying an ordinary row extends the same two-star layout, so it earns O
for every b **in expectation**. The new pivot copy creates a second
exceptional row. Any jam has a shortest directed cycle of length four.
Signs alternate on the cycle, and a chord across the two classes
would otherwise give a shorter one. Deleting either pivot row leaves
a safe layout. A cycle must therefore use both of them. The pivot
column has identical paid choices for both and cannot complete the
cycle. The two pivot rows need the same initial sign, probability 1/2.

Conditional on that match, each ordinary column independently gives
a directed path from one pivot row to the other with probability 1/8
in each direction. Its sign must disagree and its two latches must
point the right way. Both directions must occur somewhere. Thus

    J(b) = [1 − 2(7/8)^(b−1) + (3/4)^(b−1)] / 2.

**What can still settle in a jam?** Both pivot rows make zero extra
posts. An initial agreement has already settled. A disagreement can
pay the new row at most once, when the column receives pending offers
from both pivots. If the two directions differ the column lies on a
cycle and cannot post. If both point towards the column, it can post
at least once.

To verify the last assertion, a site stuck at zero posts must follow
an initial outgoing pending edge to another zero site, hence reach a
cycle. An ordinary column receiving from both pivots either starts
with one and has no outgoing edge, or starts with zero and can point
only to ordinary rows starting with one. Such rows can point only to
the pivot column starting with zero. That column cannot point to either
pivot because their common sign is one. It can point only to ordinary
rows starting with one. These cannot form a cycle with just one column.
The same argument covers the pivot column receiving from both pivots.

Each jam therefore loses five visits per link except for those later
receipts. In a jam the pivot column receives from both with probability
1/4 by sign symmetry. For a given ordinary column to receive from
both and a jam to occur, the other columns must give both path
directions. The joint probability is J(b−1)/8. Accounting for two
units per visit gives the exact expected loss in original units and
the pivot child's expected return in tickets

    L = (10b − 1/2) J(b) − (b−1) J(b−1)/4
    C = P − 32 L.

In particular C < O < P for b ≥ 3. A simple bound already gives the
strict reversal. Each jam loses at least eight units per link and
J(b) ≥ 1/64. The exact loss matters for the policy boundaries.

## How much evidence justifies a copy?

A paid gate moves with probability 1/4. Conditional on the donor's
initial sign these events are independent across opposite sites and
have the same probability for either sign. Thus d has a binomial law
with b−1 trials for an ordinary donor and one trial for a pivot.

For d = 0 or 1 the posterior odds of an ordinary donor against a pivot
and the conditional return of an accepted copy are

    R(d) = (a−1)(b−1)^d (3/4)^(b−2)
    E[return | d, accept] = [C + R(d) O] / [1 + R(d)].

Every d ≥ 2 certifies an ordinary donor. Each reachable input contributes
independently to expected return, and a one-bit channel can implement
every binary acceptance table. For a = b the signs give the opening
table. The near-boundary values below are in original work units.

| Partners | Zero payments | One payment |
|---:|---:|---:|
| 6 | +0.007452 | +1.644531 |
| 7 | −1.138004 | +1.715857 |
| 12 | −16.069050 | +0.286583 |
| 13 | −21.049141 | −0.591730 |

Lean checks the signs through 13 and controls the entire tail.
For b ≥ 14 and a ≤ b+1, both odds are at most
b(b−1)(3/4)^(b−2) ≤ 29/5 and J(b) ≥ 1/3. Substitution of the
eight-unit loss bound is enough. At (a,b) = (14,13) direct substitution
also gives rejection of both ambiguous records.

**Sensitivity.** The price of a signal matters. At 13 by 13, charging
between 1.9 and 2 original work units per opportunity crosses the
break-even point against the best constant action. If the charged
cost is fixed regardless of the answer, a smaller cost favours the
code. This comparison gives constant actions free operation of their
decision layer. Extremely uneven donor pools change the optimal rule.
At (1000,13) a single payment is profitable again. Reusing the same
random latches for parent and child would invalidate the independence
step. A direct pivot label or permission to redesign the template
would change the decision problem.

## Can selection find the rule without an expected-value oracle?

Give each carrier a Boolean encoder of d and two Boolean decoder
entries. A population initially using a single code occasionally
receives a one-bit mutant, uniformly over the b+2 entries. Every
individual inherits both tables intact. Allow a contest to finish
before the next mutation. No table needs a prescribed polarity.

For a mixed encounter choose a candidate parent fairly from the two
carriers. Give its prospective branch 346b reserve tickets. Declining
keeps these. Accepting spends 338b on links and sensors plus eight
per switch moved. Each fresh fuel cell adds 64. Even a jam can be
funded, and the maximum balance is 392b. A uniform slot from 392b
authorises copying the carrier's code into the other carrier if
funded. Slots can be assigned in advance to the unspent reserve and
to individual possible receipts, leaving gaps. A receipt can fire
its own slot on arrival. No local test declares a failed delivery on
the basis of elapsed time. The contest still assumes a supply of
fresh, isolated encounters and counts their outcomes in succession.
It does not solve recycling of stalled trials in a closed system.

Let W be the mean funded tickets, the common reserve plus the
expected incremental net. The expected advantage in a meeting of
two codes is their difference in W divided by 784b. This statement
uses the analysis of the lottery. No participant calculates W.
If a resident has W = x and a mutant W = y, the ratio of upward
to downward transitions at every mixed population count is y/x.
Writing n = M−1, the absorption recurrence gives the fixation
probability of a single mutant as

    y^n / ∑ᵢ₌₀ⁿ x^i y^(n−i).

Indeed successive increments of the harmonic fixation probability
have ratio x/y, and sum to one. The reverse probability has the
same denominator and numerator x^n. With symmetric mutation proposals
this gives detailed balance with stationary weight W^n. Positive
weights and the connected mutation graph give a unique stationary
law. This describes observation at mutation opportunities after
resolution. It supplies no bound on the time to reach stationarity.

To reproduce the table, sum these weights over every encoder and
decoder. Every nonconstant action table has two realisations. Each
constant one has an additional 2^b realisations from a decoder that
ignores its input. Keeping the latter is essential to model the
absence of an agreed code. The jam contribution per opportunity
of action table f is J(b)[3f(0)+f(1)]/(4a). The ordinary growth
contribution is (a−1)/a times its acceptance probability on the
ordinary binomial. At M = 10,000, 77.6164% of opportunities add an
ordinary member in this single-deployment test. A copied pivot can
occasionally complete too, but the resulting network has lost its
structural guarantee.

## What happens if the two-payment rule is inherited?

Freeze the exact two-payment rule and start with a two-star group
having a,b ≥ 13. Each opportunity may target either side. Within
that side choose a uniform donor, with fresh independent inputs.
Every accepted donor extends the ordinary core and retains the
two original pivots. The chance of adding an ordinary row is

    (a−1)/a × [1 − (3/4)^(b−1) − (b−1)/4 × (3/4)^(b−2)] ≥ 3/4.

Transpose for a column. This lower bound survives any previous
successes and any choice of side made before the fresh draw.
Consequently the chance that the next addition takes more than k
opportunities is at most 4^(−k). With room, the next 100 additions
each take at most ten opportunities with probability at least
1−100/4^10, exceeding 99.99%. Only finite resources for those
opportunities are needed. The estimate assumes the exact rule stays
fixed. It cannot be substituted for the stationary mixture above.

The law of the fuel contest and the guarantee for growing networks
are different results. The first compares codes on fresh copies of
a fixed incumbent network. The second grows a single network. We
have not proved that a mutating decision population and an expanding
network converge jointly, or that a viable seed arises from all
initial wirings. The local alternation, fresh supplies, inherited
port addresses, and opportunities for turnover remain premises.

## Verification boundary

[KitLineage.lean](KitLineage.lean) contains 31 statements checked
with Lean 4.36.0 and mathlib fc4f59e577fe. They include the column
recurrence, receipt and payoff algebra, reversal, the unbounded
threshold classification, the ticket comparison, detailed balance,
the recruitment bound, and relabelling of the bit. The passage from
queues to paths and receipts, posterior interpretation, absorption
recurrence, evolutionary assumptions and iteration of recruitment
include written arguments above.

Run `python3 -B kit_lineage.py` in this folder. It exercises the
existing queue directly on 286,720 starts under two posting orders
and both polarities. It integrates the cost of paid latches exactly.
It checks the column counts through 150 ordinary columns and all
32,760 deterministic decision tables for square sides 3 through 14.
For b = 13 it enumerates the 32,768 physical codes. Stationary
weights use outward-rounded integer powers at scale 10^35, with
rational summation and the final intervals checked to width below
10^−20. The script also checks the rounding and fixation identities
on smaller exact examples. No Monte Carlo estimates enter the table.
