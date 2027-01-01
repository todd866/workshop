# Can competition teach two sites to send a message by varying their order on a shared clock?

[Lean lemmas](KitDefer.lean) · [Exact calculation](kit_defer.py) · [Public starting model](https://github.com/todd866/workshop/tree/91cf350639dfedb564e978ca91ee7e5dd1a1426e/checks/phase-order)

The earlier model assigned a pair a rule for going first. Here both sites
start eager, and the receiver initially ignores their order. Under a
specified contest over fuel, one site can evolve to wait selectively and
the receiver can evolve to read its phase. Either site can take that
role. The other stays eager. No fitness term mentions communication,
which site leads, or agreement.

There is a tradeoff even in this small example. Large populations retain
a useful convention particularly well once it exists. They are especially
bad at acquiring it from the starting state.

## Where can a choice of order come from?

Use a pair A and B of ordinary sites with equal queue constraints in
[the growing network](KIT_CARRIER.md). Take both periods to be two, with
independent fair initial port residues x and y. Both face the same
ordinary period-three receiver. Hold the pair fixed. Mix the five- and
six-visit cases equally, independently of the residues, as in the four
arms of the fuel test. Each trial uses fresh banks.

Each sender has two Boolean entries. On its first additional post it
consults the entry for its own starting residue. A zero permits posting
as soon as ready. A one requires the other site's first post to have
arrived. An arrival releases the waiting site. All subsequent posts
follow the original rule. For two eager sites a fair independent local
preference resolves which posts first. This is a probabilistic assumption
about local order. It supplies neither a period nor a time interval.

At equal counts A and B become ready together. If at least one is eager,
the restriction leaves a legal move whenever either can go. After one
posts, the restriction disappears. The earlier completion argument then
applies. At that first opportunity each has settled at most one visit, so
its original residue is still available. If both wait, neither can go,
and both receiver links miss the final draw. Holding the decision and
order bits allows the local choice to be undone with its inputs. The
model assumes the ability to sense a partner's arrival and to retain
this information. Copying, mutation and recycling are separate assumptions.

After ordinary service the receiver gets one independent indexed draw
from each of the two banks. With five visits, choosing the address for
the guessed residue pays 64 tickets exactly when the guess is right.
With six visits nothing is left. Two more Boolean tables map the identity
of the first sender to a guess for each bank. A constant table costs zero.
Any table that depends on its input costs two tickets per trial, even in a
stall. These are chosen model prices. All 256 combinations are allowed.

## What pays?

With two eager senders the first arrival tells the receiver nothing about
either residue. Each guess pays 16 tickets on average. Suppose instead
that A waits exactly at x = 1 and B always posts when ready. A leads in
half the x = 0 cases and never at x = 1. Guessing x = 0 when A leads and
x = 1 otherwise is correct three quarters of the time. The expected
return from A's bank rises to 24. The receiver's other guess still pays 16.

| Change from the eager, constant starting state | Draws | Fees | Net |
|---|---:|---:|---:|
| None | 32 | 0 | 32 |
| Conditional A alone | 32 | 2 | 30 |
| Conditional reader alone | 32 | 2 | 30 |
| Conditional A and its matching reader | 40 | 4 | 36 |

The `best` theorem checks all tables under these conditions. Exactly
eight maximise joint return. Choose which sender varies, choose which
residue makes it wait, match its reader, and pick either constant guess
for the other bank. All eight avoid stalls. Selection can therefore
favour **one reference and one variable sender** even though their
starting opportunities are identical. This channel is noisy. It uses
only the first arrival, unlike the supplied five-post decoder.

As a control, independently resample the hidden residue used to score
each draw. All choices, service failures and arrival frequencies keep
their original distribution. The eight protocols now net 28 each, and
the optimum is 32. Allowing an extra joint rotor step also removes the
need to read order. The benefit requires a receiver that acts separately.

## Who inherits the benefit?

There are M copies of this three-site arrangement. Use the
[single-mutant contest](KIT_LINEAGE.md) with four modules and eight
entries. Each proposal flips one uniformly selected entry in a single
copy of a homogeneous population. Let it disappear or take over before
the next proposal. All other entries are identical during this contest.

Choose a mixed pair and a prospective parent fairly. With probability r
the group competes as a unit. Its purse is nine tickets plus receipts
from both extra draws minus all four fees. Otherwise the module with the
changed entry competes on its own. Its purse is nine tickets minus its
own fee, plus the corresponding draw if it is a reader. A sender has no
private claim on a reader's draw. The nine tickets are initial capital
for the account in play, sufficient to pay even four fees. Ordinary
network fuel pays for its own operation and is excluded from both
contests. This isolates the value of the extra draw. It does not account
for any other downstream losses from jams.

A uniform slot among 137 possible tickets permits copying if funded.
Group copying transmits all entries. Local copying transmits just the
competing module. Either changes precisely the entry at stake. Fresh
trials fund each encounter. The analysis counts contests after resolution
and assumes access to their outcomes, including unsuccessful offers.
It gives no physical deadline for a stalled trial. The global population,
rare mutations and local versus group sampling rule are all supplied.

With the matching reader already present, the conditional sender gains
six tickets as part of the group and loses two privately. The difference
in mean purse is **8r − 2**. It favours conditional waiting precisely for
r > 1/4. In the other direction a matching reader gains six when the
conditional sender exists, under either contest. The first change alone
costs two under every mixture. Thus the threshold concerns retention
in a particular neighbourhood. It does not predict how often the pair
will originate.

## Can the population cross the initial disadvantage?

For a mutation from mean purse u to v, the ratio of upward to downward
copy probabilities at each mixed count is v/u. Both are positive.
Successive increments of the absorption probability then have ratio u/v.
Summing them from extinction to takeover gives the one-mutant probability

    F(u,v,M) = 1 / sum((u/v)^j for j = 0,...,M−1).

Each single-bit neighbour receives transition probability F/8. The
remaining probability stays at the resident. The following are
probabilities of occupying one of the eight best original codes
**at proposal 4,000**, starting with all eight entries zero. They are
computed from the finite chain, with no simulated mutation histories.

| Group contest probability r | M = 64 |
|---:|---:|
| 0 | 0.00000807% |
| 1/4 | 1.2614% |
| 1/2 | 60.7005% |
| 3/4 | 87.0844% |
| 1 | 91.7945% |
| 1 with independently resampled bank residues | 0.0921% |

With only group contests, the stationary weight of a code with purse W
is proportional to W^(M−1). This follows from the forward and reverse
fixation ratio on each edge and symmetric entry flips. The connected
mutation graph and the positive holding probabilities give convergence.
The same formula is not assumed for mixed contests.

| Number of copies M | After 4,000 proposals | Stationary |
|---:|---:|---:|
| 16 | 34.15% | 34.15% |
| 32 | 69.63% | 69.63% |
| 64 | 91.79% | 94.03% |
| 128 | 17.51% | 99.69% |

Every immediate neighbour of the initial code drops the group purse from
41 to 39. The mean number of proposals until **any** replacement is
1/F(41,39,M). It rises from about 459 at M = 64 to 11,732 at M = 128.
For M = 256 the chance of even one replacement by proposal 4,000 is at
most 4,000 F(41,39,256), below 0.057%. For every fixed positive proposal
budget this upper bound tends to zero as M grows, while the stationary
probability of the best codes tends to one. The order of the two limits
matters. M counts competing copies, not oscillators in a single network.

## Verification

Run `python3 -B kit_defer.py`. The primary calculation checks every
transition under relabelling, reduces 256 codes to 36 classes, floors
probabilities at scale 10^32 and propagates lower bounds. Assigning all
missing mass to the target gives an upper bound. For r = 0, 1/2 and 1
at M = 64, a second calculation works backwards over all 256 states,
sums the absorption recurrence directly and rounds up at scale 10^24.
At most nine coefficients and one final division contribute a rounding
unit per step because all propagated entries stay in [0,1]. Those
intervals enclose the first calculation. Both use the same payoff
function. Their agreement checks the probability calculation.

The ten [Lean statements](KitDefer.lean) check the local stall condition,
optimal codes, loss of the first change, the scrambled control, marginal
incentives and an interval inequality. The queue interpretation, fixation
argument and population probabilities have not been formalised in Lean.
They assume a working clock core, equal readiness, fair tie preferences,
a dedicated receiver, test resources and access to copying. The model
does not establish the origin of life, a high-dimensional attractor or a
physical arrow of time.
