# Can local reversible updates spread a shared direction without rejecting whole groups?

[Lean](KitBath.lean) · [Exact checks](kit_bath.py) · [Signed contact costs](KIT_DIRECTION.md)

On a path, one site can change orientation at a time and generate the
same distribution as the previous whole-group survival test. Once the
direction agrees, all private edge registers can refresh while the
direction holds. This is a second physical model with an explicit
reservoir assumption.

## Where the weights come from

Fix alternating starting phases on n ≥ 2 sites. The signed contact
calculation charges d+1 slots for agreement and 2d for disagreement
on a link. Give every link 2d slots. Assume each unused slot has two
distinguishable private states and an occupied slot has one. This
multiplicity law is an additional premise. Put a = 2^(d−1). A link
then has a possible tags when orientations match and one otherwise.

Use the uniform measure on legal signs and tags. Signs with w disagreeing
edges have weight proportional to a^(−w), exactly the feasibility law
at q = 1/2. Here no group dies. The tags represent residual capacity
for a potential task. The local step below reallocates it. It does not
execute or undo the full signed task whenever a site switches.

## A local involution

Hold all signs but site i and all tags except its incident ones fixed.
Enumerate the m legal completions of this neighbourhood. An endpoint
has m = a+1. In the interior m is a²+1 for like neighbours or 2a for
unlike neighbours. Use a fresh independent uniform integer r modulo the
least common multiple of possible m at that site. Replace completion j
by (r−j) mod m, retaining r. Applying the same action twice restores j.
For each input the output is uniform over the m choices. Keeping the
whole sequence of registers and reversing the site order undoes a run.

Every fixed update preserves the uniform law. The resulting sign process
is a single-site Ising heat bath. At an endpoint it copies its neighbour
with probability (a−1)/(a+1), otherwise drawing a fair sign. Inside it
copies a uniformly chosen neighbour with probability ρ = (a²−1)/(a²+1)
and draws a fair sign otherwise. For example, two positive neighbours
give a² positive completions and one negative completion. The probabilities
follow from multiplicity. No explicit preference for either sign is used.

## A guarantee for every fixed covering order

Compare an arbitrary initial sign state to stationarity, using the same
copy decisions, neighbour choices and fair draws in both chains. This
coupling of the marginal laws is for analysis only. The microscopic
permutation itself never merges distinct inputs with identical registers.
If every site's disagreement probability is at most b, an updated site's
probability is at most ρb by averaging its neighbours. The endpoint
coefficient is no greater. Thus the maximum never increases and contracts
by at least the factor ρ after each segment visiting every site.
Revisits are allowed. By a union bound the error on any sign event after
k such covers is at most nρ^k. Covers count work after the fact. The
controller does not consult them. The order must be independent of
the states and random registers. Overlapping neighbourhoods need local
ordering, and a starved site need never change.

Choose a root sign and the n−1 disagreement bits. The stationary
probability of complete agreement is (a/(a+1))^(n−1). For n = 256,
d = 10 this is 0.6080117. After 1,400,000 covers the error bound is
below 0.005882. Hence agreement has probability above 60.2% even from
adversarial starting signs. This is an upper bound on work sufficient
for this guarantee, not a measured convergence time. One visit per site
per cover would take 358,400,000 local updates.

## Private motion during public stability

Start in agreement and visit each site exactly once in any fixed order.
Conditional on no earlier sign flip, the probability the next update
preserves agreement is independent of the current tags. Multiplying gives

    (a/(a+1))² (a²/(a²+1))^(n−2) > 0.99514

for the example. Given no visible change, each step independently draws
its incident tags uniformly. Conditioning on later survival introduces
no bias because survival chances do not depend on the tags. Taking the
last write on each edge leaves a uniform product of 255 nine-bit tags,
or 2,295 fresh bits conditional on the entire unchanged sign trajectory
and fixed initial microstate. The registers supply the randomness.
Their retained correlations allow exact reconstruction. Refreshing tags
does not demonstrate autonomous associative processing.

## Limits and verification

The whole-group model made uniform orientation extremely rare in absolute
terms. This construction trades that filter for local access to fresh
registers and the assumed tag multiplicity. With a = 1 there is no copying
bias and stationary agreement is 2^(1−n). Reusing a register on the same
site twice immediately undoes the update. Closing the reservoir and
deriving its preparation remain open. Neither the arrow nor the encounter
order has been derived here.

Lean checks eight algebraic steps, including the involution, the
neighbour coefficients and the contraction induction. The coupling and
tag arguments are analytical. Python checks 73,112 local state/register
cases across three four-site models, three tag histories and an
upward-rounded fixed-point bound on the large power. No large population
simulation is used.
