# What does a shared clock cost when neighbours never wait for a round?

[Lean](ClockHandshake.lean) · [Checks](clock_handshake.py) · [Indexed mesh](CLOCK_MESH.md)

Remove the requirement to hear from all neighbours before posting again.
A common binary convention can survive arbitrary contact order. The price
is local memory for each port. The outcome gives less chronology than the
indexed mesh. Different links can complete arbitrarily different numbers
of exchanges.

## One encounter

Take a finite connected simple graph. Each site has a phase bit xᵢ and
each end of an edge e has a mask aᵢₑ. Offer sign (−1)^(xᵢ XOR aᵢₑ).
Use the two-arm mixer of Clock Mesh. The useful port receives two energy
units for equal signs and zero otherwise. The other port takes the rest.

After each contact both participating masks toggle. On failure choose one
endpoint by a fair bit and flip its phase, affecting all its ports. The
choice can use the XOR of one fresh private bit from each end with a
fixed local assignment of the two outcomes. It requires a shared result
and one retained choice, with no permanent preferred winner. Given the
recorded action the toggles invert. The masks and phase are interface
memory on the rings. No assumption of physical simultaneous carrier waves
or a globally reversible controller follows.

Contact choices may depend on past results but cannot see the next coin.
Every link must recur indefinitely. An edge need not wait for another
edge. Disjoint contacts commute. A permanently starved bridge can keep
two populations apart.

## Compatibility around a loop

The edge mismatch bₑ = aᵢₑ XOR aⱼₑ never changes. Agreement on all links
requires xᵢ XOR xⱼ = bₑ. This is possible exactly when the XOR of b
around every cycle vanishes. Necessity follows by cancellation. For
sufficiency fix one arbitrary root value and propagate along a spanning
tree. The cycle condition checks each remaining edge. There are exactly
two solutions g and its complement. With independent fair mismatches the
probability is 2^(n−1−m) for n vertices and m edges. Every tree qualifies.
Each extra independent loop halves this fraction. A triangle with one odd
edge cannot settle. Initialising both ends identically removes this issue
by assumption.

## Exact recruitment cost

For compatible links let yᵢ = xᵢ XOR gᵢ. The assignment g is for analysis
only. A contact fails exactly when its two y values disagree. A failure
then changes X, the number of ones, by +1 or −1 with equal probability.
A success leaves X alone. Unless the system has settled there is a
disagreeing edge and recurrence guarantees a next failure. Thus the walk
at failures is simple symmetric with absorbing endpoints 0 and n.

From any interior count the probability of absorption within n failures
is at least 2^(-n), so the stopping count has finite mean. The mean of X
is unchanged and H(X)=X(n−X) drops by one in conditional expectation
per failure. Stop after at most k failures and let k grow. Boundedness
of X and H and monotone convergence of the stopped count give

    probability of all ones = X_initial / n
    expected total failed contacts = X_initial (n−X_initial).

Neither result needs a distribution of contact times. A new leaf joining
four aligned sites with an opposing adjusted phase wins with probability
1/5 and costs four failed exchanges on average. The bound is on failures,
with no finite upper bound on intervening successes under mere recurrence.
After settlement each edge independently alternates its successful signs.
The shared object is a consistent choice of phase across ports, not a
universal sequence of ticks.

## Two costs that distinguish this from the indexed model

For a site of degree d, after settlement, each possible subset of its
links can make one further successful exchange. The next required signs
on those ports change independently. A local controller that must answer
any next port before receiving information from the other end needs at
least 2^d distinguishable states. Otherwise the same state would have to
give opposite answers on some port. The d current signs suffice for
continued settled service. This counts all accessible local memory,
including oscillator state. It excludes a neighbour or shared edge
supplying the required sign before the answer.

Use the earlier half-yield solo alternative. Across L uses of a new bridge
with recurrent cost c each, old and new failures together lose at most
two units apiece relative to successful service. Charge at most one more
unit per phase correction. At equal per-link use counts the expected total
gain exceeds zero if L(1−c) > 3H_initial, before port construction costs.
Old links are charged for any disruptions. No statement about throughput
per elapsed time is implied.

A strong competitor changes only the failed port. Toggle both masks as
usual, then flip one failed mask back. That edge now agrees forever
because no other contact changes its two masks. Each initially bad edge
fails exactly once, even with frustrated loops. For one bad bridge this
costs one failure versus four in the example. It rewrites the original
port relations. If those relations have no further value and local changes
are cheap, energy capture alone gives no reason to preserve them. An
additional task depending on those relations would have to earn its cost.

## Verification

Lean checks the mixer, local equivalence and update identities, triangle
obstruction, scalar walk identities, telescoping, memory lower bound
and payoff inequality. The graph, stochastic and physical interpretations
are analytical. Run python3 -B clock_handshake.py. It compares propagation
with exhaustive assignments on 55,894 connected signed labelled graphs
of sizes two to five, solves both absorbing-walk systems exactly through
100 sites and enumerates port answers through degree ten.
