# Can independent clocks recruit each other through failed exchanges?

[Lean](ClockMesh.lean) · [Checks](clock_mesh.py) · [Private increments](CLOCK_PRIVATE.md)

Connect independently settled alternating rings. A failed exchange sometimes
makes one participant let an extra local reading pass. On a connected graph
of maximum degree four the public signs eventually agree and alternate
forever, almost surely. The initial minority can recruit the majority.
There is a finite expected energy cost to joining.

## Local ports and motion

Each ring offers a sign of amplitude one to each incident port, with
separate power per port. A balanced mixer gives useful energy (a+b)²/2
and unused energy (a−b)²/2. Total energy is two. Share useful energy
equally. The unused channel is inaccessible. The receiver learns only
whether its port delivered work. The amplitudes are states of signals held
for a local encounter. Storage, carrier compatibility and port matching
are assumed. There is no requirement of simultaneous wave arrival.

Each site posts its current sign to all neighbours. Once it has results
from each, it draws three private bits. Four of the eight words select
one of four slots, the others select none. Empty slots do nothing. On a
selected zero-work port, let one extra private reading pass before the
next offer. Hence the next sign repeats. Otherwise it alternates. Store
the skipped reading and controls for reversal. Sampling uses three of the
ten private bits per reading in an eleven-site settled ring. This assumes
the search has ended and the grant field is free for reuse, or separate
outputs from an independently operating ring. The same bits cannot serve
as independent coins for two active tasks. Tapes are independent across
rings. Costs of holding and producing offers are accounted separately.

A neighbour pair matches successive offers in order, starting with empty
queues at connection. A site cannot issue the next offer until it has
received the current one from each neighbour. Adjacent offer counts
differ by at most one. Any site at the minimum count can advance with
reliable delivery, and an infinite sequence of advances must serve every
site by connectedness. Different sites can be at different counts.
Two slots per neighbour suffice to retain the current and next offers
with acknowledgements. Indexing by local offer number for the proof gives
the same sequence under every interleaving by induction. The common
index is enabled by the handshake rule and initial empty queues. We do
not derive those interfaces or a global duration.

## What spreads

Remove the alternating sign analytically by XOR with the local offer
index modulo two. Call the result a colour. A site then copies the colour
at its selected port or retains its own. This is a lazy synchronous voter
model in the indexed description. The physical rule uses neither the
index parity nor the neighbour's colour. Always slipping at both ends of
a failed two-site exchange would keep disagreement forever.

Let n be the number of rings, X the count of ones, m the number of
disagreeing edges and k_i the number incident to site i. A site flips
colour with probability k_i/8. The two directed contributions on each
edge cancel in the conditional mean, so X is a bounded martingale.
Given the current colours the next changes use independent private bits.
Their conditional variances sum to at least

    sum_i (k_i/8)(1−k_i/8) ≥ sum_i k_i/16 = m/8.

For H=X(n−X) the conditional mean drop equals that variance. Summing to
any horizon and passing to increasing limits gives

    expected total failed edge exchanges ≤ 8 H_initial
    expected total skipped readings ≤ 2 H_initial.

The second bound uses sum_i k_i/8=m/4. Every nonconsensus layer has at
least one failure. Thus the expected number of layers to consensus is at
most 8 H_initial, consensus occurs almost surely, and its winning colour
has probability X_initial/n of being one by bounded convergence.

For a leaf joining a settled group, open a new port at a local offer
boundary. The newcomer's first offer pairs with the host's next one.
Other members keep their existing indices. Translate the leaf's index
origin to that boundary. The settled group retains its convention with
probability (n−1)/n if the newcomer starts opposed. With four incumbents
the expected cost is at most 32 failed exchanges and eight extra private
readings. This also applies to joining two settled components by one
bridge with consistent index translation. Multiple bridges with conflicting
offsets are outside the result.

## Why both sides might agree to connect

Assume each spare endpoint can instead deliver its unit alone through
one arm of a balanced mixer, yielding 1/2 useful unit. Each successful
paired exchange gives one to each. Let c be a total recurrent cost per
bridge encounter split equally. Charge at most one per skipped reading.
Hold the existing links fixed and compare L offers per site. Before losses
the new bridge adds L(1−c) in total. Counting even the losses on all old
links gives an expected gain of at least

    L(1−c) − 18 H_initial.

Each endpoint separately gains at least L(1−c)/2 − 10 H_initial,
even charging it for every failure and every skip. This sufficient
condition prices participation for both endpoints. It does not compensate
bystanders for transient losses. For four incumbents and one opposing
outsider, c=1/4 and L=120 guarantee positive expected gain for both.
If a solo endpoint can already recover its entire input, there is no
such surplus. The comparison is per offer, with no advantage established
per elapsed time. A stalled partner, extra port costs, or access to the
unused mode could erase the incentive.

## Scope

Lean checks the mixer, copy and hold identities, edge cancellation,
variance estimate, finite averaging identity, telescoping inequality and
scalar payoff comparison. The stochastic argument, queues and coupling
to ring histories are analytical. Run python3 -B clock_mesh.py to check
all 23,940 graph and colour configurations on the 771 connected labelled
simple graphs of sizes two through five. The script computes exact count
distributions and checks two opposite schedules for one seeded 40-step
coin assignment per graph. It does not construct a continuous physical
mixer or prove that the handshake itself evolves.
