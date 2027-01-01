# Can a shared clock repair itself from storage feedback?

[Lean](ClockRepair.lean) · [Exact checks](clock_repair.py) · [Asynchronous ring](CLOCK_WINDING.md) · [Storage law](CLOCK_SEAM.md)

A receiver with two stores can correct an arbitrary producer mismatch
without measuring a phase, reading the permission count or estimating a
frequency. It needs one extra observation beyond the accepted energy,
whether both stores were empty immediately before the previous arrival.
There is no prescribed interval for repairs.

## A one-sided fault signal

Keep live permissions, odd total drift and independent drain probability
0 < d < 1 per store between arrivals. Each sign sends a full load to one
unit store. Arm a latch if both stores were empty just before filling.
At the next arrival issue a repair request if armed and nothing entered.
Refresh the latch from the current pre-fill state. Disarm at a wiring change.

An alternating signal can never trigger this rule. Even if the store just
filled stays full, the other one was empty and remains available. For a
mismatch the successive routed signs are independent fair bits. Starting
with any inventory, the chance of a request within two probes is at least

    q = d²(1−d)/2.

Both drain opportunities before the first probe can succeed, the hit store
can survive the next interval and the second sign can repeat. An earlier
request already counts. Thus the tail after 2j probes is at most (1−q)^j
by conditional iteration. The mean wait is at most 2/q. This argument
uses fresh drain randomness and independence of signs from the drains.

The extra sensor matters. From empty stores an alternating source always
accepts the first two arrivals. Thereafter every finite binary continuation
of acceptance and rejection has positive probability, since the two-gap
drain intervals are disjoint for each store. A detector with zero false
alarms using only the acceptance stream cannot act on any of these prefixes.
A mismatched source also starts with two acceptances with positive
probability. Thus such a detector cannot guarantee eventual repair.
This comparison excludes interventions such as deliberately emptying stores.

## A blind search with bounded writes

A travelling repair token starts at any edge. Each request writes one
producer direction and advances one edge. Write clockwise on the first
tour and counterclockwise on the second. A mark at the launch port detects
a completed tour. The contact rule and the permission directions stay in
place. K, the number of clockwise permissions, is invariant during service.
With P clockwise producers the mismatch is W = K+P−n.

After n writes all producers point clockwise. After another K writes exactly
n−K point clockwise. Therefore at most n+K ≤ 2n−1 requests occur. The
controller never needs K. It simply stops receiving requests at the first
match. This bound is sharp for this search when K=n−1 and all producers
start clockwise. Some requests write an unchanged value. The expected
number of probes spent in mismatched service is at most (2n−1)2/q.
The ring has no finite certificate that it has finished. Quiet stretches
can be arbitrarily long before a mismatch is exposed.

For a precise restart interface, suspend service on a request, retain
pending packets, partial rows and latch data, and restart the reader
with fresh pending bits at consumers under the current permissions. Keep
the site phases. Skip the first complete row as a baseline before admitting
new probes. Conditional on the past, subsequent row increments in a
mismatch have full binary rank by the winding argument. Taking cumulative
sums from a baseline needs care if it shares bits with a later increment.
For a path row k, the two uncancelled endpoint bits have cut-edge indices
k and k+W up to translation. Beyond the baseline each new row introduces
a fresh independent bit at the larger of these indices. That bit has not
entered any earlier row or the baseline, which uses only earlier endpoint
prefixes. Hence each new sign is fair even conditioned on previous signs.
When matched, consecutive complete rows alternate from the outset.

A producer write is an invertible swap with a blank bit followed by a
controlled flip. The displaced choice remains available. The interrupt,
packet handling, latch, energy overflow and memory supply are explicit
open resources. This is a feedback controller on a reversible phase
network. It assumes a readable storage boundary, service restart and a
repair channel. No reversible closed-system attractor is claimed.

## Does repair pay?

Measure accepted energy over N admitted probes. A never-repaired mismatch
starting empty earns at most N times U = 2d/(1+d), plus two units. This
follows by coupling to stationary stores under the same hits and drains.
Any initial occupancy difference matters at most once per store. After
repair the alternating yield A = 1−(1−d)^2 applies from the third probe,
regardless of starting stock. Ignore all energy recovered during search.
With M=2n−1 and cost at most c per request including restart and skipped
service, a sufficient condition for positive expected advantage is

    N (A−U) > A (2M/q + 2) + 2 + Mc.

This conservative comparison uses no recurrent overhead. Subtract any
per-probe overhead from the yield gap d²(1−d)/(1+d). Unbounded repair
latency in physical time or a free downstream alternator can defeat the
economic claim. It compares equal probe counts. The rule cannot repair
even drift, dead permissions or arbitrary packet loss. A single repeated
sign from a noisy matched source can also provoke a false repair.

## Verification

Lean checks the one-sided detector, reversible producer write, sweep
identity, request bound, positive detection probability and scalar
payback inequality. The stochastic stopping proof and restart reasoning
are analytical. Run python3 -B clock_repair.py for every initial producer
word and live permission count at n=3 through 12 (81,920 cases), reverse
restoration, two-probe checks and exact transient waiting equations for
19 drain probabilities. At d=1/2 the mean waits after an admitted probe
are 36/5, 48/5 and 52/5 more probes for one full armed, one full unarmed
and two full unarmed respectively. These checks use the phase law from
the previous construction. They do not simulate interleaved restart gates.
