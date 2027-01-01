# When does competition select the ability to repair a shared clock?

[Lean](ClockVolunteer.lean) · [Exact enumeration](clock_volunteer.py) · [Repair mechanism](CLOCK_REPAIR.md)

A single member can make one edge adjustable. There is a range of
assortment where the full repair trait beats passive members at every
frequency yet loses from rarity against a cheaper alternative. Stronger
assortment makes full repair win against both in any mixture.

## Assembly and resources

Use the five-site ring with odd drift, uniform live permissions and exactly
two uniformly placed clockwise producers, independently of type. This is
one of the best fixed designs. The target count T=5−K has weights
(5,10,10,5)/30 at 1 through 4. Expose only the storage fault signal.
On a fault the token makes the next permitted write in a clockwise-setting
tour followed by a counterclockwise-setting tour, skipping disabled slots.
It retires when the list is exhausted. A match stops requests. A mismatch
eventually requests the next available write almost surely.

Each site owns one edge. Its inherited options and individual recurrent
energy costs per probe are

* Passive, no write, zero.
* Cheap, enable only the tour opposite the initial direction, 1/900.
* Full, enable both tours, 1/450.

Thus one cheap member can toggle once and a full member can set either
direction. Both use the same supplied fault sensor and token interface.
These prices are example parameters. Matched and unmatched rings with
independent half-probability drains yield 3/4 and 2/3 per probe in the
long run. Share the yield equally among five and charge individual costs.
A successful repair therefore adds 1/60 per member. No payment depends
directly on a phase or a genotype. In each mixed ring a full member earns
less than every cheaper member.

Use expected net energy as proportional copying weight with faithful
inheritance. A fraction r of groups form from a single randomly drawn
founder, the others from five independent draws. Wiring and permissions
are redrawn at assembly. Comparisons use equal admitted probe counts,
rather than a common physical duration.

## Full against passive

For m full sites of which h start clockwise, the two tours visit every
count from 2−h through 2−h+m. Weight these by the target distribution
and weight h by choose(2,h) choose(3,m−h) / choose(5,m).

| Full sites | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| Match probability | 1/3 | 3/5 | 4/5 | 14/15 | 1 | 1 |

The next full site adds (4−m)/15. With full frequency p the expected
four random neighbours include 4p full members. The full minus passive
individual weight difference is therefore

    [10r + 4(1−r)(1−p) − 2]/900.

For independent assembly, any interior frequency moves towards one half.
The change is p(1−p) times the weight difference divided by mean weight,
which exceeds 1/10. The update cannot overshoot and continuity gives
convergence. At r>1/5 the advantage is uniformly positive, so full repair
takes over from any positive frequency. At r=1/5 the advantage tends to
zero near fixation. With mixed groups the within-group covariance is
negative, so any positive total change requires a larger positive
between-group term.

## Full against cheap

With cheap and full sites only, every initial zero becomes one on the
first tour. The second tour can reach one exactly when at least two
of the three initial zeros are full. This is the only extra target
needed, with weight 1/6. Under independent assembly an upgrade is pivotal
when its edge starts at zero (3/5) and exactly one of the other two zeros
is full (2p(1−p)). A cloned full group gains 1/6 in match probability.
The weight difference becomes

    [r/6 + (1−r)p(1−p)/5]/60 − 1/900.

At r=1/4 full beats cheap only when p(1−p)>1/6, roughly 21.13% to
78.87%. Neither endpoint favours the full type. At the same assortment
full beats passive at every frequency. A cheaper competitor changes
what can evolve from rarity.

## All three together and finite service

For any fixed neighbours and initial bits, upgrading one site to full
cannot shrink the visited interval. At an initial one it can only lower
the final count or leave it alone. At an initial zero, upgrading a passive
site extends the upper end and restores its original bit on the second
tour. Upgrading a cheap zero lowers the final count by one. Hence even
with arbitrary mixtures the random-group contribution before fees is
nonnegative. Clonal gains alone cover both cost differences for r>2/5.
Uniform positive pairwise gaps and bounded positive weights force both
competitor-to-full ratios to zero under repeated proportional copying.

At r=1/2 the smaller guaranteed gap is 1/3600 against cheap. This survives
a finite horizon of 600,000 admitted probes with search expenses at most
one unit per request including restart. There are at most ten requests.
By the two-probe bound q=1/16, mean search length is at most 320 probes
until matching or exhausting the list. Couple to the terminal law after
that stopping point. Search changes expected harvest by at most 320,
initial inventory by at most two and writes cost at most ten. Thus each
individual weight differs from its long-run value by at most 332/(5N)
when expenses are shared. Twice this is below 1/3600. This is a sufficient
horizon, not a minimum. It does not cover equal wall time, unpriced stalls
or an unrestricted downstream switch that can alternate the two routes.

Lean checks the counting table, focal averaging, payoff thresholds,
no overshoot and a finite margin at r=1/4 against passive at 300,000
probes. The general mixed dominance and stopping argument are analytical.
Run python3 -B clock_volunteer.py for 72,900 assemblies, 12,150 focal
comparisons including ties, 882 frequency checks and the three-type
finite margin. The supplied sensor, token and assortment still need an
origin. The selectable trait here is local ability to act on a fault.
