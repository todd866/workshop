# Can the sensors of a shared clock evolve one connection at a time?

[Lean](ClockTrial.lean) · [Exact tournament](clock_trial.py) · [Original detector](CLOCK_FLUX.md)

A connection needed to make the first profitable move can disappear from
the winning design. Under repeated random local trials a two-input detector
ties the perfect three-input detector in long-run harvest and saves a wire.
It sometimes disturbs a good ring at startup. The earlier requirement of
zero false alarms from the first reading still requires three inputs.

## Replace the repair tour

Use five fully adjustable edges, initial clockwise producer count two,
uniform live permissions, odd drift and the restart interface of
[Clock Repair](CLOCK_REPAIR.md). Leave the local permission dynamics
unchanged. Begin with empty stores. On an alarm, independently with
probability q, divert the current inventory, flip one uniformly sampled
producer and restart empty. Otherwise continue undisturbed. One diverted
unit covers the write and restart. Any second unit is lost. Only energy
actually delivered to loads counts as harvest. There is no fixed write
limit, decision about which direction to set, or tour counter. The random
proposal channel, control hardware and three available physical signals
are supplied. A flip with its edge retained is its own inverse.

Use the three signals in the old order, both stores full F, any load
served D, any new energy accepted A. Each connected line vetoes a request
when high. A disconnected controller is silent and connecting the first
line activates this gate. This last assumption matters if activation and
wiring require separate mutations.

## Why two inputs now work

With F and D connected the detector fires on 000 and 001. The second
reading occurs only at empty startup. A matched ring survives that
reading with probability 1−q, then never again requests repair. A
mismatch encounters 000 repeatedly if uninterrupted and eventually
changes almost surely for 0 < d,q < 1. After a change the producer
word performs a random single-bit walk. From any word the count can
reach the target in at most four selected flips. Each opportunity thus
has probability at least (1−q)/625 of settling within four flips,
including survival at the matching startup. Iteration gives almost sure
settlement and finite mean for fixed interior parameters. At q=1 this
detector instead spends every arrival restarting and delivers nothing.

Only 000 distinguishes a repeated hit from all continuing alternation
readings. A rule that can settle must ignore the five recurring readings
of alternation. A rule that also leaves a mismatched episode almost surely
must accept 000. Its only remaining choice is 001. These are the two
settling tables. At q strictly below one, startup alone cannot guarantee
another trial. Rejection of 100 and 010 requires the F and D inputs.
Thus two lines are necessary for almost sure settlement in this class.
A permanent false alarm on a recurring observation defeats settlement.

## Can selection get there?

At d=3/4 and q=1/32 the exact comparison gives these mean delivered
units per admitted probe. Subtract 1/500 per connected wire per probe.
The table lists wires in order of acquisition.

| Connected vetoes | Gross | Net |
|---|---:|---:|
| Silent | 0.883929 | 0.883929 |
| A | 0.889159 | 0.887159 |
| A,D | 0.912410 | 0.908410 |
| A,D,F | 0.937500 | 0.931500 |
| D,F | 0.937500 | 0.933500 |

Both intermediate designs keep changing. They spend longer in matched
configurations because their alarms are rarer there. With just A,
mean episode length is 514 probes in a match versus about 225 in a
mismatch. This selective residence buys enough energy to pay for the
first sensor. With q=1 that first move loses. The full path works for
every positive common wire cost below the first gross gain, about
0.005231. At either endpoint a step ties. Exact enumeration of all 128
tables, charging the minimum number of inputs needed on reachable readings,
makes D,F the unique net winner throughout this open interval. A comparison
at both cost endpoints suffices since all differences are affine.
This is one improving path. No assumption of a unique evolutionary history
or ability to foresee later payoffs is needed.

## Exact accounting

For a fixed source type let Q be the two by two transition matrix between
one and two full stores, retaining only transitions without a restart.
From an empty start the first probe delivers zero. With startup survival
s, expected visits to the two states are (u,v) = (s,0)(I−Q)⁻¹.
The episode has mean length 1+u+v and mean delivered work d(u+2v).
These are the inputs to the Lean comparison.

At a fixed target T the embedded walk at write epochs is uniform in
long-run visit frequencies on 32 words by symmetry and irreducibility.
Its period two does not affect these averages. Exactly m = choose(5,T)
words match. If (g,x) and (b,y) are mean lengths and delivered work
for matched and mismatched episodes, the renewal reward per probe is

    [m x + (32−m)y] / [m g + (32−m)b].

Average this ratio over fixed targets, with weight one third for m=5
and two thirds for m=10. Silence has match probability one third.
Settling controllers use the alternating limit. The script uses exact
fractions and imports the local store transitions from clock_flux.py.

This comparison assumes copying proportional to positive expected
long-run yield of whole assemblies with inherited sensor wiring and
redrawn initial permissions. Sensor construction beyond the stated price,
acquiring the actuator, finite lifetimes, noise and the cost of producing
random trials remain open. In particular q approaching one can make
startup survival very slow. A free output alternator still bypasses repair.

Lean checks reading equivalence after startup, one-input witnesses, the
escape bound arithmetic and the increasing net returns given the episode
means. Renewal and settlement proofs are analytical. Run python3 -B
clock_trial.py for all 128 tables, exact payoff inputs, endpoint costs,
and checks of the two settling rules at 361 interior parameter pairs.
