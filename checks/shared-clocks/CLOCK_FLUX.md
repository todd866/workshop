# Can storage flows select the fault detector of a shared clock?

[Lean](ClockFlux.lean) · [Exact tournament](clock_flux.py) · [Repair](CLOCK_REPAIR.md) · [Producer selection](CLOCK_VOLUNTEER.md)

A switch can recognise a failed alternation directly from the two stores.
It needs the energy delivered since the previous probe as an input.
This replaces the earlier armed latch. It does not eliminate the need
for a physical record of that interval.

## A pulse from the stores

After routing, before any repair, expose three binary signals in order.

* Are both stores now full?
* Did any energy leave for a load in the preceding drain interval?
* Did this arrival add energy?

Fire exactly on 000. One store must be full after every arrival. With no
outflow and no addition the same single store was full at the previous
arrival. That store must have been hit twice. Neither an empty start nor
alternation can cause this. Use the single stored unit as a repair pulse,
leaving both stores empty. On a lossless work line a controlled swap sends
that unit to a repair port. The gate inverts given its controls. The latch
of the old detector is gone. Collecting the drain signal and transporting
a pulse still require hardware. The line must be able to operate a write
and restart for at most one unit in this example.

## What other detectors can do

Restrict to deterministic rules of the three current signals, without a
private state, route label or access to the producer count. Begin empty
and empty again on each request. Charge the diverted inventory against
harvest. Alternative detectors may discard surplus. All use the same
two tours of five fully adjustable edges, at most ten writes. Even an
unchanged setting consumes its slot. Disable the detector after exhaustion.

| Observation | Possible source |
|---|---|
| 000 | Repeat with a single undrained store |
| 001 | Empty start |
| 010, 011, 100, 101, 111 | Each can occur during alternation |
| 110 | Impossible with one routed load and two stores |

The seven attainable observations give 128 distinct decision tables.
Every interior observation possible under alternation recurs almost surely
under uninterrupted alternation, and also under independent fair routes.
For either source, from either occupancy, draining both gives a single
store. From one full store, switching sides without draining reaches two.
Each listed interior witness then has positive probability, uniformly
over the finite starting states for fixed 0 < d < 1. A rule firing at
startup acts immediately on every restart.

Consequently one table stays silent. One table, the 000 rule, repairs
every live mismatch almost surely while preserving every match. The
other 126 eventually spend all ten requests even if they pass through
a working configuration. They end with all producers counterclockwise,
which never matches live permissions. That conclusion depends on the
write policy. A finite budget ending at a different setting could leave
some rings matched by chance.

Every signal matters for this class. Dropping each in turn conflates
000 with 100, 010 or 001. Those are two alternating witnesses and the
initial fill. The successful table is a single bit change from silence
in a lookup-table genotype with all three signals already wired. This
does not imply that the three connections can evolve one at a time.

## Time to a pulse and net return

For independent fair routes, let S and D be expected additional probes
from one and two full stores. With drain probability d the equations are

    S = 1 + d S + (1−d) D / 2
    D = 1 + d S + (1−d) D.

Thus S = 2/(1−d) + 1/d and D = 2/(1−d) + 2/d. From empty add one to S.
At d=1/2 the mean from empty is seven probes. The previous armed detector
needed 1+36/5 = 8.2 from empty. For the 126 false-alarm rules exact
two-state calculations give at most 17 probes from empty to a request
at d=1/2, for either source. These are mean waits, not deadlines.

Use uniform live permissions, two initial clockwise producers, odd drift
and the restart law from Clock Repair. Count N admitted probes. A correct
detector spends at most 70 probes in expectation searching. Ignore that
harvest, allow two startup probes and debit up to ten additional units
conservatively for pulse costs. Its expected net is at least 3(N−72)/4−10.
A false-alarm policy gets at most 170 search units in expectation and
at most 2N/3+2 after exhaustion. Silence gets at most (2/3+1/36)N+2
by the one-third match probability. These upper bounds grant competitors
free requests. The two-unit allowance covers any initial inventory.

At 3,600 probes the correct detector leads every alternative by at least
64 expected energy units before extra construction or sensor overhead.
It can pay any additional total cost strictly below that margin. With
faithful copying of whole rings proportional to positive expected surplus,
a rare silent-to-000 mutation therefore spreads. This is group inheritance,
distinct from the individual switch game. It requires the sensor interface
and write machinery to be available. Timing delays outside the admitted
probe count, a free downstream alternator, drift errors, or unreliable
readout could overturn selection. A controller allowed extra memory or
a different action set is outside the tournament.

## Checks

Lean checks the local detector, coverage and maximality, gate inversion,
balance equations, double-store wait bound, veto witnesses and payoff
arithmetic. The recurrence and group selection arguments are analytical.
Run python3 -B clock_flux.py for all 128 rules at 19 drain probabilities,
including the exact maximum mean wait at half drain. The checks use the
two source laws already derived for the ring. They do not simulate a
physical circuit for the work line.
