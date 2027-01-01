# Can a shared clock use its own private motion to choose repairs?

[Lean](ClockPrivate.lean) · [Exact checks](clock_private.py) · [Trial controller](CLOCK_TRIAL.md) · [Local matching](CLOCK_WINDING.md)

In the asynchronous ring, n−1 independent private increments per complete
row remain available even conditional on the public phase sequence of a
fixed episode. We can use some to select a repair without adding a separate
random proposal tape. In an eleven-site example they also supply the
drain choices. Independent fair edge inputs remain essential.

## Where the private bits come from

Fix the wiring, initial phases, permission configuration and initial pending
bits. Keep the read cut fixed. In each complete row let a,b be the two
cut-edge bits and e₁ through eₙ₋₁ the internal path bits. Remove the known
local drifts from the phase increments. The first n−1 increments are

    a XOR e₁, e₁ XOR e₂, …, eₙ₋₂ XOR eₙ₋₁.

For fixed a this is a bijection. Recover each next edge bit by XOR with
its predecessor. Including the final increment eₙ₋₁ XOR b gives public
increment a XOR b before drift. This holds even when the two cut bits
come from different positions of one tape.

Condition on the entire cut tape. Every internal bit in a complete row
occurs twice in that row, at matched positive event indices. It is fresh
and occurs in no other row. It also cancels in the cumulative public
phase of every later row. Earlier unmatched prefixes can contribute a
constant offset, including initially pending packets. Those prefixes use
none of the internal bits of complete rows. Thus conditional on the cut
and prefixes the private vectors are independent uniform words with the
same law for every conditioning value. They are independent of the raw
public history for fixed wiring. This argument uses a schedule that
cannot inspect future input bits, with reliable ordered joins.

## Use at a stopping time

Start each episode with the existing discarded baseline row. Use its
private word modulo n as a candidate edge address. Keep it hidden from
the detector until a write. At each later complete row use a disjoint
field of fresh bits for granting an alarm. On a granted alarm flip the
candidate and restart as in Clock Trial. If the alarm never passes there
is no next episode. The baseline address does not affect any pre-write
decision, so even conditioning on the exact write time leaves its law
unchanged. New episodes use fresh inputs. A reader examining the wiring
*after* a write could learn the address. No independence from those future
decisions is claimed.

For n=5 use the four private bits for a grant exactly on zero, so q=1/16.
Keep the original independent external drains at d=3/4. For n=11 use
two pairs of bits to drain one store each if its pair is nonzero, giving
independent d=3/4. Use the next five bits for q=1/32, leaving one unused.
Hold the public sign until these demands have been applied. The controller
can see only the resulting flow readings. These are internal load switches,
not a derivation of an external bath. Use odd total drift in both rings.

The address law is slightly biased. At five sites its multiplicities are
4,3,3,3,3 out of 16. At eleven one address has 94 and ten have 93 out of
1024. Whenever repairs recur the embedded walk still has uniform long-run
visit frequencies. Every fixed edge flip is an involution and the mixture
weights are independent of the producer word. Hence transitions are
symmetric, and all positive edge probabilities give irreducibility.
Period two does not affect the renewal averages. For the two settling
rules any target is reachable in finitely many flips with positive
probability and the same startup escape argument applies.

## Competition with the same wire price

Redraw uniform live permissions, start at floor(n/2) clockwise producers
and charge 1/500 per active detector wire. For target t the matched word
count is choose(n,t) out of 2^n. Weight its renewal ratio by
choose(n,t)/(2^n−2). Use the same assembly inheritance as Clock Trial.

| Detector wires | Five sites | Eleven sites |
|---|---:|---:|
| Silent | 0.883928571 | 0.875288018 |
| Acceptance | 0.883940837 | 0.876500544 |
| Acceptance and delivery | 0.906844799 | 0.897165032 |
| All three | 0.931500000 | 0.931500000 |
| Delivery and fullness | 0.933500000 | 0.933500000 |

Values are net units per admitted probe. The first step survives by only
0.000012266 at five sites. Even a small extra routing charge can reverse
it. At eleven sites the first margin is 0.001212525. The two cases differ
in grant probability as well as size. This is no monotonic dimension law.
The comparison does not price the phase taps, buffers, address decoder
or work required to drive the switches. The observer still needs the
physical port interface. No independent proposal randomness is needed.

## Verification

Lean checks the path bijection, length, parity cancellation and address
flip inverse. Conditional independence, selection at a stopping time and
the renewal argument are analytical. Run python3 -B clock_private.py
beside the winding, flux and trial scripts. It verifies symbolic binary
ranks of private increments jointly with cumulative public phases in six
complete rows under opposite priorities. Cases include all 960 live
five-site configurations and 1,024 seeded eleven-site samples. It also
checks both cut bits and all internal words, the eleven-site field counts
and all 128 detector tables for both examples. An initial test incorrectly
assumed zero rank for the matched cumulative offset. Pending inputs can
give it rank one even though matched public differences are deterministic.
