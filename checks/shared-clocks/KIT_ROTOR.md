# Can a finite reversible clock retain private motion without fresh randomness?

[Lean](KitRotor.lean) · [Exact cycles](kit_rotor.py) · [Earlier reservoir model](KIT_BATH.md)

A closed deterministic register model can repeatedly reach agreement
from every legal initial configuration. It consumes no fresh random
registers. Its hidden states follow a predictable cycle. The previous
reservoir model's independent refresh guarantee does not carry over.

## A path with a travelling signal

Give each link i a digit xᵢ modulo pᵢ ≥ 2. Digit zero means the two
incident signs differ. Every other digit is a distinct private state
supporting equal signs. The first sign and the digits determine all
signs. This keeps the earlier tag interpretation with pᵢ−1 available
tags for agreement. The capacities can differ across links. This choice
favours agreement by multiplicity. We have not derived the capacities
or the digit dynamics from the earlier competitive game.

A single travelling bit c starts at the left boundary at zero. At each
return to that boundary a new traversal begins. The path and the direction
of travel are supplied. At a return the signs satisfy every link constraint.
During travel the moving signal can carry a temporary mismatch.

1. Toggle c if the first link is about to wrap.
2. Moving right, XOR c into the current site's sign. Increment the next
   link modulo its period and XOR the old and new zero indicators into c.
   At the last vertex XOR c into that sign.
3. Moving left, XOR into c the indicators that each updated digit is zero
   or one. These reconstruct the two zero indicators used outbound.
   At the start XOR the first link's new zero indicator into c.

Each local change has an inverse. The first step gives a convention for
reversing the overall sign once per first-link wrap. The update of c
ensures that the sign changes on adjacent sites differ exactly when
the link changes zero status. The return pass cancels every change to
c, including the initial toggle. No site needs the traversal count.
Reversing the itinerary and the gates restores every input. At return
boundaries the map is a permutation on legal configurations. This is
a model with a prepared travelling signal and reversible gates. It does
not explain the origin of the signal or its physical energy cost.

## Which conclusions need coprimality?

At return k each digit equals its starting value plus k modulo its
period. Complete agreement occurs exactly when no digit is zero.

* **Short windows.** In any window of L consecutive returns with
  L ≤ min pᵢ, each link spoils at most one return. With m links, at
  least L−m returns agree. This needs no coprimality. The bound is
  sharp for m ≤ L by assigning distinct first zero offsets.
* **Full coverage.** With pairwise coprime periods the Chinese remainder
  theorem realizes any requested vector of offsets in the first
  P = product pᵢ returns. There are P vectors, so each occurs once.
  If two periods have a common divisor greater than one, their digit
  difference modulo that divisor is invariant. Full coverage fails.
* **Sign symmetry.** For odd pairwise coprime periods the first link
  wraps P/p₁ times in P traversals, an odd number. All signs therefore
  reverse while digits return. Every legal signed state occurs once
  per 2P traversals. Neither global sign is permanently pinned.

In that cycle the agreement fraction is product (pᵢ−1)/pᵢ, with the
product taken over the individual ratios. Conditional on agreement, the
fraction retaining exactly the same signs at the next return is the
product of (pᵢ−2)/(pᵢ−1). This counts the nonzero starting digits
that do not wrap. During these steps every private digit advances.

## A finite example and controls

For 256 sites use 255 consecutive primes from 521 through 2377.
Every window of 521 returns has at least 266 in agreement. The first
agreement takes at most 255 transitions including a possible agreement
at the initial boundary. Across the full cycle agreement occupies
80.7093% of returns. Conditional persistence is 80.6917%. Each fixed
uniform sign occurs with more than 2^2639 distinct private digit vectors.
These are counts of possible states. Given the complete initial state
there is zero uncertainty about the next state. The full period is
enormous and was evaluated by arithmetic, not simulated.

Three links of period three with offsets 0,1,2 never agree. At the
opposite extreme, 255 links of period 521 with identical offsets agree
on 520 of 521 returns while visiting only 521 digit vectors. Selecting
only the fraction of agreement can therefore favour a far smaller orbit.
Composite periods 9,25,49 attain full coverage too. The relevant property
here is pairwise coprimality. A reason to select broad coverage in addition
to alignment would need a further resource task.

Lean checks eight steps including local inversion, sign repair, a finite
Chinese remainder witness and the window union bound. The composition
and counting arguments are analytical. The script checks three complete
signed cycles totalling 29,190 states, reverses each transition, tests
two noncoprime controls and realises the sharp 521-return example.
The comparison to the reservoir model changes both the capacities and
the update law. Its probabilities cannot be treated as a head-to-head
performance comparison.
