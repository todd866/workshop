# Can the price of a copy select the phase that a population inherits?

[Lean proofs](KitBirth.lean) · [Exact checks](kit_birth.py) · [Base service](KIT_RECHARGE.md)

A copy costs either nine or ten units in this example. Both types run
the same circuit. The ten-unit type buys fewer offspring, yet its
offspring can spread a common count. Payment always finds the parent
on the same side of its alternation. Nine-unit payments alternate sides.

From one established ten-unit patch on the end of a line of 64, the
chance of taking the line within 4,096 boundary contests exceeds
**13.15%** under the assumptions below. If the nine-unit type can
delay one sample for free, starting from intact patches, the ten-unit
type's chance of ever taking the line falls below **one in a million**.
The two figures are a lower and an upper bound in different experiments.

## Which state passes to the next generation?

Use the [two-route service](KIT_RECHARGE.md) with 108 reads and the
same cheap rule for every receiver. On a mismatch it keeps its own
offer. A member starts with sender bit p and receiver bit r. A pair
slips exactly when both the p bits and the r bits differ. An intact
pair receives the same source sample twice at each load. A slipped
pair compares samples two posts apart.

Every sender alternates its posting sign. A separate local rotor
supplies the private waveform x. The rotors belong to the substrate
ports. They advance with each post, retain their positions between
services and stay at their ports through replacements. A new copy
takes two bits from its parent, latched as soon as it can be paid for.
Use the last completed post at that instant. Read k occurs just before
additional post k+3, so the bits are

    p′ = p XOR ((k+2) mod 2),     r′ = x[k+2].

Here posts and reads start at one. The Lean and Python arrays start
at zero. The second bit is a private pulse copied into a receiver
latch. Neither programme can choose the pulse or edit either bit.
That wiring is an assumption. Both types pay two units to fill the
new reserve and seven for construction. One type spends one further
unit for no additional capability. Successive copies of **one**
parent form pairs in order of payment. There is no pooling.

A reserve starts at two. Each active read spends one and receives
two on a match, zero otherwise. Surplus above two pays for copies.
Write R for current reserve, S for cumulative surplus before subtracting
copy costs and A for total matches after k executed reads. Conservation gives

    R + S + k = 2 + 2A.

A surplus payment leaves R = 2. Thus k and S have the same parity at
every birth, including after interruptions in surplus production.
The j-th payment for price h occurs at S = hj. At ten all offspring
inherit the parent's p. At nine consecutive siblings have opposite p.
The pairing rule applies equally to both types.

Two ten-unit siblings cannot slip. Every descendant of one ten-unit
parent has that same p. On any graph with the same polarity convention
on every link, assign height zero to the senders and −(p XOR rⱼ) to
receiver j. This solves hⱼ − hᵢ = qᵢⱼ on every sender-to-receiver edge.
Subtracting height from the local post index gives a common label for
matched offers. This is a consistent count on deployment. We have
not aligned absolute epochs across replacements.

## Why do the opposite signs matter?

Assume every 110 consecutive local emissions consist of two pieces
of the repeating word 00101101, possibly with a change of phase
between them. Either piece can be empty. Starting phases are arbitrary.
A rotor made by truncating this periodic sequence at any prime length
at least 113 and looping the result meets the condition. Its least
period is that prime since the word is nonconstant. The ports may use
distinct periods and need no common initial phase. They share the
eight-post motif, a substantial restriction.

* On a slip, any uninterrupted seven symbols contain two adjacent
  lag-two mismatches. At least one of the first two seven-symbol
  blocks is uninterrupted. A full reserve dies by read 13 at the
  latest. A partner's earlier stop can only shorten service. Neither
  parent can afford a pair at either price.
* On an intact service there is one unit of surplus per read. Each
  ten-unit parent buys five pairs. Each nine-unit parent buys six.
  Nine-unit siblings sample r at posts (11,20), (29,38), (47,56),
  (65,74), (83,92) and (101,110). Group them in disjoint blocks of
  28 posts starting at 11, 47 and 83. At most one block is broken.
  In any intact block starting at i, either x[i] differs from x[i+9]
  or x[i+18] differs from x[i+27], by the eight possible offsets.
  Thus at least two pairs per nine-unit parent have different r bits
  as well as different p bits. These pairs will slip on activation.

## From one boundary to a finite takeover bound

Start with one ten-unit sibling pair on the left. All other patches
have nine-unit pairs, with arbitrary starting signs. Only the two
patches at the unique boundary compete. Each family randomly reserves
one paid pair to refill its own patch, then offers the rest as bids.
Choose a single bid uniformly from the combined bids. Its family places
the reserved pair at home and the winning pair next door. A family
without bids loses. A patch away from the boundary keeps its pair.

The ten-unit family always has nine bids. An intact nine-unit family
has eleven. Against that family the ten-unit type advances with
probability 9/20. Against a slipped pair it advances with certainty.
Given a nine-unit win, each of the twelve pairs is equally likely to
advance, since reservation is uniform. At least four of the twelve
are vulnerable. When at least two ten-unit patches were present,
the vulnerable invader faces an intact ten-unit pair next and must
lose. Count such a loss and recovery as a hold lasting two contests.
When only one ten-unit patch remains, losing means immediate extinction.

One decision now takes one or two contests. Given any past, its chance
of moving up is at least 27/60. The chance of moving down is at most
Dᵢ/60, where D₁ = 33 and Dᵢ = 22 for 2 ≤ i ≤ 63. Start v₀(i) at one
for i = 64 and zero elsewhere and keep the endpoints absorbing. Use

    60 vₙ₊₁(i) = 27 vₙ(i+1) + Dᵢ vₙ(i−1) + (33−Dᵢ) vₙ(i).

Each vₙ is nondecreasing in i. Backward induction conditional on the
history gives a lower bound, using the least up weight and greatest
down weight. No independence of successive waveform segments is needed.
Exact integer iteration gives v₂₀₄₈(1) ≈ 0.13152601. Solving for the
successive differences gives the limiting comparison value

    1 / (1 + (11/9) ∑_{j=0}^{62} (22/27)^j) ≈ 0.13157923.

For a mixed founding pair, draw p and r independently and fairly once.
With probability 3/4 it is intact. A uniformly chosen paid pair then
belongs to the ten-unit parent with probability 5/11. Ignoring every
failed start gives a lower bound of **4.48%** after this founding
service and at most 4,096 subsequent contests. By contrast the
ten-unit parent loses the immediate comparison, five pairs to six.

## What would remove the advantage?

Permit the first child in each nine-unit pair to take just its sender
sample one post later. The second child's sender bit will then agree.
There is time for that post before the next birth. With intact initial
pairs both populations now stay intact. The chance of an upward step
is always 9/20. The usual absorbing-walk recurrence gives eventual
success from one patch of 2·9⁶³/(11⁶⁴−9⁶⁴) ≈ 0.000000588.
Giving both load outputs to the reserve also removes the penalty.
An alternating private waveform makes every lag-two comparison a
match and defeats the mechanism outside the motif assumption.
A cheaper even price of eight also preserves the sender sign.
The price by itself has no universal selective advantage.

## Does the common count suppress internal variation?

Take N independent ports with **full** ten-unit service for 2K uses of
111 posts each. In each 222-post block change the motif offset by four
at either post three or post four. Spacings are at least 221, so every
110-post window still obeys the assumption. Shifting the motif by
four complements every sign. The two alternatives therefore differ
exactly at post three of the block. A common-count route samples that
pulse, since its input indices run from 2+δ to 109+δ with |δ| ≤ 1.
Its sign changes the transmitted amplitude but leaves the recovered
energy unchanged. The ten-unit birth taps at posts 12, 22, …, 102
miss the differing pulse.

For a fixed legal order and allocation, **2^(NK)** distinct active
pulse histories therefore give the same payments, birth bits and
matched count. This construction uses prepared phase choices. It
does not create entropy or force independent natural frequencies.
The claim concerns a full-service deployment, not an arbitrary
sequence of interrupted boundary contests.

## Reproduction and scope

Run `python3 -B kit_birth.py` in this directory with Python 3.10 or
later. The checker uses the private [base checker](kit_recharge.py)
and its dependencies at revision `cc835bcee`. It covers 7,104
cut-and-offset cases (including repeats), all starts on periods
113 and 127, short reserve histories, the matching control, the
four-block transmission example and the finite recurrence.
The latest isolated failure in the enumeration was read 11.
The proof uses the looser bound of 13.

From a Lean 4.36.0 project with mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, set D to a working
directory containing [KitRelay.lean](KitRelay.lean),
[KitRecharge.lean](KitRecharge.lean) and [KitBirth.lean](KitBirth.lean).

```sh
lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH"
  for f in KitRelay KitRecharge KitBirth; do
    lean -DwarningAsError=true --root="$1" -o "$1/$f.olean" "$1/$f.lean"
  done
' sh "$D"
```

The 21 Lean theorems check the accounting, inherited signs, queue
identities, motif bounds, comparison weights, monotonicity, conditional
step and numerical free-delay inequality. The passage from the
contest rules to the comparison process, the founder and history
arguments and the numerical iteration are separate written or
computational steps. The finite run uses at most four parent trains
per contest, each with at most 220 units of incoming raw energy.
Prepared stock, blanks, wiring, retention of displaced information,
pair formation and lottery hardware are external assumptions. The
rotors can advance reversibly. This model assumes local succession
and organised contests. It does not derive their origin.
