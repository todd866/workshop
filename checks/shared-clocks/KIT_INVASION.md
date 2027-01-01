# Can one costly clock reader invade through local copying?

[Lean](KitInvasion.lean) · [Exact checks](kit_invasion.py) · [Order of contacts](KIT_OUTAGE.md) · Earlier insertion model

One carrier in a ring of 4,096 pays to read a neighbour's sign. The
others leave their switches alone. All earn a share of the work their
group recovers. Copying uses that work. It pays nothing for synchrony.

| Local stock law | Chance the single reader takes over | Relative to neutral copying |
|---|---:|---:|
| Uniform on even parity | 2.41745 × 10⁻¹⁰ | 0.000000990 |
| Independent | 0.0000732262 | 0.300 |
| Uniform on odd parity | 0.00386723 | 15.84 |

Every three of the four stock bits have the same joint distribution in
all three cases. The extreme chances differ by a factor of 15,997,106
rounded to the nearest integer. Even in the favourable case the first
reader usually disappears. Its descendants can gain an advantage once
they occupy neighbouring sites. The group structure comes from local
copying on a supplied ring. No fraction of clonal groups is specified.

Once a common count is available, [a second experiment](#what-does-predicting-the-next-contact-buy)
asks what an individual can do with it. In a reversible rotor model,
a predictable signal lets a receiver keep moving through private states.
With a fallible forecast the best four commands let one predicted
disturbance through. We derive the exact fuel value of any finite cue.
The copying experiment and the private fuel experiment have different
resources. We have yet to show that the two mechanisms evolve together.

## How does the rule spread?

Use N ≥ 10 carriers on a circle. A carrier owns one link in a temporary
loop formed by four consecutive carriers, including a closing edge.
Every carrier belongs to four possible loops. C reads both signs at
a disagreement and keeps the offer showing zero. D uses the free fair
switch. The [five-way comparison](KIT_OUTAGE.md) also allowed fixed
wiring and readers of one. Here only C and D are heritable.

A proposal picks a uniform carrier and a fair direction. The carrier
plays one of its four loops chosen uniformly, with fresh initial signs,
switches, stock and actuator errors. With probability t the four stock
bits are uniform over the eight odd words, otherwise over the eight
even words. Each site with stock can post four times after preparation.
The order of legal posts does not change the terminal receipts. No
simultaneous oscillator tick is required.

Each owner gets a quarter of the loop's net settlement work, a reserve
of 1/4, and pays 1/4 if its switch moves. Each settled pair yields two
units less a quarter for each of its two possible actuator swaps. Count
the initial agreements too. In sixteenths of a unit the proposed donor earns

    tickets = 4 + 8 × pairs − swaps − 4 × own switch moves.

There are at most 20 pairs and at most two swaps per pair. Accept the
copy with probability tickets/164. This linear lottery uses one realised
trial. A carrier never has to calculate an expectation. Fresh trials
matter because previous outcomes could otherwise bias the next draw.

An accepted proposal inserts a copy beside the donor and displaces
the second carrier in the chosen direction. On a path (A,B,C), with
a prepared bit z, the reversible operation is

    (A,B,C,z) → (A,A XOR z,B,C).

Zero gives a faithful copy. The old C remains in the record. Inverting
a proposal requires its location, direction and acceptance record too.
We assume access to fresh registers and a directed supply of copying
opportunities. This is an update model with reversible operations.
The choice of the forward process is an assumption.

Starting from one C, deleting one symbol and duplicating an adjacent
symbol leaves one contiguous block of each surviving type. An insertion
across both boundaries of a singleton can translate it without changing
its size. Changes in count cross exactly one boundary. At either boundary
the two length-two paths crossing it each admit two orientations. Ignore
paths with identical endpoint types when computing the change in count.
Reflection gives the same ratio of losses to gains at both boundaries.
Thus choosing either boundary before fresh inputs, then a uniform path
and orientation there, gives the same fixation probability. This
alternative assumes continued proposals until absorption.

## Which part of the copying rule matters?

The expected gross work after preparation in units of 1/2,048 is G.
The checker sums over 16 first signs, 16 stock words, 16 initial switch
words and all 16 inherited layouts. The actuator cost is integrated
exactly. The common preparation return averages 7/8 per owner.

| C arrangement | Even G | Odd G |
|---|---:|---:|
| 0 | 9968 | 5152 |
| 1 | 10014 | 5200 |
| 2 adjacent | 10340 | 5528 |
| 2 opposite | 9948 | 5248 |
| 3 | 10556 | 5856 |
| 4 | 10944 | 6464 |

Interpolate by t. In units of 1/32,768 the donor score is 36,864
plus the sum of G over its four windows, less 2,048 if it is C. This
accounts for the quarter share, the uniform window draw and the mean
personal cost of 1/16. Acceptance is proportional to the score.

When each block has at least five carriers, the two eligible donors on
each side of a boundary see the following counts. Neither sees opposite
readers in a two-reader window.

| Donor | Counts of C across four windows |
|---|---|
| C at the edge | 1, 2, 3, 4 |
| C one site in | 2, 3, 4, 4 |
| D at the edge | 0, 1, 2, 3 |
| D one site in | 0, 0, 1, 2 |

Subtracting the two D scores from the two C scores gives

    U − D = 3(G₄ − G₀) + G₃ − G₁ − 4096 = 1122t − 626.

A wide block grows on average exactly for **t > 313/561**. Displacing
only the immediate neighbour excludes the inner donors. The difference
then becomes 336t − 1072, negative throughout. A singleton loses on
average even with the longer reach. Local copying alone is insufficient.

For independently mixed partners at reader frequency f, the extra gross
work M from a reader satisfies

    388 + 220t − M = (1−f)[(1−t)(342−106f−112f²) + 560t] ≥ 0.

The personal advantage is M/8192 − 1/16. Therefore throughout

    313/561 < t < 31/55

a reader loses on average at every frequency under random mixing, while
a sufficiently wide local block has positive drift. The two mechanisms
use the same work table. A group winning a tournament, a single reader
having positive initial drift, and a population taking over give different
thresholds.

## From drift to a single founder's chance

For i readers write uᵢ and dᵢ for the gain and loss probabilities,
including the chance of rejection in the holding term. Both are positive
in every mixed state. The finite chain absorbs almost surely since a run
of at most N successive gains reaches an absorbing state with probability
bounded below uniformly over mixed states for each fixed N. The hitting
probabilities h₀ = 0, hₙ = 1 satisfy

    hᵢ₊₁ − hᵢ = (dᵢ/uᵢ)(hᵢ − hᵢ₋₁).

Set S([]) = 1 and S(r :: tail) = 1 + r S(tail). Telescoping gives
h₁ = 1/S(ratios). Each donor sees at most three sites farther away.
Only block sizes one to four at each end need separate calculations.
Consequently the ratios consist of a fixed prefix x, k = N−9 copies
of r = D/U and a fixed suffix y. With B the product of x, for r ≠ 1,

    S = S(x) + B [r/(1−r) + rᵏ (S(y) − 1 − r/(1−r))].

For r < 1 the chance tends to 1/[S(x) + B r/(1−r)] > 0.
For r > 1 it is at most r⁻ᵏ/B. At equality the denominator is
S(x) + B[k + S(y) − 1]. Its reciprocal is of order 1/N.

At t = 14/25 the limit is about 0.00001621. At N = 4,096 the chance
is 0.00023580, still below the neutral 1/4,096. At t = 1 the limit
is about 0.00386722519. Each limit concerns the probability of eventual
takeover on finite rings as their sizes grow. It gives no time to takeover
or probability of completing an infinite ring.

## What does predicting the next contact buy?

An all-C chain can be joined into a loop of any length. If the first
signs are pᵢ, each initial queue equals pᵢ₊₁ − pᵢ. These differences
sum to zero. Posts labelled locally by k have the common row k − pᵢ,
and the sign on a completed row is its parity. Sufficient stock gives
arbitrarily many such rows. This is alignment of contact labels. It
requires neither a shared start phase nor simultaneous posts.

Attach a private rotor to a receiving port. At successive settled
contacts the sign x alternates. Work on a cycle of M positions. Just
before the incoming stroke the receiver chooses whether to reflect its
rotor (c = 1) or leave it alone (c = 0). The incoming sign also acts
by reflection when x = 1. A free increment follows. Write R₀(q) = q,
R₁(q) = −q. The combined update is

    q' = 1 + Rₓ(R꜀(q) + b)  modulo M.

Every step is invertible for known controls. With any fixed reflection
choice and fixed translation b, four steps restore the private position.
Indeed, two strokes give an orientation-reversing isometry whose square
is the identity. With b = 0 and the next sign correctly predicted from
the previous one, choosing c = x restores the free step q' = 1 + q.
Always predicting the opposite gives q' = 1 − q, a return in two steps.

Here the rotor can run at its own undisturbed increment while its
controller follows the incoming signs exactly. The contacts still set
the occasions for motion. The joint system is periodic. Neither the
disappearance of all frequency locking nor independent physical time
follows.

### Same contact return, different private states

Set Mᵢ = 4mᵢ. Feed the rotor's first-quarter indicator into the original
actuator as its disturbance bit z. If initial phases are uniform and
independent of the trial inputs, and controls use only the signs or an
independent tape, every stroke preserves conditional uniformity.
Consequently z has probability 1/4 on each use. The expected swap
expense is unchanged because charges add and settlement is independent
of z. Correlation between uses is allowed. Thus the linear lottery in
the first experiment cannot itself favour the predictor on this basis.
This claim needs fresh starts for each proposal. It need not hold if
successful rotors are carried into subsequent trials.

Now retain the rotors through a long supply run. Write the private
positions at one complete row as 4jᵢ + bᵢ with 0 ≤ bᵢ < 4.
Every fourth row has the same public sign. On those rows the free
motions have positions

    4 ((s + jᵢ) mod mᵢ) + bᵢ.

For pairwise coprime mᵢ ≥ 5 the Chinese remainder theorem gives every
combination of quotient phases before s reaches the product of the mᵢ.
Choosing quotient 0 or mᵢ−1 gives every pattern of first-quarter bits.
For m = (5,7,9,11) there are 3,465 private tuples and all 16 masks
at a fixed public sign. Every fixed isometry above shows one tuple on
this subsequence. Equal periods and equal starts under prediction give
only two masks. Coprimality is supplied. Primality is unnecessary.
Full coverage can require a product-sized supply and implies neither
positive entropy rate nor independent random decisions.

### A resource that rewards the distinction

Change the load. Put one unit of usable fuel at each private position
with no refill. A visit consumes the unit if present. A reversible
implementation can exchange a filled cell with an empty collection
slot and keep both states. This bank is an additional physical
assumption. Its preparation, replenishment and control costs would be
needed for a closed thermodynamic cycle.

Use five visits, including the initial position q = 3 on a 20-position
rotor. Join the alternating stream at an unknown, equiprobable phase.
The receiver may use one initial cue, then must commit to four binary
reflection commands, with b = 0 and no further observations. A receiver
given the row number for free would already know the phase.

The two possible drive words are 0101 and 1010. Relative to any one
command tape, their mismatch patterns are complements. Two consecutive
mismatches return the rotor to its earlier position. If neither pattern
has consecutive mismatches, the patterns alternate and both return in
four steps. Thus at least one phase gives a repeat. At most nine fresh
cells can be reached across the two trials. No random mixture of blind
tapes beats 4.5 in expectation.

Suppose the cue favours phase 0101 with posterior probability p ≥ 1/2.
For the other forecast complement the tape. Here are the actual visits.

| Commands | Drive 0101 | Drive 1010 | Mean units |
|---|---|---|---:|
| 0101 | 3,4,5,6,7 | 3,18,3,18,3 | 2 + 3p |
| 0111 | 3,4,5,16,17 | 3,18,3,4,17 | 4 + p |

**Letting the third predicted kick through attains the optimum.**
The best phase can contribute at most five units and the total at
most nine. The second tape attains both bounds. At p = 3/4 the two
strategies earn 4.25 and 4.75, respectively. The latter beats the blind
optimum for a cue cost below 1/4. A perfect cue gives a tie between the
two informed strategies. Visits count energy at the specified load.
There is no reward for matching or opposing the drive.

Let P and Q be the distributions of any finite message under the two
starting phases, with equal prior weights. Optimise the tape separately
at each message. Summing the larger of (5P + 4Q)/2 and (4P + 5Q)/2 gives

    optimal mean = 9/2 + TV(P,Q)/2,     TV(P,Q) = (1/2) ∑ |P − Q|.

The Lean theorem `channel_optimum` proves this as an attained maximum
over all deterministic message-to-tape maps. Randomisation only averages
such payoffs. The factor 1/2 comes from this particular load and prior.

Split a cue of accuracy p into n bits by taking n−1 independent fair
bits and setting the last so that their parity is the cue. Omit one
bit and pairing the two possible completions makes every remaining
word equally likely under either phase. Every proper subset has zero
fuel advantage. Together the readers recover the cue and gain p − 1/2
units before communication expenses. This construction supplies the
distributed code. It does not derive its origin.

**Counterexample.** Permit independent translations before each kick.
The same blind tape 0111 with offsets (0,3,0,0) reaches five different
cells under both phases. A richer actuator eliminates the value of
the cue here. We also have no bound for a receiver that reads its
position or the incoming sign between commands.

## Verification

Run `python3 -B kit_invasion.py` beside `kit_outage.py`. The exact
checks cover 65,536 local draws, 960 comparisons of directed proposals
with the short boundary tables, 50 backward solutions of the hitting
equations, 18,596 fixed controls, 2,448 pairs of blind tapes, 51
posteriors and 21 distributed channels. The printed large-ring numbers
are rounded from fractions. The reported probability ratio compares
the same single reader under two supply laws.

Check `KitInvasion.lean` with Lean 4.36.0 and Mathlib. The 40 theorems
include the payoff comparisons conditional on the table, the scalar
fixation recurrence and limits, the rotor inverses and returns, the
optimal cue payoff and the private pattern construction. The probability
law, physical accounting, finite table enumeration and reduction of the
ring to one block are separate arguments. The two experiments leave
open how the substrate supplies directed access to fresh resources,
whether private feedback helps the rule invade in the same competition,
and how the coupling law itself might evolve.
