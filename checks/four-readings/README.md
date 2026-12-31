# Can two signals with identical three-reading statistics reverse selection for a shared clock?

[Lean proofs](KitRecharge.lean) · [Exact checks](kit_recharge.py) · [Queue definitions](KitRelay.lean) · [Reproduction](#reproduce-the-example)

A receiver can spend energy on one exchange while its reserve still
reflects the previous exchange. That short memory lets a relationship
among **four** signs change which family takes over a finite habitat.

We found two 28-post signals with the same power spectrum. Randomise
the starting position and the overall sign of each signal. Every
choice of three reading positions has the same joint law in both
ensembles. Yet the same costly convention wins more than half the
boundary contests under one signal and less than half under the other.

| Input to both families | Consecutive losses per 28 on a slipped route | Chance the costly family advances | Chance it takes all 64 patches from one |
|---|---:|---:|---:|
| Losses together | 2 | 37/64 = 57.8125% | 27.0270% |
| Losses separated | 0 | 91/192 ≈ 47.3958% | 0.01392% |

The last column assumes continued independent contests until absorption.
The ratio is between 1,941 and 1,942. The difference is amplified by
repeated competition. The single-contest effect is about 10.42 percentage
points. These numbers describe this model. A win means taking one more patch.
A shared clock here means a **common count for paired events**. Both
signals repeat after 28 posts. No leader or external schedule specifies
when a site posts or how long an exchange takes.

The reason for the reversal is simple. Both signals cause six losses
per cycle on a misaligned route. With two units in reserve, a receiver
can survive isolated losses. Two in a row exhaust it. If the receiver
can use both output ports, the costly convention loses its advantage
under both signals.

## How can a counting error physically affect a payment?

Each of two members has a sender and a receiver. Each sender posts to
both receivers. Each port holds one pending offer at most. Posting signs
alternate. Senders start at signs pᵢ, receivers at rⱼ, all independent
fair bits. On a mismatch a receiver keeps the offer with sign cⱼ.
The inherited programme chooses cⱼ as a function of its own first
sign rⱼ. We allow all four such functions.

* C₀ and C₁ keep a specified sign on a mismatch. They must distinguish
  which offer carries that sign.
* The two cheaper programmes keep their own offer or the incoming one
  unconditionally. Write F for either. They implement c = r or c = 1−r.

The sign used to keep an offer is distinct from the private waveform
carried by that offer. A constant choice of c still passes a varying
waveform. The two roles have different costs specified below.

The initial pending amount from sender i to receiver j is

    qᵢⱼ = (1−2cⱼ)(rⱼ−pᵢ).

Equal first offers settle. Otherwise +1 retains the sender offer and
−1 retains the receiver offer. For Xᵢ and Yⱼ subsequent posts the
queue is qᵢⱼ+Xᵢ−Yⱼ. A sender can post when all its queues are
nonpositive. A receiver can post when all its queues are nonnegative.
These rules keep every queue in [−1,1]. Posts are local. There is no
stipulated order between eligible sites.

At receiver h, sender i's post k pairs with receiver post k+qᵢₕ
after startup. Each receiver routes the two incoming signals to the
opposite senders, matching by its own post number. The two paths
deliver to sender j's slot m the following indices from i's private
stream, where Jᵢⱼ = qᵢⱼ−qⱼⱼ.

| Path | Index from i |
|---|---|
| Through j's receiver | m − Jᵢⱼ |
| Through i's receiver | m + Jⱼᵢ |

The indices coincide exactly when the two directions admit a common
count. In that case hⱼ−hᵢ = Jᵢⱼ for suitable sender heights and
the receiver at j has height hⱼ+qⱼⱼ. Subtracting a site's height
from its post index labels paired offers identically. On a slip,
the two incoming indices are m−1 and m+1 in some order.

A slip occurs precisely when pᵢ and pⱼ differ **and** cᵢ and cⱼ
differ. This one event affects both directions. Its probability is
zero for like C programmes, one half for opposite C programmes, and
one quarter for any pair involving F. Every pair's law follows from
the same 16 initial sign assignments. A population using one C
convention extends to any graph of these untwisted links. Assign
each sender height pᵢ XOR c and each receiver height rⱼ XOR c.
All paired offers then have consistent labels for every starting
assignment. No programme needs to calculate the heights.

### Local availability and energy

Each sender has a finite signed train. At source index n a two-unit
pulse splits into two unit-energy arms with the same amplitude sign
xₙ ∈ {−1,+1}. Different senders can use different trains. At the
other end a balanced mixer maps the arrivals a,b to
((a+b)/√2, (a−b)/√2). It is its own inverse. Only the first output
charges the local reserve, providing either two units or zero. Both
outputs together retain two. There is no test of a count or a
programme name in this energy rule.

Use T = 108 reads. The first three additional posts establish the
pipeline. Just before sender j posts m+2, for m = 2,…,109, the load
reads slot m. This cannot require a future offer. Legality implies
Yₕ ≥ m+1+qⱼₕ, and the lower queue bound gives
Xᵢ ≥ Yₕ−qᵢₕ−1 ≥ m+qⱼₕ−qᵢₕ. Both paths have therefore delivered
the required signals. Delay storage for those paths is supplied.
Posts stop at T+3 or when the sender depletes its reserve.

The reserve starts at two. Spend one unit to operate the load, put
its return into the reserve up to two and save any overflow for
copying. An empty reserve cannot operate the next load. If u is
the useful energy, each active read satisfies

    old reserve + u = new reserve + surplus + 1.

An intact route restores its full reserve and pays one unit of
surplus per read for **every** input sequence. A slipped route loses
one unit whenever xₙ differs from xₙ₊₂. Two such losses in a row
stop even a full reserve. A success between them can restore the
missing unit, foregoing one unit of surplus.

A sender sends at most 110 loaded pulses, for indices 1 through 110.
At most 216 of the 220 incoming energy units per member are presented
to the 108 loads. Boundary packets, unused stock and the other output
are accounted for outside the load. The initial offers and final
flush need no loaded pulses. The source is prepared raw stock.
Recharging the working reserve does not regenerate the source.

### Does the posting order change the outcome?

For each sender compute its potential stop count from its incoming
train, ignoring a possible earlier stop by its partner. Use this as
a cap, including the three startup posts. The local availability proof
makes these caps valid on every realised prefix. Receivers have cap T+3.

Each edge gives the inequalities X ≤ Y+1−q and Y ≤ X+1+q.
Each increment is allowed exactly when the site's cap and all these
upper bounds permit it. In any terminal state every site attains
its cap or one of its bounds. Following tight bounds must reach a
cap. A cycle would have to use only zero increments, impossible
because all initial queues at a receiver have the same weak sign.
Hence each final value is the minimum over paths to caps of the cap
plus the path weight. This also proves independence of legal order.

With no slip every cap is T+3. With a slip, the path from either
sender to the other through a receiver costs one on the shorter
route and three on the other. So if the potential read counts are
a and b, including the fatal read, actual read counts are
min(a,b+1) and min(b,a+1). Fatal reads generate no surplus.

## Which programme expands?

Copying uses supplied blank sites. A completed copy takes two units
for its reserve and eight for construction. The two C programmes
pay two more for the sign-selective gate. These are example prices.
An implementation of a faithful bit copy can use the reversible map
(parent, blank) ↦ (parent, blank XOR parent) on a prepared zero.
This does not explain how blanks or gates originate.

A family has two parents with the same programme and independently
prepared posting signs. Each parent buys whole sibling pairs using
its own surplus only. One pair costs 24 for C and 20 for F. Leftovers
cannot be pooled. In a habitat of 64 patches choose any boundary
between the two competing families before reading their new inputs.
Each family sets aside one pair to replace itself. Each further pair
is a bid for the adjacent patch. Choose one bid uniformly. The
winner places the reserved pair and the winning pair. A family with
zero or one pair has no bid and loses. Each contest starts with fresh
independent posting signs and newly supplied wave trains. The programme
is inherited. Starting phases and the state of the reserve are reset,
with the reserve paid for by the copying price. A C family always provides
seven bids, so there is always a winner at a C versus F boundary.
The two winning pairs start with paid reserves.

An intact C family has two parents with floor(108/24) = 4 pairs each.
An intact F family has five per parent, or nine bids after reserving
one pair. C wins with probability 7/16 in the absence of an F slip.
On an F slip write b for F's number of remaining bids. Overall

    P(C advances) = (3/4)(7/16) + (1/4) E[7/(7+b) | slip].

This competition has no bonus for synchronisation. The choice of a
uniform bid is substantive. If the largest bid count always wins,
C loses every no-slip encounter and can win at most a quarter of
contests. Giving the load both mixer outputs also removes the
advantage. The two families then face 7 versus 9 bids on every trial.

## Why three readings cannot predict the winner

Use either row as a periodic source, with zero denoting amplitude +1.
Choose a uniform cyclic shift and an independent fair overall sign
for each source. The rows are examples found by searching over
cyclic patterns of differences at distance two.

    Together    0011111110110101010101000000
    Separated   0111010100000000101111110101

Both are balanced and have least period 28. The numbers of unequal
pairs at lags 0 to 14 are identical, with the remaining lags given
by reflection.

    0  14  6  14  10  16  14  18  16  16  18  14  18  14  16

At each lag the cyclic correlation is one minus twice the mismatch fraction. Expanding
the squared discrete Fourier coefficients groups their terms by lag,
so equality of the correlations gives equality of the power spectra.
For any three sampled signs X,Y,Z the common random sign removes all
odd moments. The probability of a target triple a,b,c is

    (1 + ab E[XY] + ac E[XZ] + bc E[YZ])/8.

Consequently even the entire three-reading distribution agrees for
every choice of indices. The overall sign randomisation matters for
this stronger result. It has no effect on a load.

Let Dₙ = (1−xₙxₙ₊₂)/2 be the indicator of a loss on a slipped path.
Both rows have six such losses per 28. But DₙDₙ₊₁ contains the term
xₙxₙ₊₁xₙ₊₂xₙ₊₃/4. The four-sign mean is 3/7 in the first ensemble
and 1/7 in the second. The adjacent loss counts are two and zero.

* Together, every starting phase stops by read 20 with at most 15
  surplus units. No F parent can fund a pair. Stopping its partner
  early cannot improve that return.
* Separated, every starting phase completes all 108 reads with 60–64
  surplus units. Each F parent funds three pairs. Five bids remain.

These bounds do not require averaging over starting phases. With
p = P(C advances) and r = (1−p)/p, the two outcomes give p = 37/64
and 91/192. Each boundary contest changes the occupied C count by
one. With fresh independent unread starts its hitting probability Hᵢ
satisfies H₀ = 0, H₆₄ = 1, Hᵢ = pHᵢ₊₁ + (1−p)Hᵢ₋₁. Successive
differences have ratio r. Hence H₁ = (1−r)/(1−r⁶⁴), giving the
opening table. This comparison changes the inputs to both families
together. The programme inherited by C chooses which **posting sign**
to retain. It does not flatten or reconstruct the private waveform.

A four-reading statistic distinguishes this pair. It need not
determine survival for arbitrary sources. Longer histories can
matter to other reserves. Nothing here establishes a universal
advantage of higher entropy. Both witnesses are periodic.

## Reproduce the example

From a checkout of Workshop, run the following with Python 3.10 or later.
The [checker](kit_recharge.py) uses only the standard library. It enumerates
the signs and starting phases without random sampling. All comparisons
use integers or fractions.

```sh
python3 -B checks/four-readings/kit_recharge.py
```

Expect 745 queue and cap combinations, 784 matching relative triples,
fourth moments 3/7 and 1/7, and advance probabilities 37/64 and 91/192.
The checker also enumerates 784 starting-phase pairs per row, verifies
the hitting recurrence at each interior state, and recovers 7/16 with
both output ports available.

For the Lean check use the repository's
[Lean 4.36.0 toolchain](../../lean/mathlib/lean-toolchain) and
[mathlib revision](../../lean/mathlib/lake-manifest.json)
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. With those dependencies
installed, run from the Workshop root. The temporary directory holds
only the two source files and their local build products.

```sh
D=$(mktemp -d)
cp checks/four-readings/*.lean "$D/"
cd lean/mathlib
lake env lean -DwarningAsError=true --root="$D" -o "$D/KitRelay.olean" "$D/KitRelay.lean"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean -DwarningAsError=true "$1/KitRecharge.lean"' sh "$D"
```

[KitRelay](KitRelay.lean) checks the queue offsets and the consistency
test. [KitRecharge](KitRecharge.lean) checks the slips, energy balance,
reserve updates, cyclic lag counts, three-sign identity, four-sign sums,
phase bounds, reversal and integer ratio certificate. The written
argument connects those results to the queue dynamics, averaging over
signs, competition and the absorbing walk. Those steps have not all
been formalised in Lean.

The mixer is reversible. The experiment also needs prepared energy,
blanks, storage, an inaccessible output and a rule for replacing spent
parents. These assumptions leave the origin of irreversible records
and the evolution of the available gates open. This is a finite example
of selection between supplied rules. No claim about the origins of
life or physical time follows from it alone.

For a related model see [how arrival order can carry information
within a shared count](../phase-order/).
