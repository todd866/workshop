# Can a costly copying rule spread through a shared clock despite a local disadvantage?

[Lean proofs](KitGate.lean) · [Exact replay](kit_gate.py) · [Physical trial](KIT_YIELD.md) · [Joining clocks](KIT_GRAFT.md)

Yes, in this model. In each mixed contest the cheaper rule gets at least
as many immediate admissions in expectation, sometimes strictly more.
Yet with probability one, **every sufficiently long chain of recruitment
from a given founder spends more than half its steps copying an agreed
turning direction**. This includes chains founded by the cheap rule.
There is positive probability
of arbitrarily deep recruitment from any funded starting type.

Only four of 25 available rules copy. No success test rewards copying.
A copied direction does not set a phase, firing rate or global time.
Different local rates can use the same recurring events to take turns.

Three controls locate the effect.

| Change | Consequence for continued recruitment |
|---|---|
| Redraw both rules at every new link, keeping the copying devices available | Dies out almost surely |
| Keep inheritance but give every reversible gate a fair auxiliary bit | Dies out almost surely |
| Use only the cheap rule and always offer the lower quote | Positive survival probability |

These statements refer to depth of descent into fresh material. A group
can keep operating after recruitment stops. An infinite limit needs an
unbounded supply. The bounds do not imply fast or likely establishment.

## What competes?

Use the same local triangle as [the paid trial](KIT_YIELD.md). Each
link has a cyclic word specifying which endpoint may next use it. A
site may act only when both its links give it a turn. On each action
its angle advances by a third of a turn in its private direction.
A paid offer transfers a copy of the current word and the two endpoint
directions to a neighbour drawn independently and uniformly from the
128 initially stalled triples. The three trial phases are freshly
uniform. Thirteen uses of the offered link fund a join at the returning
cursor. This joining account is separate. A failed trial yields no
children and gets no refund.

The other two links of an admitted triangle have accounts of their own.
At each use, a reversible sum and difference mixer fed one unit gives
the accessible port 1 or 1/4 unit, according to whether the phases agree.
The other port keeps the remainder. The old calculation checked that,
conditional on proposed words, all sign assignments have the same mean
accessible work and the same laws for one or two consecutive readings.
Their longer histories distribute work differently across purchase
thresholds. The new rule acts before that work is collected.

### A library of reversible local operations

Draw a reference endpoint uniformly. In its frame let x be the fresh
site's fair initial direction relative to the reference, with 0 meaning
the same direction. A paid device takes x and a prepared zero bit. Apply
any bijection of the four two-bit inputs. Read the first output in the
reference frame and retain the second. For example, exchanging x and the
prepared bit puts the new site in the reference direction and retains
the displaced relative sign. No absolute handedness is preferred.

There are 24 permutations. The first output on the two possible prepared
inputs is always zero in four, always one in four and balanced in sixteen.
These are the copy (C), invert (A) and fair (F) classes. A 25th choice,
the cheaper bypass (B), leaves the new site's sign alone. A fair auxiliary
bit makes both inputs jointly uniform, so every permutation then gives
a fair direction.

### Two claims on one account

Each new side link has two slots. One contains the device rule that won
the parent offer. Independently for each link, the other slot duplicates
that rule with probability 99/100 and otherwise takes a uniform draw from
all 25. This supplies heredity and variation. It does not prescribe how
often a site will copy a neighbour. Either slot can win repeatedly.

Measure work in units of 1/252. Each link draws a base quote of 306 or
307 with equal probability, independently of all other inputs, and keeps
it. B pays the quote per offer. A gate pays one extra unit per offer for
the prepared auxiliary. At each use choose uniformly among affordable
slots, debit that price and issue the winner's offer at the current word.
Stop issuing offers when neither fits. Decisions use the link's own turns.
All trial inputs are independent conditional on the offered cursor,
endpoint directions and rule. In particular, no sibling has to wait for
another's trial to finish.

A mixed B and C link with 34 quarter-units has 2,142 spending units.
At quote 306, both slots are eligible for six successive purchases.
The seventh purchase fits only if B won all six. Then B gets it.
The extra chance is 1/64. The only reachable starting cursors at that
balance are LR and RL, so the seventh offer succeeds with probability
1/8. The expected admission advantage is **1/512**. For example, the
proposal LR, RL, RL with all signs alike can give the second side this
balance at LR. Elsewhere in the reachable accounts the advantage is zero.
The comparison credits actual newly admitted triangles to the winning
slot. Swapping the slots has no effect. The same calculation holds for
B against either other paid class. The two slots need not have the same
number of more distant descendants.

These prices were chosen to test the boundary found in the earlier
trial. There is some room to move them. With the surcharge fixed at
one, a low quote strictly between 306−1/7 and 306 and a high quote
strictly between 306 and 307 give the same decisions. In the range from
305 to 308 the only whole-purchase boundaries for the attainable work
amounts are 306 and 308. At the low quote the seventh cheap purchase
leaves less than one unit of slack. Even one earlier paid device removes
it. At 308 an exact fit still counts. The all-low control matters because
the cheap strategy can persist when material is easier to afford.

## How can copying persist?

An offer type records the winner's class, whether the two old directions
agree and the actual cursor. For expected counts only, the eight cursors
can be grouped as (0,1), (2,6), (3,7), (4,5) in the [word order](kit_graft.py).
The replay checks all 64 input types before grouping the 32 rows.
No independence between sibling labels is needed.

Call a parent **marked** if its gate copies and its two old endpoints
agree. The third will then agree with both. A chance match under a fair
rule and a copy from disagreeing endpoints both count as unmarked.

For a lower bound keep only the marked children of marked parents.
Through the first floor(balance/308) purchases both slots can pay. A
winner is a copy with probability 4979/5000, since losing the copy needs
a redraw, a noncopy and a win by the redrawn slot. Extra purchases
are always B. Consequently the retained mean matrix is

    (4979/5000) A / 288,

where A is the four-row equal-sign count matrix of the previous trial,
called agree in Lean. Acting on u = (10000,9513,4732,4776), A gives

    (2894049,2752923,1369356,1382106).

The retained mean exceeds 1.0005 u in every row. A pair of links gives
at most 18 offers, so a list of children has weight at most 180,000.
The Lean theorem survives gives probability at least u[i]/10^9 of reaching
each finite depth from a marked founder. Taking the decreasing limit
gives a positive probability of unbounded depth. From any funded offer
there is positive probability of a copying child, by the redraw mechanism.
A copying child with disagreeing endpoints can produce an agreeing link
and a copying winner on it. Thus the retained process is reachable even
from a founder with no copying device.

## Why must every long path carry the relationship?

A positive chance of one copying family surviving would leave open the
possibility of many successful alternatives. The following bound counts
all paths at once.

Use the positive weights W in [the replay](kit_gate.py), one for each
grouped row. Let M denote the actual mean child counts, z = 199/200 and
r = 99748/100000. With m equal to the mark (0 or 1), the exact checks give

    z^m(i) (M W)[i] ≤ r W[i].

Here is how the compressed arithmetic in Lean relates to the replay.
For an ordinary purchase the probabilities of the four rule classes
are (4975 times the parent indicator plus the respective class sizes
4,4,16,1) divided by 5000. For an extra low-quote purchase a B parent
keeps two bypasses or wins six mixed tosses, with total probability
158488/160000. A paid parent needs a B redraw and six B wins, giving
1/160000. The extra contributes only on the three additional cases
per 288 in row zero for matching signs and row three for opposite signs,
and only half the quotes are low. The equal-parent copy row uses the
matching matrix, the equal-parent inverter row uses the opposite one,
and every other row averages the two. The direct replay uses the actual
rotations and account balances, then verifies that its weighted sums
equal these integer numerators divided by 184320000.

For a path of n offers count the marks on its n parents, excluding the
endpoint. Multiplying the row inequalities through the tree bounds the
expected total endpoint weight discounted by z per mark by r^n W[start].
Every path of length 2k with at most k marks contributes at least z^k.
The probability of even one such path is therefore at most

    W[start] (r²/z)^k ≤ W[start] (99997/100000)^k.

The sum over k is finite. The union bound on every tail tends to zero.
Almost surely there is a finite, random depth beyond which every even
path has more than half its parents marked. Its one-step extensions
still have a strict majority. This is a statement about long ancestry.
It does not claim a majority among the devices alive at a given instant,
a deterministic cutoff or universal phase locking.

## What breaks the result?

For the negative controls give all offers the cheaper price, including
the paid gates. With v = (10000,9473,4724,4720) every fair or inverting
parent has expected child weight at most 0.9987 v[i]. The cursor list
after real payments is always a prefix of this cheaper list. The same
bound therefore applies if all auxiliaries are fair, or if copying
devices are removed from the menu. Expected weight tends to zero.

When both slots are instead redrawn independently and uniformly per
new link, every guaranteed purchase has a uniform marginal winner.
The four copying and four inverting gates balance. The only possible
extra purchase uses B. To apply the bound, expose each admitted link's
balance and cursor before drawing either slot. At each guaranteed
position average its winner's future expected output over the fresh
slots. The result is the fair row, as it is for an extra B purchase.
Linearity suffices even when positions share a slot. Equivalently,
weight each pending list by its expected total cursor weight before
drawing the slots. Its expected next list has at most 0.9987 times
that weight. This control still has successful individual copies.

Finally, if every quote is 306 and every gate B, the four fair rows
act on (10000,9453,4714,4736) with growth at least 1.0002 and the same
list cap. This establishes the positive all-low control.

## What is assumed and what is checked?

The model supplies the two slots, inheritance of their wiring, random
replacement, a relative direction port, a supply of prepared bits and
the prices. The surcharge is a material price chosen in the model.
It is not a derivation of the thermodynamic cost of preparing a bit.
The gate and mixer have inverses. Reversing the entire history would
also require retaining the random choices, payments and displaced states.
The source of fresh low-entropy inputs and of that machinery remains open.

The [joining argument](KIT_GRAFT.md) applies at every finite depth with
local service of trials and pending joins. More depth uses more fresh
material. We have not derived a universal clock, the origin of heredity
or a chemical route to life.

Use Python 3.10+ in this folder. Run Lean 4.36.0 from a mathlib
environment at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 with the
absolute path to the Lean file.

```sh
python3 -B kit_gate.py
lake env lean -DwarningAsError=true /path/to/KitGate.lean
```

Python reconstructs the trials, compares the contest under swapped
slots, checks the controls and verifies the 64 weighted rows against
the compressed formula. Lean checks the gate identities, the exceptional
last purchase, the compressed inequalities and conditional probability
bounds. The mapping from trial histories to the finite rows, the limit
arguments and the physical interpretation still use the written argument.
