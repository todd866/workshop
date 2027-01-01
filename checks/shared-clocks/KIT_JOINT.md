# Can protecting private motion make a shared clock worth its cost?

[Lean proofs](KitJoint.lean) · [Exact checks](kit_joint.py) · [Previous separate experiments](KIT_INVASION.md) · [Local queues](KIT_OUTAGE.md)

**Yes, in this resource model.** Each link draws fuel from a wheel.
When an alternating signal traps the wheel in a short cycle, the wheel
quickly returns to empty cells. A controller can predict the next kick
and cancel it. The wheel then reaches fresh fuel. This changes what
the population loses when incompatible starting choices jam the loop.

Give a link a second, separately priced capability. It can read both
initial signs and keep the offer showing zero when they differ. When
this rule spreads, it establishes a common count from independent
starts. The population copies links in proportion to work earned on
the **same fuel wheels**. No score tests agreement or counts dimensions.

| Private motion | Advantage of a wide block of clock readers | Chance one reader takes over 4,096 sites |
|---|---:|---:|
| Passive | −1/160 | 0.00982% |
| Predict and cancel | +1/32 | 0.13690% |
| Neutral copying | 0 | 0.02441% |

The clock reader loses on its first encounter in expectation in both
cases. Under prediction, a large enough block can grow because nearby
offspring share the return from preventing jams. Even then, most
single founders die out. These probabilities concern eventual takeover
under continued copying, with one introduction and no further mutations.

The result has two important limits. A population given coordinated
wiring in advance can do better. And once readers can skip some
measurements, the outcome can depend on a four-way relationship that
no triple reveals.

## What is supplied?

Four consecutive carriers play as the four link owners of a temporary
loop. The loop has four posting sites. A proposal chooses a carrier,
a direction and one of its four windows uniformly. Each window starts
afresh. An accepted copy goes next to the parent, moves the intervening
carrier along and displaces the carrier two positions away. Keep the
displaced bit for each copied bit, as in [the insertion model](KIT_INVASION.md).
No common phase, designated leader, permanent four-person team or
chance of receiving a clone is specified.

### Local service

Use the [one-slot queue](KIT_OUTAGE.md) with five extra posts at
**every** site. Each site offers a fair, independent first sign and
alternates on its own posts. Equal first signs settle. Otherwise one
offer is retained. D leaves an independent fair switch alone. C keeps
zero, paying 1/4 if the switch moves. The mean C expense is 1/16.
Choosing one instead is equally available.

Write qᵢ = +1 for a pending offer from the left, −1 from the right
and zero for an empty link. A site may post while it has stock and
its incident pair (a,b) satisfies a ≥ 0 and b ≤ 0. It changes the
pair to (a−1,b+1). Take any maximal legal execution. Stock is a
finite posting capacity. It does not fund copying.

If all q are +1 or all are −1, no post is legal. Otherwise every
site completes five posts. To see this, orient each zero-cost blocking
dependency towards the neighbour that must advance first. On this ring
the only possible directed cycles are the two jams. When acyclic, a
topological rank and the uniform target of five posts meet the premises
of `KitOutage.advance`. Thus a short terminal execution is impossible.
Each link settles five pairs plus one if the first signs agreed.
The settled signs alternate, independent of the interleaving.

For all C, qᵢ = pᵢ₊₁ − pᵢ for the initial bits p. The offsets sum to
zero, and post k at site i belongs to row k−pᵢ. Its sign is the row
parity. This assignment extends to a cycle of any length, with more
stock for additional rows. Keeping one instead gives the negative
offsets and the same parity agreement. Aligned rows are an ordering
of matched contacts, with no requirement of simultaneous posts.

### One fuel bank

Each link has a private circular bank of M cells, initially two units
per cell. The experiment uses M = 20 and a uniform independent starting
position. Every settlement swaps the addressed contents into a fresh
empty collector. The cell is now empty. A revisit recovers nothing.
The swap is invertible with the collector retained. Every site has the
same capacity. In contrast to the previous experiment there is no
sign-dependent actuator price and no additional work from settling.
**All** gross receipts are the contents of these cells.

The first settlement visits the initial position. Before each subsequent
one the receiver chooses a binary command c. The incoming sign x and
the command each act by reflection for one, identity for zero. With
R₀(q) = q and R₁(q) = −q, the combined action is

    q' = 1 + Rₓ(R꜀(q))  modulo M.

Each step is invertible for fixed controls. A passive receiver leaves
c = 0. A sensor costs 1/16 per trial, whether useful or not. It can
use the first settled sign to choose a tape of up to five commands.
Predicting alternation gives c = x and the free motion q' = q+1. One
phase bit toggled on each settlement implements the rule. The queue
switch and the private controller have separate inputs. A blind tape
cannot read the switch, the signs, the rotor during the run or a public
row number. Giving it the phase for free would remove the sensing cost.

The four owners divide gross work equally, add a common reserve of 1/2
each and pay their own fees. If L fresh cells were visited in total,
the proposed parent gets

    8 + 8L − 4[its switch moved] − [it has a sensor]

tickets out of 200. There are at most 24 visits, so the realised
lottery needs no clipping. The reserve, prices, blank registers,
directed use of stock, fresh trials and supply of proposals are model
inputs. The local reversible operations alone do not derive a
thermodynamic arrow or an autonomous law of reproduction.

## Why prediction changes the outcome

With prediction, six consecutive positions are distinct for M ≥ 6.
There are on average two initial agreements. Counting five further
visits on all four links gives 44 gross units in expectation before
subtracting jams. A jam requires alternating initial signs, so all
four links lose exactly five visits, worth **40** units together.

A passive rotor repeats after four steps. With one starting sign the
positions in a cycle are q, q+1, −q, 1−q. With the other they are
q, 1−q, 2−q, q−1. For even M ≥ 6 two starts in each case give two
distinct cells and the other M−2 starts give four. Both the fifth
and sixth visits are repeats. The gross amount at risk in a jam is
therefore **32(1−1/M)** units on average.

Let Gⱼ be the expected gross work with j consecutive C links and the
remaining links D. For j = 0 or 1 a jam has probability 1/64. The
initial signs must alternate (1/8), and all switches must choose the
same direction (1/8). At least two adjacent C links prevent either
jam. Thus G₀ = G₁ = base − T/64 and G₃ = G₄ = base, where T is the
amount at risk.

For two blocks of at least five carriers each, subtract the expected
scores of the two eligible D parents at one boundary from those of the
two C parents. As in [the window count](KIT_INVASION.md#which-part-of-the-copying-rule-matters),
the four windows of each parent give

    Δ = [3(G₄−G₀) + G₃−G₁]/16 − 2 × (extra fee)
      = (T−32)/256.

This is a difference of work scores. Lottery normalisation multiplies
both sides by the same positive factor. The exact threshold is 32
units at risk. Prediction changes which side of that threshold the
same queue occupies. Replacing the nearest neighbour instead gives
−3/128 even with prediction.

### Two successive introductions

Start with passive D. A predictor in that population adds 269/80 gross
units per changed link, averaging over real jams at M = 20. The benefit
to its own quarter share exceeds the sensor fee. After this first
programme has fixed, introduce one C link with the same predictor.

| Single change | Boundary gap | Takeover at N = 4,096 | Limit as N grows |
|---|---:|---:|---:|
| Add prediction to D | 1803/640 | 11.2789% | 11.2789% |
| Add C after prediction | 1/32 | 0.13690% | 0.13642% |
| Add C before prediction | −1/160 | 0.00982% | 0 |

The [fixation recurrence](KIT_INVASION.md#from-drift-to-a-single-founders-chance)
uses the exact four boundary ratios at each end. A positive interior
gap gives a strictly positive large-ring limit, a negative gap gives
exponential suppression. For one fresh introduction at each specified
stage the joint probability tends to approximately 0.01539%. These
are supplied edits. A single introduction carrying both changes also
has a positive limit. We do not derive a mutation schedule or require
one unique historical order.

If the three other links are independently drawn with C frequency f,
the jam probability conditional on a D focal link is (1−f²)/64.
With C it is (1−f)(1−f²)/64. The personal advantage of C is

    40 f(1−f²)/256 − 1/16 < 0   for every 0 ≤ f ≤ 1.

This is a conflict between personal and group returns under different
assembly rules. Within any given mixed window everyone receives the
same gross share and only C pays for moving its switch.

## Could a cheaper programme beat it?

For each alternative, compare a wide block of C predictors to a wide
block of the alternative. These are pairwise drift tests. The results
do not classify the dynamics of arbitrary mixtures of many types.

Allow all 16 deterministic mappings from the left sign and the initial
switch bit to a direction at a disagreement. Include free prewired
constants. Let a and b be the probabilities of choosing left on a
left zero and a left one. Each is 0, 1/2 or 1. A switch starting fair
must move with conditional probability at least the distance of the
desired probability from 1/2. Averaging and using the triangle inequality
gives a mean fee of at least |a−b|/16. The free constants meet this
weaker bound too. Against C, the jam probabilities at j = 0,1 are

    J₀ = [(ab)² + ((1−a)(1−b))²]/8
    J₁ = [ab² + (1−a)²(1−b)]/16.

They follow by conditioning on the two possible alternating starts.
For j = 3,4 they vanish. With perfect prediction, each alternative
other than the two full sign conventions loses by at least 1/32 in
the boundary comparison.

For each gate, allow 32 blind tapes, or 32 × 32 informed tables choosing
a tape from the first sign. Charge the sensor price to every informed
table. The unrestricted blind price is also tested separately.

* **Blind.** At the two equally likely agreeing starts 00 and 11,
  the same tape faces complementary mismatches. At least one of the
  two paths revisits a cell within five visits by the
  [four-command argument](KIT_INVASION.md#a-resource-that-rewards-the-distinction).
  Each start has probability 1/4 and a lost cell costs two. Thus a
  blind link loses at least l = 1/2 in expectation before jams. Its
  loss is the same across contexts if we count the potential visits
  that a jam would remove. Then G₀ ≤ 44−4l, G₁ ≤ 44−3l, G₃ = 44−l
  and G₄ = 44. An extra fee at most 1/8 leaves a gap of at least 3/16.
* **Informed.** Every command prefix permutes the starting position.
  Any adjacent pair of commands with at least one mismatch gives a
  two-step return from some start. Uniform initial positions therefore
  make any non-predicting tape lose work on a six-visit drive. Let H be
  the sum of its two conditional six-visit losses, one for each first
  sign. Against four rivals the aggregate loss is at least H from
  agreeing starts alone. A single rival loses at most H since losses
  accumulate with visits. Substitution in the gap improves the C
  predictor's margin by at least H/8. This uses tapes chosen without
  access to the initial private position.

Of 16,384 informed programmes and 512 blind ones, the two ties with
the reference programme are exact predictors choosing zero or one,
including the reference itself. In mixed contiguous blocks of these
two conventions every window contains adjacent equal conventions,
so their interface is neutral. No preference for an absolute sign is
in the fuel rule.

**A stronger competitor wins.** Give the population an alternating
assignment of fixed left and fixed right switches and perfect prediction.
Each window avoids both jams and saves the switch fee. It requires a
prearranged pattern across carriers. Other controls, including arbitrary
translations of a rotor, can also change the comparison. The result
concerns inherited local rules in the stated class.

### How much private motion remains?

All the predicted earnings are unchanged if the private sizes vary
independently with Mᵢ ≥ 6. During six visits each rotor preserves its
initial offset under free translation. For longer deployments with
Mᵢ = 4mᵢ and pairwise coprime mᵢ ≥ 5, the
[private phase theorem](KIT_INVASION.md#same-contact-return-different-private-states)
gives every combination of quotient phases at a fixed public sign,
provided sufficient contacts are available. The five-post contest
does not supply a product-length trajectory. It rewards access to
fresh cells and leaves the longer periods undetermined. A population
with equally sized wheels can tie.

## A four-way relationship reverses the winner

Allow the rival to read the same sign as C but occasionally skip the
measurement. It then uses its fair latch and saves the switching charge.
These decisions are independent of starting signs and latches. Both
types predict private motion. Write e,a,b,c for the probabilities that
all switches in a specified set of one, two, three or four rivals skip
reading. Assume exchangeability within a trial.

At an alternating start, a jam in one direction needs two opposite
links to skip and choose the contrary direction. The other two must
keep the compatible direction. With skip indicators Xᵢ, averaging the
two directions gives J₀ equal to the expectation of

    X₁X₃(1−X₂/2)(1−X₄/2)/16.

With a full reader in position four only its compatible direction
remains, giving J₁ as the expectation of X₁X₃(1−X₂/2)/32. Expanding,

    J₀ = (4a−4b+c)/64,      J₁ = (2a−b)/64,
    Δ = [5(14a−13b+3c) − 16e]/128.

Draw four independent fair connector bits. At each link take the XOR
of neighbouring bits. Optionally invert one connector comparison.
This fixes the parity of all four differences. Retaining any one
original bit and the inversion convention allows reconstruction.
Any three differences are independent fair bits because specifying
them fixes the fourth and leaves two original words.

Skip when the difference is one and an independent local gate opens
with probability 5/8. The latter parameter was chosen to straddle the
sign change in the formula above. Each triple consists of independent
skip decisions of probability e = 5/16 in either wiring. Only c
changes, from 2e⁴ to zero. The inversion can be placed anywhere.

| Wiring | Gap for full readers | One full reader taking over 4,096 sites |
|---|---:|---:|
| Ordinary loop | +4535/4194304 | 0.026835% |
| One inverted comparison | −605/524288 | 0.021938% |
| Independent skips | −305/8388608 | 0.024304% |

The finite differences are modest. The two signs give different limits
of fixation probability for large populations. Both supplies still
allow single founders to fail, and the loop wiring is given.

### When does common exposure protect readers?

In a second family a fraction s of trials uses one common skip decision
of probability e. Otherwise each link independently skips with probability
e. Substituting a = se+(1−s)e² and likewise for b and c gives

    Δ = e[20s − 16 + 5(1−s)e(2−e)(7−3e)]/128.

The full reader has positive wide-block drift for every 0 < e ≤ 1
**exactly when s ≥ 4/5**. Below this threshold a sufficiently small
skip probability saves a first-order expense while independent errors
only jam in pairs. A common skip makes those failures first-order too.
The opposite-polarity variant adds a nonnegative term to the gap in
this family. The threshold concerns this particular mixture. It is
not a universal minimum for correlated motion.

## Verification and open questions

Run `python3 -B kit_joint.py` beside `kit_outage.py` and
`kit_invasion.py`. The checks cover 82 distinct queue starts, 24,320
phase and latch profiles, 5,120 paired blind paths, all 16,896
programmes above and 242 intermittent comparisons. Fixation uses
rational arithmetic, with an independent recurrence check at four
smaller sizes. The percentages above are rounded.

Compile `KitOutage.lean` and `KitInvasion.lean` in a Mathlib environment,
include their compiled directory on LEAN_PATH, then check
`KitJoint.lean`. The 34 new theorems cover uniform terminal counts
given a rank, closure, the rotor arguments, cost and gap inequalities,
the finite gate bound, moment formulas, wiring identities, the sharp
common-exposure threshold and fixation comparisons given the ratio
list. The assembly of the stochastic model, queue rank construction,
derivation of the jam probabilities from independent inputs, finite
enumeration and physical interpretation are separate arguments.

We have connected local timing and private motion through one fuel
source. The next missing mechanism is endogenous formation of the
contact graph and the recurring trials. The model still supplies local
oscillators, reversible actuators, inherited gate choices, a stock-rich
boundary and an oriented process for using them. It does not derive
the origin of time, spatial geometry or a closed thermodynamic cycle.
