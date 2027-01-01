# Can a shared clock spread when each link assigns its own turns?

[Lean proofs](KitTurns.lean) · [Replay](kit_turns.py) · [Integer calculation](kit_turns.cpp) · [Copying and rematching](KIT_REMATCH.md)

A network can keep a common count while its parts advance at different
rates. Two tests separate what the wiring already supplies from what
competition can select.

* **Persistence of an exchange.** On a triangle, 72 of 512 arrangements
  allow indefinite use of the links, given fresh resources. In 66 of
  those 72, sites take unequal numbers of turns per cycle. All the
  remaining 440 arrangements jam by the twelfth move.
* **Selection of a message convention.** On a five-site path the
  [previous experiment](KIT_REMATCH.md) chose a site by a central lottery.
  With only local priorities, the chance of one convention is still
  above 96.25% in the smallest history needed for any site's 128th
  update. Reading the whole network immediately after the middle site's
  update can give about 84.3% under an adverse ordering.

These are different counts. The first concerns turns to replace rules.
The second concerns the numbering of messages the selected rules allow
when deployed. The link priorities impose structure even when there is
no central scheduler.

## What can run without a scheduler?

Each link has a cyclic word. An L gives the next turn to its left
endpoint and an R to its right endpoint. A site may act if all its
incident links give it the turn. It then advances each of those links
by one letter. Each site action is atomic. Local precedence and the
forward sense of each word are inputs.

On a triangle orient the links 01, 12 and 20. Give each one any
rotation of LR, LLR or LRR. These are eight choices per link. There
can be at most one ready site. The test follows the cursors until
they repeat or no site can act. There is no probability calculation
or clock in this test beyond the local turns.

| Ratios of left to right turns | Recur | Jam |
|---|---:|---:|
| All equal to one | 6 | 2 |
| Unequal, product around the loop equal to one | 66 | 42 |
| Product different from one | 0 | 396 |

The thirteenth transfer suffices to distinguish all the viable cases
in this menu. Requiring that transfer tests continued operation without
testing any rate ratio. Two qualifications matter.

First, equal rates have the higher survival fraction within their own
class. There are many more ways to combine unequal rates. Sampling
uniformly over the 512 arrangements gives 66/72 unequal among survivors.
Choosing each word uniformly and then its offset uniformly gives 44/53.
Neither fraction estimates a preference in nature.

Second, each arrow has at most one predecessor. Inspect the preceding
letter on each link. The last site must own both those letters on its
incident links. Two different sites would need the same link. Rewind
the two cursors to recover the unique predecessor when it exists.
A finite partial injection has chains and cycles. A transient cannot
enter a cycle. Filtering by continued operation enriches the surviving
population for compatible arrangements. It leaves open how any component
could change a bad rule, recruit a neighbour or reproduce.

## Why does the ratio condition generalise?

Consider a finite connected graph with at least one link and periodic
words containing both letters. In any infinite execution some site
acts infinitely often. Every neighbour must keep moving too, since
their shared word gives it turns. Connectivity propagates the argument.

There are finitely many cursor positions. Between two visits to the
same positions each link consumes a whole number of periods. If any
site moved, so did every neighbour and hence every site. Let b_i be
the resulting positive count at site i. On each oriented edge ij,

    b_i / b_j = number of L letters / number of R letters.

The product of these ratios round every cycle must be one, using
reciprocals when travelling against the edge orientation. A loop of
three 2-to-1 priorities gives a quick obstruction. For rotated LLR
words every prefix satisfies 2b ≤ a + 2 on an edge with counts a,b.
Around the triangle these inequalities bound every site by two turns.

Consistent ratios alone still permit a jam. For example, three LR
links pointing around the triangle have no ready site. Here is a
finite additional test. When the ratios agree, propagate positive
rational counts from any vertex and clear denominators. Scale further
if needed so each edge uses an integer number of whole periods. Form
one node for each of these site events. Order consecutive events of
each site and consecutive events in each link's indicated prefix.
The resulting directed graph must be acyclic.

* Necessity follows because an infinite execution reaches every one
  of these events. Its restriction orders them consistently.
* Conversely, any topological order executes that block. Each link
  sees exactly its own prescribed prefix, so it returns to its
  starting cursor. The block can repeat while resources last.
* If one such execution exists, any finite legal prefix can continue.
  Take enough repetitions to exceed its count at every site.
  The exchange argument below extends that prefix to the larger cut.

This is a criterion for the priority process. The rules being copied,
the private random draws and the physical state need never repeat.

## Which timing convention is selected?

Use sites 0 through 4 in a line and words LLR, LLRRR, LLLLRRR and
LLLLLRRRRRR. All 1,155 independent starting offsets are included.
A path always has a ready vertex because an orientation of a tree
has a sink. Every unending execution visits every site. The ratios
above fix a returning block with site counts (80,40,60,45,54).
The checker constructs the block for each offset. This periodic
structure comes from the words, before competition begins.

Each turn replaces the site's copying rule. Use the four pairs
(first release, gap) in lexicographic order from {9,10}² and the
five fixed input trains in [make_table](kit_turns.py). For each
candidate, rematch its offspring with those at each adjacent site
as in the [two-parent assay](KIT_REMATCH.md). If E is the mean
number of productive pairs across the balanced matchings, give the
candidate weight

    product over incident edges of ((1 + E) / 13)^32.

Draw in proportion to these four weights. This is a completed local
lottery, using fresh stock, independent random marks and strong
selection. It compares output. Only the final check tests whether
all children share a sender bit or all share a receiver bit. Exactly
two of 1,024 configurations pass, (1,3,3,1,3) and (3,1,1,3,1).
They support opposite sender conventions. The queue offsets then
give a common numbering for matched posts. Giving the reserve access
to both outputs removes the advantage in the underlying assay.

## What does a reading include?

Fix a stack of private marks for each site, indexed by its own count.
Distinct ready sites cannot be neighbours. Neither changes the other's
inputs, so both orders use the same marks and end at the same state.
An enabled event can be moved past every event preceding its first
use in a legal path. Induction then gives identical states for any
two paths with the same starting state and final vector of counts.
More generally, a smaller reachable count vector extends to any
larger reachable one. This permits outcome-dependent choices between
ready sites. A common random stream assigned in order of execution
would require a different argument.

Root the path at the site whose mth event interests us. Its smallest
required history, or cut, includes that event. For each neighbour,
count the neighbour's letters strictly before the mth root letter
on their shared link. Repeat outward with the resulting counts.
Zero requires zero. Every execution reaching the event contains these
prefixes. They suffice because the finitely many required events
occur in a continuing execution, and deleting the extra events leaves
a prefix on every edge. The cut can therefore be executed on its own.

| Fixed local event | Size of required history | Probability across starts and offsets, outward bounds |
|---:|---:|---:|
| 16 | 44–114 | 36.63% to 96.37% |
| 64 | 209–450 | 95.25% to 96.29% |
| 128 | 431–894 | 96.25% to 96.29% |

The last interval also holds at each fixed later local event. Split
off the cut ending 128 root events earlier. On each link the earlier
segment ends at its last required inward letter or is empty. The
remaining segment therefore counts precisely the additional outward
letters required, starting from the shifted cursor. Induct away from
the root. The new cut has fresh marks and starts from one of the
states and offsets already checked. This argument uses fixed event
indices. It gives neither a bound at arbitrary stopping times nor
permanent lock.

## How different can the actual network be?

Immediately after site 2 acts for the 128th time, its two neighbours
must have exactly the counts in its required history. Any extra turn
of a neighbour would have required that very middle event first.
Sites 0 and 4 can have advanced beyond the cut. Their extra turns
follow the last required move of their respective neighbours and
can be put just before the middle event. Neither changes that event.
Any two prefixes of their available runs can be taken independently.

The maximum extra turns are (2,0) for 960 offsets and (2,6) for
195 offsets. The largest total is 604 moves. It was important to
exclude partial runs from the list of maxima. Each leaf cursor follows
an inward neighbour's letter, so it either begins a full leaf run
or still points inward.

The inner neighbours already determine the only convention that can
succeed, if any. Hold each leaf at the first disagreement with that
convention, including its starting value, or let it exhaust its extra
turns. Then fire the middle site. This order needs no foresight.
It succeeds exactly when **every** legal order succeeds for the same
stacks. A mismatch can be held, and the middle move cannot repair it.

For convention s, write p_s for its probability on the minimal cut.
Let l_s and r_s be the probabilities of redrawing its leaf rules given
the correct neighbours. The ideal draws ignore the leaf's old rule.
With possible extra runs a,b the minimum over orders is exactly

    sum over s of p_s · l_s^a · r_s^b.

The lower bound uses the smaller of the two factors at (2,6) and
the lower bound on the cut probability. For an upper bound on the
worst case choose offset index 75, which allows (2,6), and use the
larger factor and the upper bound on the cut probability. The worst
case over all starts, offsets and legal orders lies between **84.29%
and 84.38%**. The upper bound describes an attainable adverse test,
not a prediction of how an unobserved system schedules its moves.

## Reproduction and proof boundaries

Run `python3 -B kit_turns.py` in this directory with Python 3.10+ and
a C++17 compiler. It imports the preceding kit checks and builds the
[integer checker](kit_turns.cpp) in a temporary directory. No data
downloads or random samples are needed. The previous scripts are
available at revision `c73ab87f8`.

For each cut, start with the indicator of the two target states.
Remove a last legal event and average the four possible outcomes
backwards, repeating to obtain bounds for every initial state.
Round probabilities down in units of 2⁻³² and intermediate values
down in units of 2⁻³⁰. A row loses less than 4·2⁻³² in weight and
a dot product less than 2⁻³⁰ more. The maximum previous error cannot
grow under a stochastic average. Add 2n units of 2⁻³⁰ for an upper
bound after n events. Each integer dot product is at most 2⁶².

Python repeats 45 controls by another construction, checks every
reported minimum and compares five pairs of orders using exact
integers after quantising the rows. Intermediate rounding can make
different orders disagree by a few units. The largest observed
discrepancy in the 45 controls is 17 units of 2⁻³⁰. For the 128th
middle event the resulting cut bounds have numerators 1,033,499,342
and 1,033,874,880 over 2³⁰. For bounded ticket sampling, allow 64
rejection attempts per lottery and retain the resident if all fail.
The cursor still advances. The checks allow 894/2⁶⁴ error for the
cut and 610/2⁶⁴ for all the middle event's possible prefixes together.

With Lean 4.36.0 and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
run `lake env lean -DwarningAsError=true /path/to/KitTurns.lean`
from the mathlib project. The [15 Lean theorems](KitTurns.lean)
cover independence of enabled moves, reordering, extension, absence
of dead ends given cofinal paths, segment concatenation, the stopping
rule, conditional uniqueness of a predecessor and cycle arithmetic.
The graph criterion, interpretation of the cuts and probability
calculation combine written arguments and executable checks.

A reversible implementation of the replacement step needs storage
for overwritten information. The triangular cursors alone admit the
inverse described above. Neither result derives the forward sense of
the local words, the resource supply or the selection strength. The
open question is whether local exchanges can change the words that
allocate turns while preserving the information displaced by a change.
