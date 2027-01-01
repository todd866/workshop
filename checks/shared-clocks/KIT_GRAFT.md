# Can a shared clock recruit a stalled neighbour?

[Lean proofs](KitGraft.lean) · [Exact enumeration](kit_graft.py) · [The original turn model](KIT_TURNS.md)

A stalled triangle can start exchanging again when a working neighbour
lends it one link. We found a range where neither kind of link can keep
recruitment going on its own, yet their descendants together can grow
to arbitrary depth with positive probability.

| Offers per new link | Chance that the family reaches depth n as n grows |
|---|---:|
| Five, all links eligible | Tends to zero |
| Six, only equal-rate links allowed to recruit | Tends to zero |
| Six, only unequal-rate links allowed to recruit | Tends to zero |
| Six, both kinds eligible, one equal-rate founding link | 21.192% to 21.193% |
| Six, both kinds eligible, one unequal-rate founding link | 15.666% to 15.667% |

Depth counts descent. It makes no demand on the speed of recruitment.
An old component can keep operating after its opportunities run out.
The result concerns growth into fresh supplied material. It assumes a
specific distribution of stalled neighbours and a way to try out a link
without arresting its donor.

## The physical operation in the model

On the oriented edges 01, 12, 20 of a triangle put three cyclic
switches. Each displays one letter. L permits the first endpoint to
act and R permits the second. A site owning both its incident links
may act, rotating both switches forward by one letter. The eight
possible starting words, with the current letter first, are

    LR, RL, LLR, LRL, RLL, LRR, RRL, RLR.

Call the first two E. Their endpoints share turns equally. Call the
other six U. One endpoint gets twice as many turns as the other.
Of the 512 triples, 72 can operate indefinitely if fuel is supplied.
Exactly 128 cannot make even one move. Each fresh offer draws one of
these 128 stalled triples uniformly and independently. In particular
this is a specified environment, not the distribution obtained by
running every failing triple to its last move.

1. A newly eligible link has K prepared slots. At each of its first
   K uses, just before rotating, it sends a copy of its current cyclic
   word to one fresh triangle. Each offer consumes a slot whatever
   happens next. No test reads the other two words.
2. At the candidate, swap the copy into position 01, retaining the
   displaced switch. The candidate operates separately. Each use of
   01 transfers one unit from a prepared supply to an initially empty
   store. This can be a swap of a filled and an empty cell. The
   attachment consumes thirteen units. A stalled trial simply waits.
   No timeout, score for matching rates or search for a good outcome
   is involved.
3. On collecting thirteen units, freeze the trial. Connect at the
   next local occurrence of the donor cursor corresponding to thirteen
   advances from the offer. The donor can have made other complete
   turns. The two occurrences of 01 now share their endpoints and one
   switch. Retain the spare. Only the two new links receive fresh slots.
   They begin at the actual cursors left by the trial. No phase is
   redrawn. No old link receives another allocation for joining.
4. Treat joining and a site firing as local atomic operations. Service
   pending attachments at the appropriate cursor before advancing it,
   allowing several attachments at one visit. Trials have distinct
   supplies and sites until joined.

Each turn law admits a partial inverse on an isolated triangle. Inspect
the preceding letters to find the only possible last move. The checker
rewinds every successful trial by its actual move count. Swapping a
word back and retaining a move count, the unused copy, records of
joins, spent stock and the order of operations allows reversal with
storage. The rotor does not supply the blanks, the energy gradient or
the attachment machinery. A powered gate with that price is a premise.
There is no microscopic derivation of its construction or of the
direction in which the cells are spent.

## Why can the parts continue together?

Of 8 × 128 proposals, 96 pay for attachment. Every one recurs. Even
ten visits suffice in this menu. At nine visits eight more proposals
qualify and ultimately stall. At thirteen, connecting at the original
offer phase instead of the returned phase would jam 24 of the 96.

Consider two operating networks meeting only along one edge with
identical current word and orientation. Their infinite firing lists
project onto exactly the same sequence on the two common vertices.
Before the next common event, perform the private events in each list,
then the common event once. Every local rule sees its original order.
Each gap is finite because continued use visits both endpoints.
Conversely, a continuing joint execution restricts to continuing
executions in both components. The [finite merge lemma](KitGraft.lean)
checks that two histories can be interleaved in this way exactly when
their common subsequences agree.

This gives induction over any finite tree of attachments, including
several triangles on the same edge. On a fixed connected finite graph
any infinite sequence of firings visits every site infinitely often.
The [extension argument](KitTurns.lean) rules out a finite dead end
when one continuing execution exists. Direct enumeration of all 32,768
two-triangle systems found precisely 716 where both sides could
operate, and exactly those survived joining.

For a prescribed finite depth there are only finitely many possible
offers. With service of enabled trials and pending joins, a last
attachment cannot leave an eligible frontier permanently waiting.
After that last attachment the old graph continues, every link recurs
and every successful trial eventually reaches its joining phase.
This justifies treating offers as a family tree even though they can
occur in different orders. An infinite genealogical path describes
the limit of these depth tests. It gives no finite resource bound for
an infinite network, common simultaneity or latency guarantee.

## Where does the threshold come from?

Label a child by its own current word when joined. Siblings can be
correlated. Future trials use disjoint independent inputs, so their
laws conditional on the birth words depend on those words alone.

With six offers each E link uses both of its offsets three times.
At either offset, four of 128 trials give two E children, twelve give
two U children, and 112 fail. A U link visits each offset twice.
Two offers give an E,U pair with probability 1/8 and the other four
with probability 1/16. All other outcomes are empty. Consequently the
mean numbers of E,U children, with rows ordered E,U, are

    [ 3/8   9/8 ]
    [ 1/2   1/2 ].

Suppress reproduction by either type, leaving offers unchanged, and
the continuing type has mean 3/8 or 1/2. Its expected count goes to
zero. This control discards opportunities rather than reassigning them
to favoured types. The full matrix has largest eigenvalue
(7 + √145)/16, above one.

For an exact probability calculation let x,y denote failure to reach
depth n from E,U. At zero depth both are zero. The next pair is

    x' = ((28 + x² + 3y²)/32)^6,
    y' = ((7 + xy)/8)^2 ((15 + xy)/16)^4.

The product xy accounts for the joint birth of two different children.
Both functions are increasing on the unit square. Lean proves that
the rectangle bounded above by (0.78808, 0.843335) maps into itself.
Python bounds the increasing failure probabilities from below with
100 iterations rounded down to multiples of 10⁻¹⁰. Complementing gives
the displayed intervals. The probability of reaching every depth is
the limit because the events decrease with depth.

A founding triangle may itself be drawn uniformly from all 512 triples
without choosing a leader. Give each edge its slots, beginning at its
initial cursor. A failed founder can still make a few offers. Ignore
those cases for a lower bound. Six founders have three E links and 66
have one E and two U. The probability of a continuing founder with a
family reaching any prescribed depth is at least

    (6/512)(1 − x³) + (66/512)(1 − xy²) > 6.26%.

This bound includes all the founding failures in the denominator.

## Why five offers fail

Five uses leave a three-letter switch sensitive to its birth phase.
Keeping only E and U here could change the answer. In zero-based word
order the classes (0,1), (2,6), (3,7), (4,5) have identical within-class
offspring rows after aggregation. Direct enumeration gives 32 times
the mean matrix

    [ 10  15  5  10 ]
    [ 14   3  6   5 ]
    [ 12   3  4   5 ]
    [ 14   4  5   5 ].

Multiply by the column (48,36,31,36). The result is
(1535,1146,988,1151). Thus each generation's expected weighted total
is at most 1535/1536 of its predecessor. A surviving generation weighs
at least 31. Its probability tends to zero. Smaller budgets remove
offers from that same tree. Larger budgets preserve the first six.
The boundary between five and six applies to this menu and allocation.

## What has been checked?

Run `python3 -B kit_graft.py` here with Python 3.10 or later. No
packages or data files are required. With Lean 4.36.0 and mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, run
`lake env lean -DwarningAsError=true /path/to/KitGraft.lean` from
the mathlib project.

Eight Lean theorems check the merge criterion, swap involution,
weighted contraction, depth bound and limit for five offers, and the
invariant rectangle, depth bound and random founder inequality for six.
Python supplies the finite tables and numerical enclosures. The link
between local operations, continued service and the branching law is
a written argument. This example leaves open how the switches, probes
and resource slots could form and be renewed by the system itself.
