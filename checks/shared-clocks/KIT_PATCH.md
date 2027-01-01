# Can competition evolve a shared rhythm that lets a receiver ignore it?

[Lean](KitPatch.lean) · [Boundary checks](kit_patch.py) · [Origin calculation](kit_patch_origin.py) · [Earlier disturbance experiment](KIT_RESCUE.md)

Take ten groups of ten devices on a ring. Each starts with the same
eight-stroke programme, independently phased. The next sign is initially
a fair coin given the current sign. Every device simply reacts to its
incoming signal.

In this game, the exact probability of eventually spreading a predictive
rule through all ten groups is **305863/1993390**, about **15.34%**.
If equally productive variants cannot spread, the probability is zero.
These are eventual chances under repeated rare edits. They give no
deadline for discovery.

The winning programme alternates its signs. A device learns the expected
next sign from its previous one and acts only on a deviation. Its phase
can stay opposite to its neighbour's throughout an undisturbed run.
The model selects predictable local motion and a compatible response.
It leaves the absolute phase free.

## What changed from the first experiment?

The previous experiment supplied a predictive switch. Here the inherited
variables are a balanced cyclic word of length 2a and four action bits
for inputs 00, 01, 10 and 11. All 16 Boolean rules compete. Each
proposed edit either exchanges a zero and a one in the word or toggles
one action bit. There is no entry for synchrony in the payoff.

A physical way to impose balance is to let opposite strokes move one
unit of stock between two stores in opposite directions. Closing the
cycle with the same stock requires as many of each stroke. Allow enough
buffer for any ordering. Without balance a constant sign gives a
cheaper solution, as discussed below.

## One encounter

Two devices have access to a common pair of cells. One is empty and
the other holds two units, enough for one unit each. Each device reads
its own sign d and then receives y, its successor sign x with a possible
flip. A local disturbance z flips that sign and swaps the two cells.
Each device can also swap the cells by acting. All four swaps commute.
Drawing the originally full cell yields one unit per member exactly
when it is full again. The other cell remains in the accounting.

The local perturbations are independent with probability 1/4. The two
starting offsets are uniform and independent even for identical devices.
A programme whose answer can depend on d pays 3/16 for pilot memory
per encounter. A swap costs 1/4. An identical reserve of one half per
device per encounter covers every charge and drops out of comparisons.
These are prices in units of the useful draw. No universal price of
measurement or erasure is assumed.

Define the residual bit as z XOR action, its signed mean as r, and
the probability of acting as A. Write c for the memory fee. For
independent local inputs, success equals agreement of the two residual
bits. Thus for types i and j the expected useful draw per participant is

    (1 + rᵢ rⱼ)/2.

The actions depend on the disturbances. Treating them as independent
would give the wrong yield. The direct check applies all four swaps to
the two cell contents before scoring. The swaps and cyclic advances are
invertible given the control records. Copying, trial preparation and
the energy supply have separate assumptions.

## What selects the rhythm?

Let k count runs of ones. The pairs 00,01,10,11 occur a−k,k,k,a−k
times per cycle. Thus 1 ≤ k ≤ a and the sign changes with probability
s = k/a, independently of d. Exhausting the four action bits gives
the following complete classification.

| Programme | Residual mean | Action probability |
|---|---:|---:|
| Uses only y or ignores both inputs | absolute value at most 1/2 | between 0 and 1 |
| Depends on d, excluding parity and its complement | absolute value at most 3/4 | at least 1/8 |
| Acts on equality of d and y | 2s−1 | 1/2−r/4 |
| Acts on inequality of d and y | 1−2s | 1/2−r/4 |

Only **alternation with the equality rule** attains r = 1. Call
this programme X. When undisturbed, y differs from d so X does
nothing. A disturbance makes them equal, triggering a correction.
The opposite rule on an alternating word attains r = −1. A pair of
these also recovers all fuel. Each acts three times as often as X.

## When can a group spread despite an individual cost?

Arrange at least four patches on a ring. Each contains L copies of a
programme. Every individual has two neighbours. A patch contains L−1
internal links and has two outside links. Average net work across its
2L incidences. If the outside neighbours have means l and u, the patch
earns per incidence

    W = [(2L−2)(1+r²)/2 + (1+rl)/2 + (1+ru)/2]/(2L) − c − A/4.

The internal share 1−1/L follows from counting links. At a contest,
compare adjacent patches in their current surroundings. Copy the
higher earner into the lower. Use the full trial mean. It can be
realised by a finite panel of offset pairs and disturbance weights
3 to 1, with fresh stock and equalised sample counts. The model
supplies the panels, comparison, patch boundaries and faithful copying.
It allows any fair local order of boundary contests. No patch is a
designated teacher.

On a mixed link with an idle device, X earns **1/4 less** because
they share the same draw and only X pays. Yet an isolated patch of X
in an idle population beats its adjacent rival by

    (2L−5)/(16L).

The direction reverses at **three members**. One or two lose.
Three or more spread through the idle population. Once an X patch
has another X behind it, the following stronger bound applies.

### Two neighbouring patches

Let the memory and action prices vary to c and b, both nonnegative.
Take h = 1/L. With X behind it, an X patch strictly beats **every**
non-X neighbour in **every** surrounding configuration exactly when

    b > 0     and     c + b/4 < 3/8 − 1/(4L).

To see this, write r, A, f for the rival's residual mean, action
probability and memory fee. Let u be its far neighbour's mean.
Subtract the two actual payoffs. The common contact cancels, leaving

    (1−h)(1−r²)/2 + h(1−ru)/4 + f−c + b(A−1/4).

The idle rival with X on both sides realises the second constraint.
The inverted rule with another inverted rule behind it gives gap b/2.
For the remaining memory rules outside the parity pair the gap is at
least 7/32−5h/32−b/8, positive under the stated conditions. For either
parity rule the price term is b(1−r)/4. For the memory-free class use
|r| ≤ 1/2. These inequalities are independent of the private period.

At the original prices two adjacent X patches therefore persist and
expand for L ≥ 3. With b = 0 the inverted convention can tie. With
excessive fees the idle strategy can tie or win.

### Can the last patch disappear?

Fix L = 10 and the original prices. With t the mean behind X and u
the mean behind its rival, subtracting the patch yields gives

    Δ = 9(1−r²)/20 + (t−ru)/40 + f−3/16 + (A−1/4)/4.

The only delicate rivals are parity rules with r close to one. For
half-lengths bounded by a maximum H ≥ 8, a non-X rival has r ≤ 1−2/H.
The other classes satisfy the stricter bounds in the table.

* Up to length 76, every X boundary wins. The smallest possible margin
  is 21/28880.
* At length 78 a patch can lose. In ring order take the inverted
  convention, X, a nearly alternating equality rule with k = 38 of
  39, and X. The middle contest has margin −11/20280. Another X
  survives. With only one X left, u cannot exceed 37/39 and the
  margin against any rival is at least 41/60840.
* At length 80 take the inverted convention, X and two copies of the
  equality rule with k = 39 of 40. The middle margin is −9/16000.
  Comparing that boundary first eliminates the only X. Each nearly
  alternating word can be obtained by one adjacent unlike swap in
  an alternating word.

For a ring of n patches let p count X-X edges and j count X patches.
Every gain creates a protected edge. Only an isolated X can lose,
leaving p unchanged. Hence (n−p)(n+1)+j strictly decreases at each
contest across an X boundary. Other contests leave it unchanged.
While both classes exist, a persistent boundary must eventually be
tried under a fair order. With maximum length 78 the last X cannot
die, so takeover follows. For arbitrary finite lengths the same proof
works from two adjacent X patches. This argument excludes new
mutations until the contest has settled.

## Where does the first predictive patch come from?

Fix L = 10 and use eight-stroke words. Start each mutation trial from
one programme across the ring. A single new patch arises from a
uniform choice among 16 unlike-position swaps and four action-bit
edits. Allow the contest to settle before another proposal. Contests
between unequal yields favour the higher. Under strict selection a
tied proposal is rejected. Under neutral drift choose an interface
without using its direction and copy one side to the other by a fair
coin on a tie.

There are 70 balanced words times 16 rules. Among all 22,400 directed
edits, 5,600 initially win, 5,600 lose and 11,200 tie. Every initial
winner also wins at an established boundary and against the last
resident. All ties have identical (r,A,c) and hence tie in every
two-type contest. In a ring of n patches the neutral mutant count
is therefore a fair walk between 0 and n. Its fixation probability
from one is 1/n.

### An explicit path with no predictive rule initially present

| Word | Rule | Minimum margin during invasion |
|---|---|---:|
| 10011100 | React to y, 0101 | Initial |
| 10010101 | React to y, 0101 | 0, neutral |
| 10010101 | Act only on 11, 0001 | 1/320 |
| 01010101 | Act only on 11, 0001 | 51/320 |
| 01010101 | Act on equality, 1001 | 109/640 |

The initial word has two copies of each ordered sign pair. There
is no one-step predictive information in the pair law at a uniform
offset. The whole word is periodic. The first neutral edit changes
which future rules can earn their keep. This particular sequence
alone gives a lower bound 1/(20⁴n) from four proposals. The full
calculation sums over all paths including retries.

### Why two equally productive populations have different futures

Use the same partial rule 0001 on the words below. Each has six sign
changes and exactly the same ordered-pair counts. Both have
(r,A,c) = (1/2,3/16,3/16). They earn the same against every possible
rival in the game. Their chances of eventually reaching X differ.

| Word | Strict selection | Neutral copying, n patches | n = 10 |
|---|---:|---:|---:|
| A, 10010101 | 1/4 | (n+6)/(4n+30) | 8/35 |
| B, 11010010 | 0 | 6/(4n+30) | 3/35 |

There are 16 words of kind A and eight of kind B under rotations,
reversals and sign exchange. Every A has a profitable edit to idle
and another to alternation with the partial rule. From there the
two profitable edits lead to idle or X. Every B has only the idle
escape under strict selection. Idle cannot gain memory through one
profitable edit. Three neutral swaps per A lead to B and six per B
lead to A. Ignoring self returns, the hitting probabilities satisfy

    (2n+3) P_A = n/2 + 3 P_B
    (n+6)  P_B = 6 P_A.

Neutral drift helps B and hurts A. The gap is n/(4n+30). The hidden
difference here is the arrangement of the signs along the cycle.
It changes which mutations are accessible even when the current
encounter statistics are identical.

### Full calculation and limits

For each programme assign weight n to every winning edit and one to
every neutral edit. With strict ties use weights one and zero. Mark
target states at one, states without a path to the target at zero,
and solve the finite hitting equations for the others. Symmetry
reduces the system to 112 classes. The checker verifies the reduced
transition counts and the final equations at every original state.

The initial raw rule on 10011100 reaches X with probability zero
under strict selection and 305863/1993390 under neutral copying at
n = 10. Starting from a uniformly drawn single programme across the
ring instead gives about 8.64% and 11.32% respectively, including
starts already at X. These are exact-model results for specified
variation, sampling and prices. Neither success nor discovery is
inevitable.

With constant sign words admitted, the current input alone can
reveal the disturbance, saving the memory fee. If a sensor directly
reports the disturbance the same shortcut applies. If the shock
moves no fuel the incentive changes. These controls identify the
roles of balance, partial observation and physical coupling.

A common alternating bit can index the local posts of the
[waiting-port construction](KIT_PILOT.md). That construction supplies
the waiting mechanism. The game here assumes a local predecessor and
successor and samples independent phases. It neither establishes a
global clock nor derives the arrow of time. It also gives no reason
for equal-sign programmes to retain rich private motion. The
[private route count](KIT_RESCUE.md) establishes compatibility only.

## Verification

Run `python3 -B kit_patch.py` and `python3 -B kit_patch_origin.py` in
this directory. The first checks 75,296 word/rule cases, 9,216 direct
pair calculations, the boundary minima and 49,584 small ring updates.
The second checks every eight-stroke edit, the two neighbourhoods and
the hitting equations. Check `KitPatch.lean` in a Mathlib environment.
Its 27 theorems cover the local truth tables, scalar bounds, price
conditions, conditional takeover argument and solution of the two
drift equations. The graph interpretation, reduction to those equations
and full numerical hitting probabilities are separate arguments.
