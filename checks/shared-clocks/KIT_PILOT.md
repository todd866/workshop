# Can a shared rhythm spread from independent starts?

[Lean](KitPilot.lean) · [Exact checks](kit_pilot.py) · [Mixer contest](KIT_MIXER.md)

Random starting parity erased the previous advantage of alternating
tables. Here one comparison restores it. A costly switch can initially
lose under individual selection while allowing better tables to spread.
The improved tables can then reverse selection on the switch.

## Local arrival

On a finite connected graph with at least two sites give each a balanced
binary table of length 2a. Neighbouring half-lengths are coprime.
When all its outgoing slots are empty, a site can post its current
index and sign to every neighbour and advance once. A link mixer can
consume two waiting packets and clear their slots. Each link has its
own [depleting fuel bank](KIT_MIXER.md). A posted packet waits.

From empty slots, counts of posts Nᵢ and settlements Mᵢⱼ satisfy
0 ≤ Nᵢ−Mᵢⱼ ≤ 1. Adjacent post counts differ by at most one. If a
minimum-count site cannot post because it has a pending packet,
the partner has posted at least as often, so the mixer can act.
With a common finite cap all maximal forward paths finish, including
the last settlements. Without caps any infinite path of actual moves
advances every site by connectedness. The kth settlement pairs the
kth posts regardless of interleaving. This gives a shared ordinal
from waiting and local succession. It assumes a prepared boundary.

Use a cap at least the longest link orbit. Repeats after depletion
pay zero. Each labelled move inverts given the retained index, packets,
switch state and both mixer outputs. Undo the route, mixer and fuel swap,
then uncompute a first-settlement bit from the restored signs. A unique
total history would also need ordering information. This supplies
neither an arrow nor spontaneous waiting by freely running rotors.

## The first observation

On one link write h=ab for the product of its two half-lengths and
u,v for the sums of signs at even positions. Put Q=u²v²/h. Draw
starting indices independently and uniformly each trial. First use
the sum port. Store whether signs differed. The follow rule routes
all subsequent output from the difference port if they did, otherwise
from the sum port. A switch costs c=1/2 per trial. This is an assumption.

The two relative parity classes contain w=h+uv and w=h−uv matching
addresses respectively among 2h addresses each. Within a class each
of w matching starts gives w useful units under follow. Each of the
2h−w other starts gives 2h−w−1, losing the first unit. Averaging over
both classes gives the following gross outputs.

| Persistent route chosen after first equality bit | Mean |
|---|---:|
| Always sum or always difference thereafter | h |
| Follow the first comparison | h−1/2+Q |
| Oppose the first comparison | h+1/2−Q |

These are all deterministic choices given that bit. Opposing can
win before fees at Q<1/2. After fees it never strictly beats the free
fixed route. Following improves net output by Q−1.

At full alternation Q=h. Every subsequent packet is routed successfully.
The relative sign bits come from initial vertex signs, so they XOR to
zero around each cycle. Removing the initial sign from each sequence
exposes the same alternating bit. Raw signals can be opposite and
arrivals asynchronous. With pairwise coprime half-lengths, the joint
index orbit has product aᵢ addresses per public parity by the Chinese
remainder theorem. One fuel trial may end well before that orbit does.

Under the previous pair budget a+b=2m+1, the optimal split remains
m,m+1. Full alternation earns 2m(m+1)−1 after fees. Every other
split visits at most 2ab ≤ 2m(m+1)−4 distinct addresses. Fixed routing
at the winning split yields only m(m+1).

## Strict improvement from no installed switches

Install when Q>1. Allow a site to swap entries when that increases
its fixed share of the incident yields. With odd half-lengths all
absolute biases are at least one. Once a link is installed, increasing
either absolute bias by two helps it and never hurts another. Every
profitable switch stays profitable. At a terminal state each active
site fully alternates. A fully alternating site of width a recruits
a smaller odd neighbour b since Q ≥ a/b > 1. This propagates down
decreasing paths.

On a path of half-lengths 15,13,11, biases 5,5,1 suffice to activate
both links. With 1,1,1 nothing starts. Only 10.8153% of independent
uniform balanced table draws reach both links under this rule. The
checker covers all 336 initial absolute-bias triples and improving
orders, weighting positive bias u by 2 binomial(a,(a+u)/2)².

## Individual copying with standing variation

Each edge maintains its own infinite sponsor pool at frequency p.
A fraction r of pairs copy one random founder's sponsorship bit. The
rest draw independently. Phases remain independent. Either sponsor
activates the switch. Gross output is shared equally. Only sponsors
split the fee. Write G=Q−1/2 for gross gain.

    sponsor = h/2 + G/2 − c[1 − (r+(1−r)p)/2]
    free    = h/2 + (1−r)pG/2
    Δ       = r(G−c)/2 + (1−r)[(1−p)(G/2−c) − pc/2]

A sponsor always gets the switched output, even with a nonpaying
partner. A free rider gets it only when matched to a sponsor. At the
13 to 11 frontier with biases 13,1 the gain G is 15/22. The pair gains
2/11 after cost but the lone payer loses 7/44. With tables frozen,
positive advantage at rarity requires r>7/11 and at fixation r>11/15.

Each epoch copy rules on every edge proportionally to expected yields.
Use one common table per site across trials. Also make one strictly
improving table swap somewhere if available, evaluated on current
expected incident yields. These update opportunities are supplied.

* At h≥2 both yields stay positive. A positive p remains positive at
  every finite epoch. Switch exposure rp+(1−r)(2p−p²) therefore stays
  positive. Even a declining minority rewards stronger absolute bias
  whenever a neighbour's bias is nonzero. Fees cancel in this comparison.
* If every edge starts with sponsors and all widths are odd, each
  improvement raises one absolute bias by two and no incomplete state
  is terminal. Full alternation takes at most sum floor(aᵢ/2) swaps.
* At full alternation the minimum Δ over frequencies is
  [r(2h−1)−1]/4. If r>1/(2h−1), free-rider odds contract geometrically,
  since they multiply by free yield divided by sponsor yield, and the
  latter is at most h.

For widths 15,13,11 set p initially 1% and r=1% on both links. At
biases 1,1,1 both sponsor frequencies initially fall. The sponsor to
free yield ratio is at least 1−3/(2h). For G<0 the sponsor gets at
least h/2−3/4 and the free rider at most h/2. For G≥0 the sponsor
pays at most 1/2 more with at least as much access to the switch and
free yield at least h/2. The frequency retains at least that same
fraction per step. With h≥143, after at most 18 swaps each share is
above 0.827%. For 3,000 further epochs free odds multiply each step
by at most 1−[0.01(2·143−1)−1]/(4·143). Both sponsor shares then
exceed 99.28%. A finite population could lose all sponsors. Tiny
improvements may be lost to sampling noise or table-edit costs.

## Verification

Lean checks 21 steps including local progress, first-comparison sums,
the incentive conflict, relative survival and the final margin. Python
checks 130,656 starting pairs, 608 scheduling states and 1,274 transitions,
1,034 adaptation states, 3,721 sponsor comparisons and 294 joint checks.
The frequency bound uses exact rational inequalities. The combined
network proof is analytical. Neither selection process derives the
switch hardware, the waiting rule or the renewal of fuel and memory.
