# Can finite storage select a clock invisible to every smaller group?

[Lean](ClockSeam.lean) · [Checks](clock_seam.py) · Joint prediction

The earlier predictor assumed a persistent sum. Here independent edge inputs
produce a predictable collective phase increment. Finite storage can favour
the alternating increment over both a static phase and independent motion.
The model supplies a ring, a travelling probe and a local order of encounters.

## From independent noise to a collective bit

Start n ≥ 3 binary phases independently fair. Each edge has two independent
fair packet bits a,b, fresh on each passage. At a paired link both adjacent
sites XOR a into their phases. At an open link one uses a, the other b.
Each site also XORs its own fixed drift bit. Keep both packet bits. Each
controlled flip is its own inverse. The flips commute, so their ordering
within a passage has no effect. A packet can visit adjacent sites in turn.
The unused b leaves intact. The paired wiring distributes one random input
to two sites without preparing correlated tapes.

With every edge paired, the XOR of all phases advances by the XOR D of
the drifts. Every even flip pattern is possible before drift. Given the
first edge bit, work around the ring solving each successive edge bit from
the required site flip. The final equation holds by even parity. Thus each
even pattern has exactly two preimages. Opening one edge frees its two
endpoints. Equivalently the paired path contributes all even patterns and
one independent endpoint flip spans the other half. With several cuts each
path, including isolated sites, has its own free endpoint. The entire
increment is then uniform.

Consequently even given the entire past every proper subset of the next
phase vector is uniform, in either wiring. The complete paired system
retains n−1 fresh bits per passage conditional on the collective phase.
These are input-driven degrees of freedom. No marginal phase ordering
develops. For D=1 a reader can predict the opposite sign after one sample.
The preparation never picked a common starting phase. Identical unit
drifts on an odd ring suffice. Mixed drifts with odd sum work too.

## Why a change can pay

A travelling arm acquires a sign at each site. Its final sign s is the
product of the local signs. A balanced mixer with reference amplitude 1
delivers (1+s)²/2 and (1−s)²/2 to two distinct stores. Their sum is two.
The probe reads a consistent cut, for example by completing the local
updates before the read sweep. Each store holds one unit, starts empty
and is drawn down after two consecutive readings. Overflow leaves via
unusable channels. No controller redirects the outputs.

| Wiring | Mean usable units from four incident | Twice surplus over one unit upkeep |
|---|---:|---:|
| Closed, D=1 | 2 | 2 |
| Any cut | 3/2 | 1 |
| Closed, D=0 | 1 | 0 |

This comparison uses storage capacity alone. For common capacity h between
zero and two, unequal signs deliver 2h and equal signs h. At h ≥ 4 the
advantage vanishes. A common tank also loses the difference. A free
alternating router after collection can match the best harvest without
paying for links. The result requires separate fixed ports. It selects
reliable alternation among the specified strategies, with no unique
advantage for hidden complexity over another equally reliable alternator.

## Selection without a synchrony payment

Fix odd drift sum. Share expected surplus equally and express individual
returns in units of half a shared unit per member. Each member maintaining
its outgoing paired link pays c in these units, 0 < c < 1. Use expected
returns over trials before reproduction. In every mixed ring there is a
cut. Link builders earn 1−c and nonbuilders earn 1. Fully paired rings
earn 2−c per member. This gives a negative within-group term whenever
mixed rings occur.

With probability r form a clonal ring by drawing one founder, otherwise
draw n members independently at builder prevalence p. Equal group sizes
make r the focal probability of clonal grouping too. A builder earns

    w = 1 + r + (1−r)p^(n−1) − c.

Nonbuilders earn one. Under faithful proportional copying the new frequency
is pw/(pw+1−p). For r>c builders invade from any positive minority with
a uniform advantage. For r=c<1 the advantage is positive in the interior
but vanishes at rarity. For r<c growth requires p>((c−r)/(1−r))^(1/(n−1)).
For example at n=5, c=1/8, r=1/4, a builder loses 1/8 in mixed rings
yet gains at least 1/8 on average. With independent assembly alone it
must exceed about 59.46% prevalence. This is a comparison of inherited
wiring under supplied assortment. It does not derive the assortment.

## Scope and checks

Reversibility covers phase gates with retained inputs. Fresh packets,
probe sequencing, separate storage, overflow, upkeep and reproduction
supply the open boundary. The two-reading draw already supplies a local
cycle. The collective alternation is relative to passages. Deriving the
passages and spreading a common phase between independent rings remain open.
No individual history predicts the next private phase better than chance.

Lean checks the reversible flip, path cancellation, mixer identities,
store outcomes and scalar selection inequalities. The distribution proof,
probe implementation and population interpretation are analytical.
Run python3 -B clock_seam.py to enumerate every wiring for n=3 through 8,
both drift parities, every one-site deletion and 162 assortment comparisons.

## Does alternation win without periodic demand?

Remove the two-reading draw. Between successive probe arrivals each full
unit store drains independently with probability d strictly between zero
and one. Start both empty. Count accepted energy, including final inventory.
The difference from delivered energy is at most two units over any horizon.
A sign sequence may have arbitrary memory and randomness independent of
the drains. No sensor of demand or partial splitting between stores is
allowed. The same two sign routes remain available.

**For every finite length N ≥ 2 only the two alternating words maximise
expected accepted energy among deterministic words.** A random strategy
ties only if it alternates almost surely.

Each first visit accepts one. Each revisit after k gaps accepts on average
f(k) = 1 − (1−d)^k, since the last visit left that store full. For words
using both stores there are N−2 revisit gaps. Their sum telescopes to the
sum of last positions minus the sum of first positions, at most
N+(N−1)−1−2 = 2(N−2). Strict concavity and increase of f give the bound

    2 + (N−2) f(2).

For N>2 equality requires every gap to equal two, forcing alternation.
For N=2 both orders attain two. Using only one store yields
1+(N−1)d, strictly less. Conditioning on the word extends this to
randomised open-loop strategies. Independent local demand therefore
selects a period even without an external periodic draw.

In steady operation an open seam gives fair independent routes. A store's
occupancy probability u before a visit opportunity obeys
u = (1−d)(1+u)/2, a contraction. Mean acceptance per probe is 1−u.
Thus the alternating advantage over open wiring is

    B = 1−(1−d)^2 − 2d/(1+d) = d²(1−d)/(1+d) > 0.

At d=1/2 the alternating, open and constant yields are 3/4, 2/3 and 1/2.
With equal sharing and a per-builder charge C in actual energy units the
growth condition becomes nC < B [r+(1−r)p^(n−1)] using mean returns.
For n=5, d=1/2, r=1/4 and C=1/480 a rare builder gains at least 1/480
despite losing 1/480 within mixed rings. This uses a separate cost scale
from the two-reading example. The gap vanishes at both demand extremes.

This argument still assumes ordered arrivals and a fixed binary routing
interface. A downstream toggle can implement the same optimal word.
The finite optimum is analytical. Lean checks the occupancy identity and
strict steady gap. The script also checks all 12,276 word and demand
combinations for lengths 2–11 at d = 1/10, 1/2 and 9/10.
