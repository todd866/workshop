# Can a shared clock spread among already operating neighbours?

[Lean lemmas](KitLive.lean) · [Exact replay](kit_live.py) · [Earlier insertion model](KIT_INVASION.md) · [Operating triangles](KIT_GRAFT.md)

A rule that earns less against either kind of neighbour can spread
through a population of independently active oscillators. The winning
rule says **wait when one step ahead**. It lets either side move first
on a tie. The competing rule always claims the next move.

Start a ring of 4,096 sites with any one of eight rules. Flip one bit
of one site's rule, then let copying finish before the next change.
After 1,000 such challenges we obtain the following lower bounds,
uniform over the eight initial rules. Each row is a separate experiment.

| Which rule is displaced by a copy? | Work available in a test | Final uniform rule | Probability greater than |
|---|---|---|---:|
| Next site | Geometric supply, mean five packets | Always claim | 99.999998% |
| Second site | Same supply | Wait when ahead | 99.9999999% |
| Second site | One packet only | Always claim | 99.9999999% |
| Next site | One or two packets, equally likely | Always claim | 99.9998% |
| Second site | One or two packets, equally likely | Wait when ahead | 99.99999999% |

Once the waiting rule has spread, every adjacent pair stays within two
moves of one another from **any starting phases** on this ring. No
common list of turns is installed. A moving group may keep its own
private rhythms. A different ring size can admit frozen configurations.

These are finite model results. Work for copying comes from fresh
two-port encounters. The same rule controls the ongoing network, but
its ongoing output does not pay for copying here. The distinction matters.

## What can be selected?

Each site has a phase modulo three and a three-bit table. Given the
difference between its own and a neighbour's phase, the corresponding
bit permits or withholds a claim to move. The least significant bit
answers for equal phases, the next for one step ahead and the last for
one step behind. Hence table 7 (E) always claims and table 5 (Y) yields
when ahead. All eight tables are available. The model supplies the
ability to sense the relative phase and the orientation of a local turn.

A resident site may advance one step if its rule permits it against
both neighbours. Legal site events can interleave arbitrarily. Under E,
every site can keep moving independently without consulting its peers.
One may put any of the [72 live triangles](KIT_GRAFT.md) at each site,
gating only one vertex, the port, and letting the other two proceed by
their own switch rules. Each port move advances its phase by one third
of a turn. No triangle has to stall before it can acquire the new rule.

Copying draws work from a separate contact between the proposed donor
and one of its two neighbours chosen uniformly. Each uses its actual
table on a temporary port with a fresh uniform phase. The ports start
independently. Neither resident phase is reset. At each packet:

1. The two claims use the phases before movement. If both claim, a fair
   local tie decides. If neither claims, that contact earns zero and ends.
2. Two unit phasors with total input energy one feed the normalised
   sum and difference mixer of [the paid trial](KIT_YIELD.md).
   Its sum port has energy $(1+\cos(\Delta))/2$, hence 1 on agreement
   and 1/4 otherwise. The difference port carries the rest.
3. The winner advances its own temporary phase by one. Only the last
   packet feeds the copying actuator. Earlier outputs leave through
   other ports. If the donor wins that packet, its sum-port work W
   drives copying with probability W. Otherwise copying fails.

A fresh supply continues after each packet with probability t, initially
4/5. It terminates almost surely, with no fixed trial period. A second
experiment caps the supply at two. Routing, the work lottery, fresh
inputs and the phase response of the mixer are physical assumptions.
No step scores turn counts, a common frequency or a preferred table.

## Why does waiting lose in direct competition?

Write A, B, C, D for expected donor work in YY, YE, EY, EE contacts.
Starting at independent uniform phases gives

$$
A=\tfrac14+\frac{t}{8(1+t)},\qquad
B=\tfrac14-\frac{1-t}{12(2+t)},\qquad
C=B+\tfrac1{12},\qquad D=\tfrac14.
$$

Under YY equality and inequality alternate. The probability p of equal
phases at the paying packet satisfies $p=(1-t)/3+t(1-p)$. Each side
gets half the expected work by symmetry. Under EE a uniform difference
stays uniform. In the mixed pair let p, q, r be the probabilities of
equal, E ahead and E behind. One transition sends these probabilities
to $(q/2+r,p/2,(p+q)/2)$. In particular r stays at 1/3. At the paying
packet $p=(1-t)/3+t(q/2+r)$. Y earns $p/2+q/8$ and E earns an extra
$r/4$. Lean checks the resulting algebra and the strict inequalities
$B<D$ and $A<C$ for $0\le t<1$. A donor with a randomly mixed partner
therefore loses by using Y at every opponent frequency.

At t = 4/5 the receipts are $(11/36,41/168,55/168,1/4)$. Sending the
difference port to the actuator instead reverses the wide-block result
at full reach. The sign depends on which energy can do work.

## How can waiting spread anyway?

For each proposal choose a uniform donor, a fair direction and a reach
of one or two with probabilities $1-u,u$. These draws are independent
of the work test, including the choice of test partner. On success the
donor inserts its table just beside itself. With reach two the old
neighbour's table moves one place along the ring. Only the table at
the chosen reach is displaced. Resident phases and private machines
stay in place. The [reversible insertion](KIT_INVASION.md) keeps the
displaced information. There is no scheduled sweep of the sites.

Starting with one mutant leaves two contiguous blocks until fixation
or loss. At an interface the endpoint Y earns $(A+B)/2$ and the next
Y inside earns A, provided each block has at least three sites.
The corresponding E values are $(C+D)/2$ and D. A displacement across
the boundary can originate one site inside only with the extra reach.
Dropping the same positive factor from both probabilities gives

$$
U=A+B+2uA,\quad V=C+D+2uD,\qquad
U>V\quad\Longleftrightarrow\quad (1+6u)t>2.
$$

Thus for t = 4/5 more than a quarter of attempts must have reach two
for a **wide** Y block to grow on average. A single Y always has negative
initial drift. With one or two equally likely packets the same receipts
are $(5/16,23/96,31/96,1/4)$ and the threshold becomes $u>1/6$.
Under full reach with t = 4/5 the Y block has positive drift against
each of the other seven homogeneous opponents. With reach one E has
that property instead. Those comparisons alone do not prove fixation.

## From one mutant to repeated challenges

For a mutant block of size i and resident block of size j, use A, B,
C, D with mutant in the role of Y. At i = 1 the gain and loss weights
are $2B$ and $(1-u)(C+D)+2uD$. At i = 2 replace the interior A in U by
$(A+B)/2$. Use the reflected formulas for j = 1, 2. An insertion
passing across the two boundaries of a singleton can move it without
changing its count. The replay counts both directions of every proposal
on rings of sizes 6 through 19, checking all four payoff coefficients.

With positive gain and loss probabilities, absorption occurs almost
surely on the finite ring. The [hitting argument](KitInvasion.lean)
gives the single founder probability

$$
h_1=\left(1+\sum_{k=1}^{N-1}\prod_{i=1}^k V_i/U_i\right)^{-1}.
$$

The inner ratio repeats N−5 times. The checker sums that geometric
progression exactly and compares it with the direct recurrence on small
rings. Table 0 cannot win any work. Against it every other table has a
positive chance on the first packet and eventually displaces it.

| One mutant in 4,095 residents, t = 4/5 | Reach one | Reach two |
|---|---:|---:|
| Y in E | $8.725\times10^{-90}$ | 6.24634% |
| E in Y | 5.42082% | $2.861\times10^{-134}$ |

A challenge flips a uniformly chosen bit at a single uniform site in a
homogeneous population. The next challenge waits for absorption. For
each resident y the transition to x differing by one bit has probability
$h_1(x,y)/3$. All remaining mass stays at y. The replay solves the
three-state work equations for every table pair with exact fractions.
It rounds off-diagonal transitions down to multiples of $10^{-24}$ and
subtracts ceilings from one on the diagonal, clipping at zero. It checks
nonnegativity and rounds each matrix-vector product down. The minimum
of the resulting eight entries after 1,000 multiplications supplies
each lower bound above. No sampled trajectory enters those figures.

This separated-mutation limit supplies a population-wide stopping
condition. The count of challenges gives neither elapsed time nor a
bound on the number of proposals. There is no claim of permanent
fixation with further mutations or takeover from arbitrary mixtures.

## What do the residents gain?

Freeze the tables at Y. Write d for right phase minus left phase on
an edge, represented in $\{-1,0,1\}$. A left move needs $d\ge0$ and
reduces d by one. A right move needs $d\le0$ and increases d by one.
There is no wrap in this representation during a permitted move.
If a was the initial difference and L, R the two move counts, then
$d=a+R-L$. Thus $|R-L|\le2$ for every legal order. Starting from a
match, the next two edge events necessarily include one move by each.
Either order is possible locally. The two work readings are 1 and 1/4,
so the pair recovers 5/8 per packet on average. An edge can recognise
a completed pair whenever it returns to equality. No universal epoch
or simultaneous ring-wide return follows.

A site between edges i and i+1 may act when $d_i\le0\le d_{i+1}$.
If no site can act, any nonpositive edge forces every following edge
strictly negative. Otherwise all are positive. Such a uniform slope
requires three to divide N by phase closure. For N = 4,096 every state
therefore has an enabled site. At N = 6 the pattern 0,1,2,0,1,2 jams.
On any continuing finite ring some site moves infinitely often, hence
so do all sites by the count bound. This argument needs no fair order.

With triangles attached, a site permitted by its neighbours may need
private moves first. Each live triangle has a finite recurring list
visiting its port. Either a private move is available or all triangles
are waiting at their ports, where ring liveness supplies a move. No
triangle can run forever while avoiding its port. The argument uses a
continuing supply for operations. It does not turn a finite fuel stock
into indefinitely many moves.

## Can the order still carry private information?

From equal phases, any permutation moving each site once is legal.
Each edge records which end went first. Every orientation of the cycle
except the two directed cycles can be realised by taking a topological
order. This gives $2^N-2$ different local order patterns per such round.
It counts possible histories. The schedule could be supplying the choices.

For an internal source, equip disjoint pairs with private digits modulo
$p_i\ge2$. At equal phases on that pair let zero choose the left endpoint
first and every other digit the right. Advance the digit only on the
return to equality. Leave the other links untied. From equal initial
port phases, a site with minimum move count satisfies every base gate.
If its matched edge vetoes it, its partner has the same minimum count
and passes. Disjointness prevents a second veto. Thus the network still
progresses, and each pair visits every digit. Given the moved site,
one can undo the phase change and decrement the digit if the move
ended at equality.

Changing any one initial digit changes some first-mover choice in fewer
than one period of earlier returns. Hence $\prod_i p_i$ private starting
states have distinct order histories with the same paired count and
work per pair. Their periods need not be coprime. The digits are an
optional supplied mechanism. Selection of the table does not establish
selection of the digits, independent frequencies or an extensive entropy
rate. The equal-start condition here is stronger than for the count bound.

## What is still supplied?

Prepared test ports, an available work outlet, oriented phase steps,
fresh stock, reversible storage for old states, random proposal order,
a ring and separated challenges all enter the model. Rewinding one
move requires its identity. Rewinding selection also requires its draws,
outputs, displaced rules and prepared registers. No phase locking term
enters the copying probability. No common physical time has been derived.
A central open question is whether actual continuing port traffic can
replace fresh test contacts while still favouring the waiting rule.

## Reproduce

Use Python 3.10+ and run `python3 -B kit_live.py` here with `kit_graft.py`
beside it. Run `lake env lean -DwarningAsError=true /path/to/KitLive.lean`
from a Lean 4.36 project with mathlib at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Thirteen Lean lemmas cover
the edge invariant and work, ring liveness, private digits, receipt
algebra, invasion inequalities and monotone lower bounds. Python checks
the finite tables, insertion geometry, fixation examples, population
bounds, all 72 operating triangles, 111,528 legal small-ring moves and
the small order counts. The population reduction, triangle composition
and extension to many private digits use written arguments.
