# Can a shared clock choose its own network?

[Lean](KitTree.lean) · [Exact checks](kit_tree.py) · [Probability certificate generator](kit_tree_certificate.cpp) · [Paid local moves](KIT_LOAD.md) · [Growth on a supplied tree](KIT_RESERVE.md)

A group can gain by giving up a connection. When several oscillators wait for one another in a closed chain, releasing any one of those links leaves a route between its endpoints. Which links are lost depends on actual motion, service failures and local choices. No root or spanning tree is given.

Start with a finite connected simple graph. Every site initially tries to move without waiting, from any ternary phase. Copying can introduce a gate that waits when a move would get ahead or leave a bill unpaid. Waiting costs more to run and loses a direct copying contest.

**Under the conditions below there are only two eventual outcomes, with probability one.** Either all working contacts disappear, or the surviving contacts form one spanning tree with waiting gates at both ends. In the latter case every site keeps advancing. Adjacent counts differ by at most two from the time the tree takes over. The job of leading continues to change hands.

* The chance of the second outcome tends to one along any growing family of connected graphs of bounded maximum degree. This is an eventual probability for each finite graph. The size bound is very conservative and gives no useful takeover time.
* For **three sites** on the specified triangle that chance is only **1.056707764%**. With no copying errors it is zero.
* The finite version uses pairwise coprime reduced work periods. With the continuous work splits below, an $n$-site winner carries a dense orbit on an $(n-1)$-dimensional torus behind the common count.

This is a driven system. Releasing a link on a certified cycle is a new rule. Power, jobs, mutation, prices and a supply of local opportunities are inputs. There is no price or payoff for synchrony.

## Contact and sale

Use [the two-port accounts](KIT_LOAD.md#one-packet-two-jobs). Each potential edge is a slot, either occupied, vacant and available for copying, or permanently retired. Initially every slot holds two eager gates E, a full six-unit base reserve and no charge. Site phases are arbitrary modulo three. A proposal advances one site by one if all its occupied incident edges permit it. Then service all those edges and vacate any that fail. A veto prevents the whole move and its expenditure. No site phase resets on installation or removal.

On each serviced edge a lossless mixer divides 32 units. At equal phases the sum port gets 32 (high), otherwise eight (low). The difference port gets the rest. The base bill is $12+b$ where $b$ counts waiting gates Y on that edge. The reserve holds at most six. A low leaves at most two, so two consecutive lows cannot both be paid. A high refills the reserve and leaves 12 to 20. The difference port supplies two private jobs.

Y vetoes when one step ahead or when tied but unable to pay its active job. E attempts even when short and loses the contact on failure. On a YY contact the lagging side can always finish, and a paid leader must wait until it does. This protects YY against service failure. Retirement remains possible.

At a successful move choose one successful high donor and one previously vacant incident slot uniformly, if both exist. Draw an independent price uniformly from the integers 12 through 21. Buy only if this one donor's surplus covers it. Twelve units pay for hardware and a full reserve. Any further price is a fee. Unused surplus leaves. Write the donor's firing gate at both ends of the new slot. With probabilities $1/2,1/4,1/4$ flip neither copy, only the left or only the right. A single E donor cannot make YY in one birth.

**Within a site.** Compare two cold aligned donors with full reserves at a site with a vacancy. Both far ends are E. The focal gates are E and Y. Both can lead. Given selection, E pays nine of ten prices, Y eight. Among sales the expected Y fraction in a randomly selected offspring gate is $(8(1-e)+9e)/17<1/2$ at per-end flip probability $e<1/2$, here $1/4$. This controls a particular encounter. It does not assert Y loses everywhere.

## Release on evidence of circular waiting

Draw an arc from a site to a neighbour when that contact vetoes the site's proposal. Reachable active ties have at least one permitted end and an unequal edge permits the laggard. Thus there are no two-way waits on a single edge.

Choose proposed sites independently and uniformly. On a veto follow a uniformly chosen blocking arc from that site, then another at the next site. Stop at a site without an outgoing arc or at the first repetition. If the walk closes at the starting site, retire a uniformly chosen edge of this simple directed cycle. Otherwise change nothing. Retained slots stay connected because the rest of the cycle still joins the endpoints. No timeout, prescribed number of cuts, preferred site or common phase label is needed.

This is a joint action on a witnessed loop. A veto cycle is stable while its edges are left alone. No vertex on it can move first. The model supplies the path check, arbitration and power for release. It does not derive a microscopic protocol for simultaneous overlapping requests. On the triangle every site on a wait cycle has exactly one blocking arc, so the cut is uniform. Uniform site proposals supply an order law on possible histories. No site reads a global step number.

## Why a permanent circuit obstructs motion even with initial winding

For a reduced load $0<k<q$, divide the difference packet into $q$ units, paying $k$ on the left and $q-k$ on the right. A cold edge starts private service after its first low, placing $q-1$ on the moving side and zero opposite. At a funded equality the charges are $x,q-1-x$. The left end can lead precisely for $x\ge k$. To survive both moves a pair must follow the funded order. Afterwards $x$ becomes $x-k\bmod q$. See [the payment proof](KIT_LOAD.md) for the individual transfers and caps. A reversed description of an edge exchanges accounts and replaces $k$ by $q-k$.

Consider any connected occupied component during a stretch with no failures, births or retirements. Even on links containing E, two successive highs are impossible, and consecutive lows fail. A low moving the already ahead side leaves unequal phases with depleted reserve, so it must be the last use of that edge in the stretch. Every high followed by a low and another high therefore has opposite movers for the first two steps. An initial low and an unfinished final pair can account for at most three excess moves by either end. Across a path of length $d$, move counts differ by at most $3d$. On YY there is no wrong wrap, so the change in signed gap gives the stronger bound of two per edge.

Walk around any simple cycle. Lift initial ternary phases to heights $H_0=0,H_1,\ldots,H_l=W$ using signed differences in $\{-1,0,1\}$. The final vertex is a second copy of the first. Reverse the walk if necessary so $W\ge0$. Its two heights differ by $W$ throughout. A level-$L$ move means a step from lifted height $L$ to $L+1$. This notation is for reasoning about events that can overlap.

Suppose all sites make sufficiently many moves. Each edge must pass a first funded equality at or before $B=2+\max H_i$. In particular an initially cold tie takes just one completed pair, and an initial mismatch needs a catch-up. A premature failed service or terminal wrong wrap cannot cross all the layers in this argument. Compute each hypothetical charge at $B$ from that edge's own first funded equality. No simultaneous level configuration on the whole loop is required.

If the reduced denominators are pairwise coprime, the Chinese remainder theorem gives $0\le j<\prod_i q_i$ at which **every** edge along the walk has left charge $k_i$, so must go left first. At $L=B+j$ the move at vertex $i+1$ requires the level-$L$ move at vertex $i$ strictly earlier. But the last copy's level-$L$ event is the original site's level-$(L-W)$ event. It cannot occur strictly after that same site's level-$L$ event. Contradiction.

This also gives a bound on the length of a failure-free stretch. Take $R$ at least the largest product around a simple cycle. If one vertex makes more than $6n+R+6$ moves, every other vertex in that component makes more than $3n+R+6$. Since $|H_i|\le n$, this crosses the obstructed level with room for the final truncated pair. The bound concerns accepted moves inside that component. It says nothing about rejected proposals or seconds.

## How an initially unknown network resolves

The following construction is a proof that certain transitions have positive probability. It is not a controller run by the oscillators. Price 21 can prevent any sale and price 12 permits any eligible one. Count rank per slot as zero for an unprotected contact, one for a vacancy, two for YY, three for a retired slot. Ordinary histories can lose rank. From every undecided state there is a bounded route to a strict increase.

1. **Occupied cycle.** Suppress purchases. In that component choose a permitted mover while one exists. Either service fails, or the bound above eventually leaves no mover. In a stopped component everyone points to a blocker, giving a directed wait cycle. A proposal at a cycle vertex can follow that cycle and release an edge. Each failure or release raises rank.
2. **Occupied forest with an E end.** Hold the opposite endpoint fixed. Work on the E side of that edge only. Its E end cannot veto on the chosen edge. Some site on this side can move, because otherwise blocking arcs in a finite tree would close a cycle. Four moves of the E end with its neighbour fixed include consecutive lows, which force failure. The $3d$ bound prevents indefinite delay by other movers. Suppress purchases until a failure.
3. **Only YY trees and vacancies.** If both are present, connectivity of retained slots gives a vacancy touching a YY edge. In that occupied tree someone can always move. The count bound makes both ends of the chosen edge progress, and each leads within a full charge period after bootstrap. When the boundary site leads, a paid high can put a faithful YY copy in the vacancy. Suppress intervening sales. This increases rank even if the new contact closes a loop.

If no case applies, all retained slots are vacant or all form a spanning YY tree. These outcomes persist. Rank is at most three times the original number of slots. The three constructions give a uniform finite bound on the number of required proposals for a fixed graph and loads. Each prescribed site, price, copy, arc and edge choice has probability bounded below by a positive constant on that graph. So every sufficiently long block has conditional probability at least $p>0$ of resolution, whatever the past. Remaining undecided for $b$ blocks has probability at most $(1-p)^b$. There is no claim of rapid convergence.

A second way to see the finite case is to look at a closed communicating class. Retirement is irreversible in the slot record. Its count must be constant there, so a directed wait cycle is impossible. YY count is then nondecreasing and hence constant. Start with the largest vacancy count in the class. With sales suppressed no further loss can occur. Steps 1 and 2 exclude cycles and E endpoints. Step 3 would allow a YY gain at an occupied-vacant boundary. The class must therefore be vacant or a working tree.

## Why large bounded-degree populations are different

Fix maximum degree at most $D\ge2$. A possible centre $v$ has neighbours $u,w$ with $u$ initially level with or one ahead of $v$. Freeze all other proposals in the union of the three closed neighbourhoods during this short local sequence. The union has at most $3D$ sites. Events farther away cannot service any edge incident to the three sites. All their gates are eager to begin with.

1. Advance $w$ until $vw$ fails, at most four times. Advance $w$ up to twice more to match the phase $v$ will have immediately after its next high on $vu$.
2. Advance $v$ once if level with $u$, twice if behind. In the latter case its first low supplies enough private credit to lead. At the high, buy into $vw$ from $vu$ and flip only the new gate at $v$. The new link is cold and level.
3. Advance $u$ until $vu$ fails, at most four times. Now $v$ can lead on the cold tie $vw$ and faithfully copy its Y into both ends of $vu$.

Use price 12 for the two purchases, 21 elsewhere. The path has at most 13 proposals and no directed wait cycle involving a required contact. Its probability in the relative order of the guarded sites is at least

$$a_D=(30D)^{-13}D^{-4}/8.$$

The last factors cover the two donor and target choices and the specified single error then faithful copy. No given preferred clock is inherited.

**Protect a seed without favouring a gate.** For separated centres with successful seeds, designate only the centre $v$ of each seed $vu$. On a later proposed cycle containing a seed edge, group that edge with the other cycle edge at its centre. Such pairs across centres are disjoint. Leave other edges as singletons. Choosing a group proportionally to its size, then tossing a fair coin within a pair, is exactly a uniform edge draw. A centre needs at most $D-1$ favourable coins to save its seed forever, since each use retires another incident slot. Preassign independent coins at each centre and use them only after its seed forms and its pair is chosen. This is a coupling of the original lottery for the proof. The actual rule has no designation or immunity.

**Count chances.** At least $(n-2)/(D-1)$ vertices have degree at least two by the degree sum. They induce a connected subgraph when nonempty. Each of its edges has at least one endpoint able to serve as $v$, by the ternary phase difference. If there are $I$ internal vertices, at least $(I-1)/D$ candidate centres suffice as a lower bound on their number. Greedily select centres at distances at least five. A selection excludes at most $L_D=1+D+D^2+D^3+D^4$ candidates. Thus one can use at least

$$K=\max\left(0,\left\lceil\frac{(n-2)/(D-1)-1}{D L_D}\right\rceil\right)$$

disjoint guarded sets. Their relative proposal streams are independent under uniform independent sampling, by independently interleaving the within-set sequences. The prescribed local successes and protective coins can therefore be guaranteed by independent events. Even one protected seed excludes extinction, giving

$$\Pr(\text{working spanning tree})\ge1-(1-a_D\,2^{1-D})^K.$$

The bound tends to one at fixed $D$. It is too small to estimate the onset at practical sizes. The surviving $n-1$ contacts occupy at least $2(n-1)/(nD)$ of the original slots. Without copying errors all gates remain E, so only the empty outcome is possible.

## How much private motion survives?

On a working tree the signed phase gaps lift consistently to integers. Every site progresses in each infinite sequence of accepted moves. After bootstrap, matched count layers give the joint rotations of [the tree argument](KIT_LOAD.md#what-survives-behind-a-matched-count). The surviving charges visit all $\prod q_i$ states when the periods are pairwise coprime. Finite periods eventually repeat. The labels of the surviving slots are selected during operation, while the workloads are given.

There is also a continuous version. Measure private charge in units of 24. A cold low puts one unit on its moving end. Split demands as $\alpha,1-\alpha$ with $0<\alpha<1$. At equality with charges $x,1-x$, left can pay first for $x\ge\alpha$ and right for $x<\alpha$, giving left priority at an exact tie. E still attempts and loses the contact on an unaffordable lead. Completing a pair yields $\{x-\alpha\}$ including from the initial endpoint $x=1$. The difference charge moves reversibly at funded equalities and affects the next physical order.

Suppose one and the work splits of all slots are rationally independent. [Weyl's criterion](https://sites.math.northwestern.edu/brk762/papers/product.pdf#page=7) gives an equidistributed orbit on the torus of any subset, also when some orientations are reversed. Indeed every nonconstant integer Fourier character has a geometric average tending to zero. The time to reach a product of open interior forward-lead intervals is uniformly bounded over **initial offsets for these fixed splits**. Backward translates of this box cover the compact torus, so a finite subcover suffices. Take the largest needed shift over the finitely many oriented cycles and single-edge leads. It replaces the period bounds in steps 1 and 3. No uniformity over near-resonant choices of splits is claimed.

The same absorption argument now applies without any finite-state recurrence assumption. The resulting tree has a dense orbit on an $(n-1)$-torus in its matched-count record. These are independent directions in the orbit closure. The system is driven, and no entropy production rate or adaptive selection of irrational numbers has been established.

## Finite checks and limits

For a triangle label the directed edges $0\to1$, $1\to2$, $2\to0$ and use $(q,k)=(2,1),(3,1),(5,2)$ respectively. Give sites independent uniform initial phases. The nine relative starts reach 26,190 states up to the first decisive outcomes. Every one has a path to resolution. Of these, 553 would be frozen if releases were disabled. With no mutation, 1,038 states are reached and no working tree is possible.

| Eventual outcome | Lower probability | Upper probability |
|---|---:|---:|
| Remove edge 0 and keep the other two | 0.003534705216 | 0.003534705218 |
| Remove edge 1 and keep the other two | 0.003518234333 | 0.003518234336 |
| Remove edge 2 and keep the other two | 0.003514138091 | 0.003514138093 |
| Any working tree | 0.010567077641 | 0.010567077643 |
| No working contact | 0.989432922357 | 0.989432922359 |

These are unconditional probabilities. A fair cut does not give identical odds for the three eventual trees because the histories of failure and recovery can differ after the cut. The early probabilities alone would be misleading. After 128 decisions the graph and exact prefix calculation only bracket eventual success between 0.6985318% and 1.0655886%.

The C++ generator proposes four lower bounds per state. Python independently checks each terminal value and each inequality $f(x)\le\sum_y P(x,y)f(y)$ in integers. Iterating to absorption gives a true lower bound. Subtract the other three lower bounds from one for the upper bound. The table rounds outward. The enumerator uses the same local payments as the analytic model. The numerical result concerns this triangle alone.

Controls include 19,494 local seed sequences, arbitrary cold phases on the coprime triangle and square, and a resonant triangle with all three loads $(3,1)$. The last one can keep working on a loop without any cut, so the tree conclusion needs a restriction on workloads. No individual gate gains a universal advantage from waiting.

Run in this directory with Python 3.10+ and a C++17 compiler. The first command alone checks the graph, seeds and 128-step bracket. The last command also verifies the tighter bounds.

~~~sh
python3 -B kit_tree.py
out=$(mktemp -d)
c++ -O2 -std=c++17 kit_tree_certificate.cpp -o "$out/generate"
python3 -B kit_tree.py "$out/generate"
~~~

With Lean 4.36.0 and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, place [KitLoad.lean](KitLoad.lean) and [KitTree.lean](KitTree.lean) together in a fresh directory, add that directory to `LEAN_PATH` in the mathlib environment and run

~~~sh
lean -j1 -DwarningAsError=true -o KitLoad.olean KitLoad.lean
lean -j1 -DwarningAsError=true KitTree.lean
~~~

The 17 new Lean results include the lifted barrier from local precedence, invariants and conditional alternatives for a closed class, individual transmission disadvantage, count and packing inequalities, rank increase and the block tail. The physical transition-to-precedence arguments, graph reachability, seed coupling, continuous extension and interpretation are written proofs. The full selection process exports information. Reversing it requires the displaced records, packets and choices. This is a mechanism for extending a shared count across a population with pre-existing local moves. It leaves the origin of those moves and the thermodynamic arrow open.
