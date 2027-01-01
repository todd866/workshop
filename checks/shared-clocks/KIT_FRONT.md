# Can a shared clock pay for its own expansion?

[Lean inequalities and finite tables](KitFront.lean) · [Event checks](kit_front.py) · [Funded links](KIT_LOAD.md) · [Cold repair](KIT_REPAIR.md) · [Ring selection](KIT_BRAID.md)

A working loop can recruit a neighbour that starts with a different timing convention. At the best of ten initial charge settings, every failed connection does enough work to pay for its own replacement. A successful connection earns enough to offer two more. The new loop never reads the incumbent's private label. A pair of local refusals tells it when to try a different reference.

This gives takeover from a single arbitrary seed on a supplied finite binary tree, for any order of enabled events. After takeover the public counts stay close. The charges that decide who does the work can still explore a torus whose dimension grows by two per recruited neighbour. A rational control achieves the same growth without that dimensionality.

## What is supplied

Each node is an already funded three-site loop from [the docking model](KIT_DOCK.md). Its six possible internal orders are labelled by permutations $t=(t_0,t_1,t_2)$ of the ternary phases. The nine cuts of each cycle admit one internal next mover. At a level cut with all phases $p$, the left stocks on the three internal edges in their own units are $t_i-p\bmod 3$. A loop choosing marker $a$ parks at the level cut where the first stock equals $a$. Every free loop reaches its chosen cut in at most eight moves. There is no prescribed value of $a$.

At a new contact each loop waits at its own next marker. Mount two links, called rungs, from ports 0 and 1 of the parent to the corresponding child ports. Compensate their phase offset at mounting. Both the mixer and the motion gate use that offset. All internal phases and stocks are retained. The zero of the new link counts need not be the zero on existing links. From a marker, port 1 precedes port 0 on internal layer $n$ exactly when $n\bmod 3=a$. Either order of the two other private labels is possible.

As in [the service model](KIT_LOAD.md), a site can advance only when every incident edge permits it. Rejected attempts make no event. Each incident edge consumes a prepared 32-unit packet per accepted site move. A leading move is permitted only at equality of the endpoint counts. It gives 32 to the sum port, paying 14 for service, banking six for catch-up and holding twelve as a claim. The other end moves second. It gets eight plus six for service and releases the claim as one credit. Each rung starts with empty base store. Only completed pairs earn credits. Unused energy and retired equipment leave the accounts.

The difference port pays separate jobs. Use continuous charges here. At equality, the two ends hold $24x,24(1-x)$, with $0\le x<1$. The left job costs $24q$, the right $24(1-q)$, where $0<q<1$. The left leads for $x\ge q$ with left priority on ties. Otherwise the right leads. The lagging side receives 24 from the difference port before paying. The new left fraction is therefore

$$x'=\begin{cases}x-q&x\ge q,\\x+1-q&x<q.\end{cases}$$

This first-return map is an invertible circle translation. The charge is used to pay each job and dictates the next permissible move. The choice of rotation does not provide free energy. Hardware at six plus the charge at 24 per rung costs 60 units per pair. Include a nonnegative handling charge and call the total price $C$ credits, so $C\ge5$. The initial offer has exactly $C$ credits. No subsidies from internal motion, siblings or future packets are available for a retry.

## How a mismatch pays

Write $a,b$ for the two markers. Consider ten settings indexed by $i=0,1$ and $j=0,\ldots,4$. Initial left fractions and demands on ports 0 and 1 lie in these intervals.

| Port | Initial fraction | Demand fraction |
|---|---|---|
| 0 | $(2i+1)/4\ \pm 1/10$ | $1/2\ \pm 1/100$ |
| 1 | $(2j+1)/10\ \pm 3/100$ | $2/5\ \pm 1/200$ |

For $n=0,\ldots,10$ the lead decisions are independent of these perturbations. A left lead means the floors of $x-nq$ and $x-(n+1)q$ agree. The nominal floor arguments have clearance at least $1/4$ and $1/10$ respectively. Perturbations through index eleven are at most $0.21$ and $0.085$. Thus the left leads at 0 if $(i+n)\bmod2=1$ and at 1 if $(j-2n)\bmod5\ge2$.

For $a\ne b$, a circular wait is forced on layer $n$ if either of these conditions holds.

* $n\bmod3=a$ and the two rungs require left then right as their respective leaders.
* $n\bmod3=b$ and they require right then left.

In the first case the precedence is A1 before A0 before B0 before B1 before A1. The second reverses it. No vertex of this square can be the first to cross the layer. Different layers can interleave without changing this constraint.

Conversely at a mutual veto the two next internal movers must occupy different ports since one rung permits at least one end. Suppose A0 and B1 are next. Their internal order and the two vetoes imply the increment counts satisfy $A0\le A1\le B1\le B0\le A0$. Thus all four counts agree. The opposite internal orders and the required rung leaders are precisely a circular wait. The other case reverses the inequalities. Equal markers can never do this. If a mutual veto occurs, it occurs at the **first** forbidden layer, with exactly that many completed pairs on each rung. Any earlier one would be a forbidden layer itself, any later one would have crossed the first.

The first forbidden layer for $(i,j)=(1,2)$ is as follows.

| Parent, child | 0,1 | 0,2 | 1,0 | 1,2 | 2,0 | 2,1 |
|---|---:|---:|---:|---:|---:|---:|
| Layer | 6 | 5 | 9 | 5 | 8 | 7 |
| Released credits | 12 | 10 | 18 | 10 | 16 | 14 |

Across all six unequal orders the minimum released credits are

| $i$ vs $j$ | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| 0 | 8 | 4 | 0 | 0 | 0 |
| 1 | 0 | 0 | **10** | 6 | 2 |

At ten credits just one setting guarantees another try. Above ten none of these ten settings gives the guarantee. This is a worst-case comparison over this menu, not an optimisation over all physical devices.

## Growth under local moves

Start one root with up to two paid offers, one per outgoing edge. All other markers and private orders are arbitrary. Use the setting $(1,2)$ and $5\le C\le10$. Each trial runs the following controller.

1. When a newly engaged pair is ready at its markers, pay for the two rungs and mount them. A parked parent with two requests waits for both mounts before resuming. Unrequested loops are outside the event set and may enter at any autonomous cut.
2. At a mutual veto between the two endpoints on this contact, detach the rungs, keep $C$ of their released credits and advance only the child's chosen marker by one modulo three. Request a fresh mount. No change is made to the child's underlying phase. A retry always has funding, and at most two are required.
3. Each rung counts its first eleven completed pairs. As part of the last required catch-up, permanently accept the child and issue its offers. Retain only the first 22 credits for this calculation. They pay for up to two children with at least two credits left. An unsuccessful attempt cannot reach this threshold since every unequal pair blocks by layer ten. Further receipts are exported. No scheduled acknowledgement or shared timeout is needed.

**Why other sites cannot invalidate the test.** At any stage the mounted component is a tree of triangles with tentative leaves. During a fixed set of mounts the increment difference along any internal link or rung is bounded because an ahead site waits. Different starting offsets change the bound by a constant. On this finite component infinitely many site moves imply infinitely many at every site. A parked endpoint or a forbidden layer prevents this. With no such constraint, any infinite run advances both receipts on every trial.

There are finitely many mounts, veto repairs and acceptances because each child is requested once and each retry reduces its distance to the parent marker modulo three. There are also finitely many preparatory parks. Consider a hypothetical infinite tail without another such event but with recruitment unfinished. Detached requested children can make only finitely many moves before parking. A pending request in the main component either parks its parent after finitely many of the parent's moves or already has a parked parent. An incompatible trial cannot run forever. A compatible trial must eventually accept. Each possibility contradicts an infinite tail without another event.

A finite terminal state before completion is also impossible. An unparked detached target can move. Once all targets are ready, any parked parent can mount. Otherwise if the main component has no site move, point each loop at a neighbour blocking its unique internal mover. A finite tree forces a two-cycle. This is a mutual veto, impossible on accepted links and repairable on a trial. These arguments concern maximal sequences of engaged events. If unrelated activity is counted one needs progress on the engaged component. No rate in seconds is implied.

**A competitive comparison.** Give initial child markers independently and uniformly. A policy that keeps retrying the same marker can recruit only if the original marker agrees. Count reachable descendants, closing mismatched branches after the first failure so the control never holds up siblings. At generation $h$ on a full binary tree its expected count is $(2/3)^h$, from $2^h$ paths each requiring $h$ matches. Its expected total including the root stays below three at every finite depth. The adaptive policy reaches all $2^h$ at that depth. This compares occupied sites with the same initial offer budget and packet access. It does not compare occupation per unit of elapsed time or per total packet spent. The rule for trying another marker, directed opportunities and opening capital are supplied. The model gives a benefit for adopting a convention without paying for agreement in the objective.

## What one public clock leaves free

After recruitment every site progresses indefinitely by the tree argument. Count offsets can be chosen consistently across the tree because both rungs of a pair were attached at level cuts. At each attachment the new origin differs from the old marker by a whole number of three-layer periods on the parent. Thus every triangle has the same internal precedence between the two exposed ports at each common layer. Along a path of $d$ site links the differences of advances over any subsequent interval are bounded by $2d$.

One may inspect the simultaneous charge vector **by layer** without introducing simultaneous updates. For each link take its charge after its two moves of the specified layer, even when the readings occur at different events. Equivalently, from any sufficiently late equal-height cut, an equal-height cut one layer later is reached by a topological ordering of the next moves. The internal triangles are acyclic within the layer and a tree of them with common exposed-port order has no directed circuit. To reach such a cut from unequal heights, advance a source at the minimum height until all catch up. Links to higher neighbours permit that move. This construction is a choice of execution for analysis, never a demand made by the controller.

There are $D=2(N-1)$ inter-loop charges on $N$ loops. Their joint translation is by the negative of the $D$ demands. For almost every choice in the stated intervals, these demands and one are rationally independent, since the exclusions form countably many affine hyperplanes. [Kronecker–Weyl](https://www.math.uni-bonn.de/ag/ana/WiSe1516/multiple_recurrence/ergodic-theory-lecture-notes.pdf#page=15) then gives a dense, equidistributed orbit on the $D$-torus. At the rational centres the same adoption succeeds and the charge vector has period dividing ten. Selection for expansion alone does not select the larger dimension.

There is also a prediction consequence. Fix the independent demands. Two different initial fractions on an irrational rung eventually prescribe different leaders, since the interval of left leads and its nontrivial translate differ on an open set and the rotation is dense. At a level cut allow independent charges in an open box. Predicting the entire future list of leaders therefore requires a continuous real encoding of dimension at least $D$. Restrict to a small sphere of dimension $D-1$ in the box and apply [Borsuk–Ulam](https://www.cs.princeton.edu/courses/archive/spr05/cos598B/lec13.pdf) to any smaller code. Storing all $D$ charges suffices there. For $N=1$ the statement is vacuous. This concerns leader identities on all future layers, not the public count alone. Such boxes persist under any finite successful history away from ties by taking a sufficiently small neighbourhood of the independent mounting charges.

The mixer and return translations are reversible. The open accounting and adaptive controller presume directed spending, retention and retirement. An injective history extension could keep the replaced equipment, old flags and event choices. We do not price that archive, derive a thermodynamic arrow or establish autonomous Hamiltonian reproduction.

## Verification

[KitFront.lean](KitFront.lean) checks 13 local results including the first barrier, unique robust setting, retry counts, credit bounds and rotation arithmetic. The scheduling, branching and continuous dimension arguments above are written proofs. [kit_front.py](kit_front.py) uses the actual three-site cycles and funded gate, explores all interleavings to first decision for 360 pairs and 216 two-child forks, and checks 54 retry accounts. It checks representative endpoints of the charge intervals, with the uniform bound above covering their interiors. The fork checks end at the first decision. They do not simulate the entire growing tree.

Run `python3 -B kit_front.py` and `lean -j1 -DwarningAsError=true KitFront.lean` here with the adjacent Python modules, Python 3.10+ and Lean 4.36.0 with mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
