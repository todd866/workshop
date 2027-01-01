# Can two running clocks compete for work without agreeing on everything?

[Funded turns](KIT_LOAD.md) · [Inheritance](KIT_INHERIT.md) · [Lean](KitDock.lean) · [Exact replay](kit_dock.py)

Two independently running three-site loops connect through two service links. Whether they survive depends on one shared timing convention and on the positions at which they meet. Each loop can keep a different internal order.

This yields an example of the evolutionary trap in 42. One local reading costs more than it returns. Two pay for themselves together. Reading a third site first gives a strictly improving route around the trap. The operating payoffs below are derived from completed exchanges, including those before a failure. We supply the contacts, the tariff and the available readings.

## What connects

Use funded YY triangles from [the earlier model](KIT_LOAD.md), with sites 0,1,2 around each loop. On internal edge $i$ from $i$ to $i+1$ the load is $(3,1)$. At an aligned internal phase $p$, let $x_i$ be the charge at the left end. The three labels $t_i=p+x_i\bmod 3$ are a permutation of the residues on a working triangle. In fact the local phase of site $i$ plus its left charge on that edge is invariant modulo three on every move. The left end advances and pays one, possibly also receiving three. A move at the right end leaves both terms alone.

At phase $p$ the edge with $t_j=p$ has its right endpoint lead. The layer order is $j+1,j+2,j$ modulo three. In particular site 1 precedes site 0 exactly at $p=t_0$. A triangle has nine positions in its autonomous cycle. We allow every position, including unfinished exchanges.

Now join two triangles A and B by rungs from A0 to B0 and A1 to B1. Give the rungs loads $(2,1)$ and $(5,2)$ respectively. Both start with full base stores and no service charge. They use the unchanged cold-start rule. An initial laggard can catch up. At a cold tie either end can lead. The first low funds the link, with the entire initial charge at the moving end. A site moves atomically only when every incident edge permits. There is no phase reset, common update round or imposed relative speed. A maximal execution counts accepted moves and never stops while a move is possible. A stream of refused proposals forever is excluded.

### The exact contact condition

Traverse A0, A1, B1, B0 and back to A0. Add each next phase minus the previous phase, represented in $\{-1,0,1\}$. Call the sum the winding. Every maximal execution runs forever exactly when

1. the winding is zero, and
2. the two $t_0$ labels agree.

In a surviving contact the count difference across every edge changes by at most two from the initial difference. There is a shared count up to bounded local offsets. The remaining two labels in each triangle may be exchanged independently. The same public label therefore permits four pairs of private orders.

**Why winding matters.** A nonzero winding is $\pm3$. Orient traversal to make it positive. Three of the four gaps are +1 and one is zero. Only the site just after the tie can move on this square. A move advances the tie by one edge. Within two such moves the new tie must have been reached by a low on a cold rung. The endpoint that caught up is now the only one funded to lead there. The square requires the opposite end, so it stops. No rung has completed a high followed by a low. Outside motions at site 2 cannot alter these gaps or rung balances and cannot continue alone.

**Why a different label loses.** With zero winding, lift all site phases to integer heights with adjacent differences at most one. The two triangle cycles themselves have zero winding. Each move advances its height by one. A layer $n$ includes the move from height $n$ to $n+1$ at each site. Layers can interleave. A forced follower at a given layer must have its predecessor already above that height.

For a rung let $J$ be the larger of its two starting heights. From layer $J+1$ its charge rotation is funded, including when it started at a tie. Start the comparison at $h=1+\max(J_0,J_1)$. The two $J$ values differ by at most one. In any continuing run the two rungs have respective charge sequences $x-n\bmod2$ and $y-2n\bmod5$ from this reference. If the labels differ, one triangle can require 1 before 0 while the other requires 0 before 1. Rung 0 leading from A to B and rung 1 from B to A then close a directed cycle, or vice versa with both orders reversed.

The three periods 3, 2 and 5 are coprime, so a forbidden combination occurs in the prescribed rotations. There are five forbidden layers per 30. [The finite Lean check](KitDock.lean) finds one at offset at most ten for all 60 distinct-label and charge cases. Nobody on the square can be first through that layer, even when earlier layers are unfinished. Thus each rung has completed at most twelve full exchanges from first contact, counting from its own $J$. This is a conservative bound. Exact cold-start replay finds at most ten.

**Why agreeing labels work.** Inside either triangle any path in a layer from one exposed site to the other respects the same relative order. A directed cycle crossing the rungs would require opposite orders. The orientations within each triangle are already acyclic. At the current minimum height, orient the required precedences between minima and leave cold choices free. A source can move since all higher neighbours allow catch-up. This applies also at partial initial layers. Bounded adjacent differences imply every site advances in an infinite execution on a finite connected graph.

The same reasoning works on a finite tree of triangles joined in this way. Zero winding on each square permits a global lift by adding triangles from the root, which is only a proof device. A directed cycle within a layer cannot switch exposed indices and switch back. On a single index the rungs form a tree. Any incompatible edge blocks the whole connected component eventually. For a common label, independently chosen private orders and initially aligned triangles yield $2^N$ working assignments on $N$ triangles. This counts distinct persistent orders across configurations. There is no entropy-rate claim. Giving both rungs the same permanently matched leadership sequence would remove the square test. On a graph with extra cycles the tree sufficiency argument does not apply.

## The competition with six resource units

A source offers to connect when its own edge 0 has just completed a low. Sample uniformly among its three such positions, with an independent uniform choice among the six source permutations. The receiving side can route to any of six already operating target types, each with a fresh independent uniform position among its nine moves. The choice of type precedes knowledge of that position. No receiver has to start at a specified phase. This supplies access to a stock of candidates, a common port labelling and comparable phase residues. Quantities below use 18 source cases times nine possible recipient cuts.

The local readings are $p$, the common phase of 0 and 1 at the offer, and $x$, the left charge on edge 0. The two right and left stocks sum to two, so the other stock adds no information. The third-site reading $z$ is its current phase. A reading means a single such register. A device already capable of jointly reading $p+x$ at the price of one would evade this cost model.

Each rung credits twelve surplus units at a high, released only at the matching low. Discard any extra surplus. No unmatched catch-up earns credit. Count up to 64 completed exchanges on each rung per attempt. This is a storage cap, with no common time deadline. Reached capacities do not inhibit later motion. The resulting score includes credits received by failed contacts. It measures useful delivered work, without charging for preparing the incoming packets, keeping the stock of candidates or replaying trials.

Following 42, each input maintained consumes one of six available operating units. Each remaining unit permits one attempt. The table gives expected completed exchanges after multiplying by those remaining attempts, before multiplying by the common twelve. The bounds hold for **every** maximal ordering of the allowed site moves, even one that depends on the complete initial state. Lower endpoints use one explicit routing strategy. Upper endpoints allow the best possible response to each observation and the best move order for each individual contact.

| Available inputs | Explicit target label | Continuing contacts out of 162 | Total expected exchanges |
| --- | --- | ---: | ---: |
| None | 0 | 46 | 242.22–252.44 |
| Phase $p$ | $p$ | 48 | 217.78–228.89 |
| Charge $x$ | 0 | 46 | 201.85–210.99 |
| Both $p,x$ | $p+x$ | 138 | 436.15 |
| Third site $z$ | $z-1$ | 69 | 285.09–290.65 |
| Third site and charge $z,x$ | $z+x$ | 93 | 304.07–307.19 |
| All three | $p+x$ | 138 | 327.11 |

All labels are modulo three. Explicit choices use target order $(a,a+1,a+2)$ for label $a$. The upper bounds include either order. The table rounds to two decimals. All comparisons use integer totals. No single local reading wins even against the lower bound for no reading. With the extra site accessible, the path $\varnothing\to z\to(z,x)\to(p,x)$ strictly improves at each step. The last step replaces one input. A rule confined to adding inputs cannot take that step. No three-input device can beat the local pair even if every attempt fills both stores, because $3\cdot128<436$.

### Deriving the task values

At a contact $p+x=t_0$. For each $(p,x)$ there are two completions of the private pair of labels. If $x=2$ the right-led edge was 0 and site 2 always moved before the low. Otherwise in exactly one completion site 2 has yet to move. Thus $z=p$ or $p-1$. A matching target survives eight of nine receiving positions, except at $x=1$, where it survives seven. This follows by summing the zero-winding cuts of the three target layers and is independent of target handedness. A mismatching label never runs forever.

For fixed $p$ a label can cover at most sixteen continuing contacts across the two completions and three possible charges. For fixed $x$ any label does equally well. For fixed $z$ the best label covers 23 cases. For fixed $z$ with $x$ also readable, the three best responses together cover 31. These are the row comparisons formalised in Lean. The Python replay also counts partial receipts recursively, taking minima and maxima over every possible successor until a jam. The first unmatched low is tracked separately. Maximise each upper score over the six target permutations independently within each class of indistinguishable source observations. Randomising among targets cannot improve that maximum.

For a cap $R$ per rung, an optimal ongoing count $n$ gives gross bounds $2Rn$ and $2Rn+24(162-n)$ before division by 162. For every $R\ge207$ these coarse bounds alone imply the same local trap and improving bypass. The exact recurrence supplies the tighter result at 64. The lifetime sampling law and tariff matter. With zero maintenance price the phase reading already increases the number of continuing contacts. A compound sensor paid as one input changes the result as well.

The proportional-share calculation in the 42 model starts with zero tasks. To include a functioning blind interface we count it as one base unit and raise the nominal budget to seven, leaving six productive attempts. The subsequent additions are differences of optimal gross yields. For a fixed deterministic schedule take integer totals over the 162 cases. The share comparison proved here applies to either ordering of positive founder counts. The schedule-independent inequalities also hold in expectation under mixtures. The competition concerns proportional shares. No fixation or search dynamic is assumed to discover an optimal controller.

## Separate test of message size

Allow a message from the full source state at **any** of the nine cuts per type and keep the receiving cut hidden. Here a menu of $m$ distinct target responses costs $14m$ per attempt and each rung credits at most 32 exchanges. This is a different tariff from 42's. Price 14 is a modelling choice equal to one prior two-gate service bill. We do not infer a thermodynamic price per symbol.

Maximising over all 63 nonempty menus, the best sustained-contact probabilities for one to six symbols are respectively $20/81,40/81,60/81,182/243,184/243,186/243$. The best three-symbol choice sends the shared label and routes to the increasing cyclic order for that label. It earns $4742/9$ net units per attempt. For an uncovered label, grant the full 24 pre-jam credits, each worth twelve. When a matching target is present, even the worst matching choice fills both stores in at least four of nine positions, worth more than this allowance. Wound matches pay zero. These bounds put every other menu size below the three-symbol return. Fully copying the source's permanent permutation gives only $59/81$ sustained contacts. A six-symbol strategy gains by using the current cut as well.

## What has been checked

[KitDock.lean](KitDock.lean) imports the local charge dynamics and gives a standalone proof of the proportional-share comparison used in 42. Its seventeen theorems cover the tag update, a forced cycle window, the resulting abstract precedence barrier, receiving-cut counts, signal comparisons, long-cap inequalities, the short-cap comparison given the enumerated envelopes, and the share bridge. The network reduction, the tree argument and the physical interpretation are written arguments. The 64-credit envelopes are exact computational inputs to Lean.

[kit_dock.py](kit_dock.py) imports the earlier payment implementation. Across all 2,916 pairs of independent cuts, 708 continue, 672 have winding and 1,536 have zero winding but incompatible labels. The good closure has 1,963 distinct relative states, all with successors. The bad recursion visits 3,572 and terminates on every branch. Counts reuse equivalent states. No sample trajectories substitute for the scheduler check.

Use Python 3.10+ and a Lean 4.36.0 Mathlib environment pinned to fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Set D to the absolute directory of this note.

    python3 -B "$D/kit_dock.py"
    OUT=$(mktemp -d)
    cp "$D/KitLoad.lean" "$D/KitDock.lean" "$OUT/"
    lake env sh -c 'cd "$1" && export LEAN_PATH="$1:$LEAN_PATH" && lean -j1 -M6500 -DwarningAsError=true -o KitLoad.olean KitLoad.lean && lean -j1 -M6500 -DwarningAsError=true KitDock.lean' sh "$OUT"

The model starts with working loops. Selecting a compatible partner differs from converting an incompatible one. This experiment supplies local couplings, available candidates, fixed labels, storage, payment rules and continued energy. Successful rotations are reversible. The whole contest has no closed-system reversibility proof and no demonstrated biological or cosmological implementation.
