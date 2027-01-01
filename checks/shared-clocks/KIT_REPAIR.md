# Can incompatible neighbours learn to share a clock?

[Two-loop contact](KIT_DOCK.md) · [Funded turns](KIT_LOAD.md) · [Lean](KitRepair.lean) · [Finite audit](kit_repair.py)

Keep the neighbours fixed. Connect two already running three-site loops by two fresh links. Only 708 of the 2,916 labelled starting pairs can keep working unaided. A device that reads the two phase gaps **only when both loops block each other** can recover all 2,916 starts. It can pay for that recovery with one initially spare pair of links and proceeds from completed work, even if it can never store more than the cost of one pair.

Two of the 128 deterministic response tables in this family achieve this guarantee. Neither reads the two private timing rules, chooses a master or resets a loop. This is adaptation at a contact. We supply the repair hardware, its offset convention and the tariff. The calculation distinguishes strategies by worst-case resource use. It does not derive the evolution of the winning rule.

## What a neighbour can do

Use the funded YY triangles of [the contact model](KIT_DOCK.md), with three phase residues and loads $(3,1)$ internally. Each working triangle has three invariant labels, a permutation of $0,1,2$. The label $t$ of edge 0 is the phase of site 0 plus its left service charge modulo three. There are nine cuts of each autonomous cycle. At any cut there is exactly one internally possible mover. In layer $p$, site 1 precedes site 0 just when $p=t$.

Connect ports 0 and 1 of A to the corresponding ports of B by rungs with loads $(2,1)$ and $(5,2)$. Each contact has its own offset $s$ modulo three, initially zero. It acts on B's two phases at that contact alone. Put

$$d_i=(p_{Bi}+s-p_{Ai})\bmod3.$$

A site can move only if all its internal edges and rungs allow it. A repair becomes possible when A's unique internal mover is vetoed by this contact and B's unique mover is also vetoed by this contact. This is a local test of two positive wait conditions. No duration of inactivity has to be measured.

At a mutual veto, retire the two rungs. Leave both triangles and every other contact untouched. Increase $s$ by the **first nonzero** entry of $(d_1,d_0,f)$, where $f$ is a fixed 1 or 2. Mount two cold rungs using the corrected gaps. A constant change of B's phase origin at one interface adds the same residue to its three labels there. Neither loop changes its internal order. A repair and an accepted site advance are both atomic events. We consider maximal sequences of these events, with no precedence between enabled events and no infinite stream of rejected requests.

## Why at most three repairs suffice

Use signed gaps in $\{-1,0,1\}$. The winding $W$ around A0, A1, B1, B0, A0 is their sum, with B phases corrected at this contact. It is $0$ or $\pm3$. The [cold contact theorem](KIT_DOCK.md) gives indefinite operation exactly for $W=0$ and $t_A=t_B+s$. The current state after any remount is another cold contact at two autonomous cuts.

* A forward move cannot wrap a signed gap because an ahead endpoint waits. It changes the two terms incident to the mover with opposite signs. Winding stays fixed between repairs.
* If $W=3$, the four directed gaps consist of three ones and a zero. In signed notation $(d_1,d_0)$ is $(1,-1)$, $(1,0)$ or $(0,-1)$. Adding the first nonzero gap to both rungs removes the winding in all three cases. Negating the gaps handles $W=-3$.
* If $W=0$, lift the square to integer heights. The two vetoed movers have to be at different ports because a rung always permits at least one direction. Suppose A0 and B1 are next. Their internal permissions give $A0\le A1$ and $B1\le B0$. The vetoes give $B0\le A0$ and $A1\le B1$. All four heights coincide. Exchanging the two indices gives the other case. Thus both gaps vanish and the opposite internal precedences at that layer imply different corrected labels. The step is $f$.

Give a wound contact rank three. Otherwise its rank is the least nonnegative residue of $t_A-t_B-s$ for $f=1$, or $t_B+s-t_A$ for $f=2$. Every repair strictly reduces rank. The proof uses the labels but the device never queries them.

## Paying before the next move

One credit is twelve units. Each rung has its own input packet. A high brings 32 to the sum port, leaving at least twelve after 14 for ordinary service and up to six for replenishment. Set one credit aside, releasing it only on the matching low. A cold catch-up without a prior high earns nothing. Unfinished claims on retired rungs are lost. The difference port still funds the service charges as in [the loaded link](KIT_LOAD.md).

One new rung costs one credit, six for hardware and six for its full base store. Its service charge starts uninitialised. The first two rungs and the spare pair together cost four credits, which could be set aside from four earlier completed high-low exchanges. Here they are supplied. Every contact keeps its own reserve. Pay two credits at each repair before either replacement can move. Ordinary future input packets remain necessary. This accounting assigns no additional costs for the controller logic, changing the reference or discarding retired equipment. It is an open system.

For a lower bound, allow unlimited saving. At a live cold mount the remaining need is zero. At a mutual veto it is two plus the need at the next mount. At other states take the maximum over permitted site moves of the successor need minus the receipt, floored at zero. Track both unmatched initial lows. The recursion explores every reachable failing branch. Termination for each table is checked by completing the recursion without assuming any cycle can be paid through. The seven observed gap pairs are 00, 01, 02, 10, 12, 20 and 21. A table chooses +1 or +2 at each.

| Worst initial reserve after first mount, unlimited saving | Tables |
|---:|---:|
| 2 | 2 |
| 3 | 6 |
| 4 | 24 |
| 6 | 96 |

Both constant choices need six. For each winner, 2,184 labelled starts need zero extra credits, 60 need one and 672 need two in the unlimited calculation. A separate replay caps the bank at two after each receipt and debits two at every repair. Both winners pass starting full. After remounting from **each of 96 reachable jam states**, even starting the replacement with zero credits suffices. The weaker tables already fail with unlimited saving, so imposing this cap cannot rescue them.

## A connected population, and a counterexample

Take any finite tree of $N$ such triangles with a separate adapter and prepaid reserve at every contact. Use the same two ports for all neighbours. Project a global run onto a pair, deleting unrelated steps. Every retained site move is legal for that pair, including the simultaneous effects at its two internal edges. Repairs of other contacts change none of these data. Projected runs are legal prefixes, so all local budget and rank bounds apply even when another neighbour prevents progress. There are at most $3(N-1)$ repairs in total.

If no site can move, let each triangle point to one neighbour vetoing its internal mover. Following these arrows on a finite tree gives a mutual veto. Its repair is funded. Thus a maximal run is infinite. After the last repair there must be infinitely many site moves. Across any edge the difference of the two counts since that cut is a change of signed gap, of magnitude at most two. Connectedness and finiteness force every site to advance unboundedly, without a fairness assumption. Along a path of $d$ site edges the drift is bounded by $2d$.

Projecting each surviving contact from its last mount now gives an infinite pair run. Therefore $s_{AB}=t_A-t_B$. Assign reference corrections $q_B-q_A=s_{AB}$ along the tree. The corrected labels $t_v+q_v$ agree up to an arbitrary common choice of origin. These corrections only describe the result. No global reference is broadcast. The other two labels can still be permuted independently in each triangle, leaving $2^N$ private order assignments at fixed public labels. This counts alternatives across configurations, without claiming a positive entropy rate.

On a ring of three triangles start with respective common internal phases 0,1,2 and label triples $(0,1,2),(0,2,1),(0,1,2)$. The internally enabled sites are 1,0,0. Each is blocked by its predecessor alone. Every pair runs indefinitely in isolation, yet the ring freezes with no enabled repair. Coordination here depends on how the contacts fit together.

## Reproduction and scope

From this directory with Python 3.10+ and the Lean 4.36.0 environment at mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, run

    python3 -B kit_dock.py
    python3 -B kit_repair.py
    lean -j1 -DwarningAsError=true KitRepair.lean

The exact Python enumeration reuses the transition rules of [kit_dock.py](kit_dock.py), [kit_load.py](kit_load.py) and [kit_reserve.py](kit_reserve.py). There are 236 distinct live cold states after forgetting a common rotation and 3,572 reachable failing states including the 96 jams. The ten Lean results check winding removal, no wrapping, the height and rank arguments, the offset identity, the mutual-veto implication under rooted-tree depth hypotheses and scalar budget steps. The physical reduction, projection to pairs, full reserve enumeration and population conclusion are not jointly formalised in Lean.

We began with individually working loops, a shared three-residue representation and a capacity to service a contact. The result explains how independently set conventions can become compatible without choosing a partner or installing a scheduler. The origins of the loops, the common alphabet and the supply of prepared packets remain separate questions. A closed reversible model would also have to account for displaced rung information.
