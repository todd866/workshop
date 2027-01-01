# Can two groups agree on a clock neither started with?

[Lean](KitPeers.lean) · [Event and tree checks](kit_peers.py) · [Paid contact](KIT_FRONT.md) · [Selection for private motion](KIT_SLACK.md)

Two running loops meet. Neither has the right to impose its timing convention. If their contact stalls, each changes which internal alignment it marks according to its own blocked port. When the initial conventions differ, the result is always **the third convention**, including when the two parties exchange places. Every failed mount earns enough to pay for its own replacement.

On a known binary history of such meetings, the final convention and one three-valued difference per merger are exactly enough to recover all the starting conventions. This is a reversible description of the marker calculation. It accounts for neither the heat of the service jobs nor the full microscopic history of the apparatus.

## Both sides use the same rule

Use the [two-rung contact](KIT_FRONT.md) with setting $(1,2)$, price $5\le C\le10$ credits and the stated intervals of initial stocks and demands. Each side is a funded three-site oscillator. Its marker $a\in\mathbb Z/3$ selects a level cut by the left stock on the first internal link. There is no demand to set the instantaneous phases equal. Each side waits for its own marker. The device compensates the measured phase difference at the new interface. The distinct left and right service jobs are still supplied.

Accept once each rung completes eleven exchanges. At a mutual veto detach the trial pair, and apply the following identical instruction on each side before the next attempt.

* Blocked at port 0, advance your marker by one modulo three.
* Blocked at port 1, retreat by one modulo three.

No party reads the other marker, the number of elapsed layers or the other party's phase history to make this choice. The veto itself is a two-ended handshake. Let $n$ count completed exchanges per rung at a veto for analysis. The first-barrier proof implies that the side whose marker is $n\bmod3$ is blocked at port 1, the other at port 0. The actual contacts give this table.

| Initial pair | First veto at $n$ | After one repair | Final pair |
|---|---:|---|---|
| 01 | 6 | 22 | 22 |
| 02 | 5 | 11 | 11 |
| 10 | 9 | 22 | 22 |
| 12 | 5 | 21 | 00 |
| 20 | 8 | 11 | 11 |
| 21 | 7 | 00 | 00 |

Equal inputs pass immediately without a repair. Only 12 requires two repairs. The number of attempts can change under a swap even though the final marker cannot. Since the two rungs release $2n\ge10$ credits before a veto, no loan is needed beyond the first paid pair. The common result is

$$a*b=-(a+b)\pmod 3.$$

Among the nine constant pairs of increments $(d_0,d_1)$, five settle all inputs. No pair does so within one repair. Three do so within two, namely $(0,1),(1,2),(2,0)$. Only $(1,2)$ of the three changes both parties and always selects the absent convention on disagreement. Permitting the other policies matters. Service alone does not uniquely select this rule. In particular, the policies $(0,2)$ and $(1,0)$ also always settle, taking up to six repairs and always producing the same marker on unequal inputs, 1 or 2 respectively. If both parties always make the same increment, the initial disagreement survives every attempt.

## From a pair to connected groups

Assume a finite tree of possible contacts. Start with singletons at arbitrary cuts. Any edge between two components can initiate a merger. A component participates in one negotiation at a time, and disjoint negotiations may overlap. Require continued proposals while edges remain. The matching of proposals and the availability of the tree are assumptions. The result holds for every permitted merger order. No initial loop leads the population.

Each committed component has one common marker. To join two components use their adjacent boundary loops as the two parties above. After each veto, relay the signed marker change over each party's existing tree and wait for acknowledgements before its boundary loop seeks the new marker. An update changes the local choice for future meetings. Old contacts retain their physical offsets and service charges. An equal shift throughout a component preserves equality of marker choices, and during relay the old links need no marker to continue. A new attempt can start from the boundary loops' next chosen cuts. Private orders are preserved.

The relay is real extra hardware in this extension. Assume a control channel over each existing contact usable while the service ports wait. Price one forward message and one acknowledgement at one credit each per shift. Reserve four credits on each old contact per negotiation, since there are at most two shifts. Before admission let old links top up to four from completed exchanges. Readiness can propagate back on the tree using two more credits per old edge for a request and acknowledgement, kept in reserve from the preceding negotiation. Initially a new successful link has 22 credits from its two eleven-exchange tests. Keep two for the next request and acknowledgment. At each subsequent top-up require six fresh or retained credits beyond the two just spent, reserving four for shifts and two for the next request. Reserve $C$ for a first mount separately, for instance from completed internal exchanges of the proposing boundary loop. Do not reuse these receipts as offspring payments. Price the trial controller as in the original model. The election of proposals, local logic, storage and the implementation of the control channel have no further cost here.

While a component is free to run, every link can refill by the [tree progress argument](KIT_FRONT.md#growth-under-local-moves). Once a boundary is parked its neighbours can advance only finitely far. During an attempt, any complete stall forces a mutual veto on the mounted tree. Old contacts agree, so only the new contact can be responsible. Infinite motion advances all sites and thus completes a compatible test, while an incompatible one cannot cross its first barrier. Relays are finite and independent of the motion gates. Require progress on enabled control messages and participating components if unrelated work is allowed. Each admission consumes one edge and reduces the component count. This establishes common registration after $N-1$ admissions. Continued access to packets is indispensable.

## What survives the merger

The operation is commutative and idempotent. Adding a common offset to both inputs adds that offset to the output. On unequal inputs both original markers disappear from the visible answer. Yet $a*(a*b)=b$. The rule is the three-element Steiner quasigroup operation. The physical step here is obtaining it from the blocked ports of the loaded oscillators.

Grouping matters. $(a*b)*c=a+b-c$, whereas $a*(b*c)=-a+b+c$. They agree exactly when $a=c$. The same three inputs 0,0,1 give 2 or 1 depending on the first meeting. In any fixed merger tree a leaf contributes its input times $(-1)^{\text{depth}}$ modulo three. With independent uniform initial markers the final marker remains uniform even after fixing any proper subset of them, provided the tree is fixed independently of the inputs. An order chosen by contact speed could change the distribution.

Keep $d=a-b$ at the contact and $c=a*b$ as the shared marker. Then $a=c-d$ and $b=c+d$. [Lean](KitPeers.lean) proves both inverse identities recursively on arbitrary binary trees. At fixed final marker there are exactly $3^{N-1}$ initial assignments, in bijection with the histories of $N-1$ trits. A reversible representation needs at least this many distinguishable alternatives beyond that marker, including any information already present in the physical state. The count is conditional on a known tree. It does not charge erasure or provide the tree for free when it too must be recovered.

## Checks

[KitPeers.lean](KitPeers.lean) imports the original barrier calculation and checks 13 results including the two-repair rule, the classification through two attempts, symmetry, grouping and both directions of the tree reconstruction. The progress and relay arguments are written. [kit_peers.py](kit_peers.py) independently reads the stalled ports in 3,203 reachable states across 36 pair graphs, tests all nine policies and checks 323,175 assignments over every ordered full binary shape through seven leaves. It does not simulate an entire network with message delays.

Use Python 3.10+ with the adjacent modules and Lean 4.36.0 with mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 on the search path. From this directory run

    python3 -B kit_peers.py
    export LEAN_PATH="$PWD:$LEAN_PATH"
    lean -j1 -DwarningAsError=true -o KitFront.olean KitFront.lean
    lean -j1 -DwarningAsError=true KitPeers.lean
