# Can a shared clock pay for its own growth from ongoing motion?

[Previous live population](KIT_LIVE.md) · [Lean](KitReserve.lean) · [Exact checks](kit_reserve.py) · [Related work on memory upkeep](https://github.com/todd866/deep-thought/blob/0bb5c141792b0f4cba0374c1bafd40f27cd3ce5b/atlas/MEMORY_UPKEEP.md)

A local rule that waits when ahead can arise through copying errors and spread using energy from the actual moving links. No phase resets, fresh encounters for scoring or pauses between mutations are required. A link that waits at both ends can always pay for itself. On a finite tree, once the first such link forms, all links eventually adopt it with probability one under the proposal law below. The eventual probability starting entirely independent tends to one on long paths. There is no useful upper bound on the time to takeover here.

## Local rules and energy supply

Fix a tree of $N\ge2$ sites of maximum degree $\Delta$. Every site has a phase in $\mathbb Z/3$. Each occupied edge has one gate per end. E allows a move. Y vetoes a move when its own site is one step ahead of the opposite end. Vacancies impose no veto. A legal event advances just one site by one step if all its incident gates permit it. This defines the possibilities without a shared phase or period. For probabilities, sites are proposed independently and uniformly, including rejected proposals which have no effect. This law supplies a random order.

At each accepted event every incident edge occupied at the start uses one fresh input packet. Two equal phasors with relative angle $2\pi d/3$ and total energy 32 pass through the lossless sum and difference mixer. The sum port receives $W=16(1+\cos(2\pi d/3))$, hence 32 for equal pre-move phases and 8 otherwise. The other port takes the balance. Each edge has a **separate** store $b$ capped at 6 and initially full. Service costs $m=12+\#Y$ on that edge. Waiting hardware costs one extra unit per end per use.

* If $b+W<m$, failed service consumes the available amount and the edge becomes vacant. The site still advances.
* Otherwise retain $\min(6,b+W-m)$. A high receipt of 32 always leaves at least 12 after service and refill. If there is both a high donor and a slot already vacant at the start of this event, choose one of each uniformly at this site. Pay 12 from that donor, six for hardware and six for a full new store. Unused work leaves the device. There is at most one birth.
* Copy the donor's gate at the firing site into both ends of the target. With probability $1/2$ keep both copies, with probability $1/4$ each flip only the left or only the right copy. Use independent coins. Leave the new endpoints at their actual phases after the move. A single E donor cannot create YY in one birth.

The cost and reserve are model choices. For a capacity $B$ the same payment argument works when $W_l+B\ge m_{\max}$, $B+2W_l<2m_{\min}$ and $W_h\ge m_{\max}+B+\text{birth cost}$. The independent stores prevent cross-subsidy by other edges. On a tree with a pooled budget the failure argument would need replacing.

## How a pair survives

On YY take the representative $d$ of right phase minus left in $\{-1,0,1\}$. A left move is allowed only for $d\ge0$ and subtracts one. A right move is allowed only for $d\le0$ and adds one. No wrap occurs in this representative. Equal phases give a high receipt and refill. From unequal phases only the laggard can move, paying for the low receipt with a full store and restoring equality. A new YY edge starts full even if its phases differ. Thus it never fails. Later copying cannot overwrite it.

Starting at formation the difference of the two move counts is the change in $d$, bounded in magnitude by two. From equality each return to equality advances both endpoints once. When the tree fills, the count difference along a path of length $j$ is at most $2j$ from that moment on. Every infinite sequence of accepted events then advances every site infinitely often. There is no supplied epoch or agreement about which endpoint leads each cycle.

## Why one surviving pair is enough

**Preparing one move.** Root the tree at the intended mover. For every child that vetoes the root via the root's Y gate, the child is one step behind. Recursively prepare that child and advance it once. The child can move relative to its parent because it is behind. Its movement either aligns that edge or vacates it. A newly failed edge cannot be refilled on the same event. Other branches cannot touch this edge because only a firing endpoint writes it. Damage on a side branch is allowed. No YY can fail. This uses at most one accepted move per site, including the root. A neighbour on a nonblocking edge can be held fixed by omitting its branch. In particular a legal event is always available.

Take a protected edge $ab$ adjacent to a still unprotected edge $bc$. Prescribe the following favourable finite sequence, stopping early if any new YY appears.

1. Align $ab$ by advancing its laggard if needed, holding the other end fixed. This costs at most $N$ proposals.
2. If $bc$ remains occupied, one end is E. Hold the opposite end fixed and advance that E end repeatedly, preparing moves on its own side. Until failure only these advances affect $bc$. A high fills the store. One low from full leaves at most two units, so another low immediately fails even at price 12. The three cyclic residues visit two consecutive lows within at most four uses from any start. Thus $bc$ becomes vacant in at most $4N$ proposals. The failing event cannot reuse the new vacancy.
3. If the advancing end was $c$, the donor $ab$ stayed aligned. If it was $b$, then immediately after its last move $b$ is either level with $a$ or ahead by one, by the signed YY rule. In the latter case advance $a$ once with $b$ frozen. This costs at most $N$ proposals and leaves $bc$ vacant.
4. Prepare $b$ without either the $a$ or $c$ branch. Fire $b$ on a high receipt from $ab$. In at most $N$ proposals there is a chance at least $1/(2\Delta^2)$ of selecting this donor, this target and a faithful copy, creating a new YY.

The desired next site can depend on the state so far. Each choice has conditional probability $1/N$. From every partially protected state, another protected edge therefore appears within $7N$ proposals with probability at least $p=N^{-7N}/(2\Delta^2)$. After $k$ such blocks the probability of no gain is at most $(1-p)^k$. There are finitely many edges and no losses of YY. This gives almost sure takeover conditional on a first seed and ongoing supplies. It permits extremely long waits.

## Can the first protected pair arise from all E?

On a path initially filled with EE, split the sites into disjoint blocks of five. In each block count a success only when a first YY appears on one of the four internal edges within twelve proposals to the block and before either outer guard site is proposed. Stop counting at a guard proposal even if it would have failed. Outside events cannot touch the four internal edges or change the guard phases before that stopping point. Only a firing endpoint writes a link. The restrictions of the iid site stream to disjoint blocks are independent uniform local sequences, as one sees by drawing the block label first and using independent site and coin streams per block.

The exact recursion counts $20^{12}$ equally likely local strings per initial phase pattern, with five sites and four copy coin values per proposal. Count every continuation after success. Count zero for either guard before success. There are $3^4=81$ initial difference patterns. The minimum and the uniform mean of the resulting probabilities are

$$q_{\min}=\frac{405707}{7812500000},\qquad
q_{\rm iid}=\frac{377625419}{1265625000000}.$$

Independent uniform site phases give uniform differences on a path. For any fixed phases use the minimum instead. The chance of eventual takeover is at least $1-(1-q)^{\lfloor N/5\rfloor}$.

| Sites | Any fixed phases | Independent uniform phases |
| ---: | ---: | ---: |
| 4,096 | >4.16% | >21.68% |
| 100,000 | >64.60% | >99.74% |

These are conservative lower bounds from many chances to form a seed. They do not give takeover by twelve global proposals. On just three sites with independent uniform phases, a separate exact propagation for 768 proposals brackets the eventual probability between 0.0238772345 and 0.0238772346. All vacant is absorbing. Assign every undecided trajectory to failure or success to obtain the two endpoints.

## Assumptions that matter

At capacity eight an EE edge at price 12 can survive a repeated high, low, low sequence forever even if only one endpoint moves. With no copying errors an all-E population cannot acquire Y. With exactly one error at every birth no donor can produce YY. A wider store, leakage, damage to occupied links, or access to the other mixer port can change the selection mechanism. The individual gate cost is explicit. It does not prove a disadvantage in every possible population.

The mixer conserves energy. The site increment can be undone given its label. Reconstructing the entire process would also require the old link states, outcomes and outgoing records. The supply of prepared packets, directed use of stores, copy machinery, order of proposals and persistence of occupied YY edges are assumptions. This establishes a common pace in an open model. Deriving an arrow from a closed reversible whole, preserving independent internal dynamics and selecting the hardware itself remain separate questions.

## Verification

Eleven Lean results check payment, the protected invariant, the four-use obstruction and a three-use control, copying, balance and the conditional geometric tail. The tree argument and independence of the guarded blocks above are written proofs. The standard-library Python check covers the local cases, the exact recursion over the guarded blocks and the three-site enclosure. It uses upward rounding of failure probabilities for the large-path lower bounds.

Use Python 3.10+ and Lean 4.36 with mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Set D to this directory's absolute path.

    python3 -B "$D/kit_reserve.py"
    lake env lean -j1 -DwarningAsError=true "$D/KitReserve.lean"
