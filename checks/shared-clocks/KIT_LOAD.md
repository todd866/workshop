# How much private motion can a shared clock keep on a loop?

[Starting model](KIT_RESERVE.md) · [Earlier private rotor](KIT_ROTOR.md) · [Lean](KitLoad.lean) · [Exact checks](kit_load.py)

A clock can spread while the job of moving first passes back and forth. In this model unequal bills at the two ends of a link force a reversible rotation of its charge balance. The charge decides who leads, who receives the next packet and who can copy a gate. There is no separate private rotor or reward for timing.

The graph matters. On a tree, coprime local periods let a common count run through every combination of private charges. On a simple ring the same independence eventually makes every site wait. A ring that keeps moving must give up at least **one bit of joint state capacity** at matched counts. The bound is sharp. This counts accessible states on one recurrent trajectory. It is neither heat dissipated nor a bit written at each move.

The most direct test uses three links with identical workloads. Two ensembles have the same one-link and two-link laws. In one, six of nine configurations keep delivering work forever. In the other, all nine stop. These are prepared comparisons. A separate calculation starts all gates independently moving and finds a small positive chance of forming a working triangle.

## One packet, two jobs

Use the [resident reserve rules](KIT_RESERVE.md) throughout. Sites move by one step modulo three, one site per accepted event. E always attempts. Y waits when ahead on that edge. Any veto stops the whole site and leaves all accounts unchanged. Each occupied incident edge uses its own mixer packet of 32 energy units. Equal pre-move phases give the sum port 32, unequal phases give 8. Its own store holds at most six. Service costs twelve plus one per Y gate. Failed edges become vacant. When a successful high receipt and a previously vacant incident slot are both available, choose a donor and a target uniformly. One copy costs twelve, covers hardware and a full new base store, and uses the firing gate at both ends with at most one bit flipped. The probabilities of no flip, left flip and right flip are 1/2, 1/4 and 1/4. Phases are never reset.

Give every physical slot, including slots occupied by EE, a fixed load $(q,k)$ with $0<k<q$ integers. Divide its **difference** port's low-event energy of 24 into $q$ equal units. The same 24 units are used whatever the denominator. Each site has a separate account on each incident edge. The left job costs $k$ units per left move and the right job $q-k$ per right move. There are no transfers between ends. A move when aligned has no difference output. On an unequal move the entire difference packet goes to the moving end. These routing and service requirements are supplied.

* A new link starts without charge or service obligations. Its first successful low uses the difference packet to put $q-1$ units at the moving end and zero at the other. The spare unit exits. Jobs begin after this bootstrap. A vacant or failed link retains no usable store.
* Under service, pay the moving end's job out of its local charge plus any new difference packet, then cap that end at $q-1$. Excess exits. The sum-port test still applies independently. When aligned, Y also vetoes if it cannot pay its job. E attempts even if short, losing the link on failure. A failed link cannot donate. Other incident edges apply their own accounts.
* Debits, discarded charge and unserved jobs do not earn a bonus. Only the original sum-port surplus funds copying. The order of local payments and the policy for connecting the second port are physical assumptions of this model.

Consider an active YY link at equality with charges $(x,q-1-x)$. Exactly one end can afford to move first. Left can lead precisely for $x\ge k$. If left leads it pays $k$, and only right can finish. Right receives $q$ then pays $q-k$. If right leads, left receives the packet on finishing. In either case no charge spills and

$$x'=\begin{cases} x-k & x\ge k,\\ x+q-k & x<k.\end{cases}
\qquad x=(x'+k)\bmod q.$$

Thus $x_n=(x_0-nk)\bmod q$ at successive equalities. This follows from payment and the base gate. On a cold YY link, either a laggard first bootstraps to equality, or an initial tie allows either leader and then the laggard bootstraps. The original sum-port invariant still protects YY. On any other link a successful return to equality after bootstrap also leaves total charge $q-1$. Indeed an attempted second advance by the same leader can wrap the gap, but that leaves a depleted base store at unequal phases. The next low necessarily fails before a return to equality.

From here take reduced loads, $\gcd(k,q)=1$. Every charge occurs once per $q$ returns. Left leads $q-k$ times and right leads $k$ times. A common fixed leader cannot do these jobs. More generally a repeating leadership word must have period divisible by $q$, since over $p$ turns the change in left stock is $q$ times the number of right leads minus $pk$. A nonzero drift repeated indefinitely contradicts bounded charge. The balance is an operational state, visible in future payment decisions. The workload fractions are inputs. We have derived their timing consequences.

## Trees still admit recruitment

Before the first YY appears an edge can fail earlier than in the base model. After appearance it persists. Here is why extra vetoes cannot keep a protected region from expanding on a finite tree with continued packets and iid uniform site proposals.

1. **Prepare an intended move.** On a blocking child edge the child is behind, or it is level and can afford to lead while the parent cannot. Advance a trailing child once. The edge fails or aligns. If the parent still has to wait at equality, advance the child once more. An unbootstrapped edge at equality never blocks. Recursively prepare each child move on its own side. Its parent edge permits that move, and no other branch can undo the preparation. Previously occupied links cannot be reborn in the event that breaks them. At most $1+2\sum T_{\rm child}\le 2^N-1$ proposals suffice for the prescribed sequence on $N$ vertices. A nonblocking neighbour's branch can be omitted. Side links can fail. No YY is lost.
2. **Make room.** Take YY edge $ab$ next to unprotected $bc$. If occupied, freeze the far end of $bc$ relative to its E gate. Repeatedly prepare and move that E endpoint, suppressing proposals at the other end. It cannot veto on $bc$. Within four uses the edge fails since the three residues give consecutive lows within four trials and the base store cannot cover both. Job failure can only shorten this run. Now $bc$ is vacant.
3. **Deliver the right copy.** Prepare and fire $b$ without the $c$ branch until $b$ leads on $ab$. The first move either leads or closes to a funded equality. Every $q_{ab}$ subsequent exchanges include a lead by $b$. When it leads, choose $ab$ as donor, $bc$ as target and copy faithfully. If an earlier compulsory birth fills $bc$, a faithful copy gives YY immediately or gives EE. For EE, empty it again by advancing $c$ while holding $b$ fixed. This does not touch $ab$.
4. **Bound the chance.** Write $Q=\max q_e$ and let $\Delta$ be the largest degree. At most $M=(4+5(Q+2))(2^N-1)$ proposals suffice. At each step the desired site, donor, target and faithful outcome together have conditional probability at least $1/(2N\Delta^2)$ whenever required. Thus each block has conditional chance at least $(2N\Delta^2)^{-M}$ of gaining a YY unless already full. The [geometric tail argument](KitReserve.lean) and finitely many permanent gains give almost sure takeover from a seed. This bound gives no practical takeover time.

Every full tree can move. Adjacent move counts differ by at most two from takeover because the signed phase gap stays in $[-1,1]$ without wrap on YY. In an infinite sequence of accepted moves all sites therefore progress. Each link bootstraps and each endpoint eventually plays both roles.

## Where the first pair comes from

Start an open path with all links EE. Retain the five-site test from [the base model](KIT_RESERVE.md). Stop with success if YY appears on an internal edge within twelve local proposals before either outer guard is proposed. A guard freezes the evidence at its first proposal. Outside events can neither fire the guards nor touch the four internal links. A five-site proposal and a four-way copy coin give twenty equiprobable branches, including unused coins.

For a bound uniform in loads, the code follows the first funded tie exactly. The end charged at bootstrap is always the sole possible payer at that tie. Drop an unresolved branch at a later funded tie when its history no longer identifies a payer. This discards some successes. Among all 81 gap strings, only 1122 has a zero certificate. The mean is $671089/2343750000$.

In six consecutive sites use the better of the two overlapping five-site certificates for the given starting gaps. This is a choice in the proof only. They cannot both read 1122. Enumerating the 243 strings gives

$$p_{\min}=\frac{128983}{3906250000},\qquad
p_{\rm iid}=\frac{3022634917}{7593750000000}.$$

For disjoint six-site blocks, the restricted proposal and coin streams are independent conditional on initial phases. With independent uniform phases the initial strings are also independent across blocks. The chance of eventual takeover is at least $1-(1-p)^{\lfloor N/6\rfloor}$.

| Sites | Arbitrary fixed phases | Independent uniform phases |
| ---: | ---: | ---: |
| 4,096 | >2.22% | >23.77% |
| 100,000 | >42.32% | >99.86% |

The result tends to one for arbitrary fixed phases. The twelve proposals apply to the five-site seed test. Neither the time to grow the rest of the path nor the two probabilities in the next comparison follow from this table.

## What survives behind a matched count?

On a tree, lift phases to integer heights by following the signed gap along each edge. A site move adds one to its height. Choose any additive origin. From an active tree, advancing sites of minimum height can bring all heights level. Among adjacent minima orient edges from the forced leader to the follower. This forest has a source, and any higher neighbour permits a laggard to move. Repeat until the minimum rises. No external epoch is needed by a site.

From level heights, group the next move of every site as one layer. This is an accounting device. Real moves can overlap layers. On each edge the two moves of a layer must occur in the funded order before the leading move of the next layer. The edge consequently sees the same sequence of charges in every progressing interleaving. The layer boundary can be realised by taking a topological ordering of the orientations at that layer. In another execution it may be a cut through completed local events rather than a simultaneous state.

For $m$ edges the number of distinct charge vectors at matched counts is exactly

$$P=\operatorname{lcm}(q_1,\ldots,q_m).$$

Two layers agree exactly when their difference is divisible by every $q_i$. When the periods are pairwise coprime, every one of the $V=\prod_i q_i$ possible vectors appears, independently of the starting offsets. At a uniform random layer modulo $P$ the charges are independent. This is extensive log state count, with no fresh choices needed to drive the charge rotations. A finite periodic orbit has zero asymptotic entropy rate. A claim of unbounded independent information production would be stronger and false here.

## Closing a loop costs at least one bit

Take a simple ring of at least three vertices, all links active YY, from equal phases. Label each edge from vertex $i$ to its successor. At matched layer $n$ orient the edge toward the endpoint that must move second. A layer is blocked exactly when **all arrows run around the ring in the same direction**.

To see why interleaving does not help, label the move from local count $n$ to $n+1$ by $n$. For a blocked layer no vertex can be first in that layer, even if earlier layers are unfinished elsewhere. If a legal sequence stops before reaching the first blocked layer, take the sites at minimum count. Unless all sites are at that same blocked layer, the orientations on the minima are acyclic. A source there can advance, a contradiction. Bounded count differences imply that on a ring of $m$ vertices the first obstruction at layer $j$ stops every maximal execution after exactly $mj$ accepted moves. If there is no obstruction, every maximal sequence continues and all sites progress. This uses the aligned start. Initial winding on a loop can be a separate obstruction.

If the $q_i$ are pairwise coprime the Chinese remainder theorem gives a layer below $V$ at which every left account is empty. Every left site must then wait for its right neighbour. The ability to visit **every** combination of private charges has forced a deadlock. Thus a live ring has a repeated prime factor between at least two periods and

$$P\le V/2,\qquad \log_2 V-\log_2 P\ge1.$$

This bound is tight. Take two period-two edges with opposite charges and all remaining periods odd and pairwise coprime. The two edges always point in opposite senses around the ring, so no obstruction is possible. Every other charge is free at matched counts and $P=V/2$. Starting the two edges in phase instead permits a deadlock. A common factor alone does not secure motion.

In fact, equality for a live ring requires those two period-two edges. If $V/P=2$, prime factorisation permits exactly two even periods with gcd two. All other pairs are coprime. Conditional on layer parity, the two even edges independently range over their prescribed charge parity classes, and the odd edges have full range. This follows by solving the two congruences with common divisor two and then using coprimality of the other periods. To exclude both uniform orientations, each of the two even edges must therefore have a fixed leader on each parity class, opposite to the other. For $q>2$ some two charges of the same parity lie on different sides of $k$ (use 0 and 2 for $k=1$, or $k-2$ and $k$ otherwise). So both even periods must be two.

## What pair statistics miss

Set all three triangle loads to $(3,1)$. A right endpoint leads at layer $n$ exactly when its starting left charge equals $n\bmod3$. Sustained service requires all three residues to occur. Equivalently the three starting charges must be a permutation of 0, 1, 2.

Sample uniformly among triples with $x_1+x_2+x_3=r\bmod3$. Every ordered pair of charges has exactly one completion for every $r$. Each of the three pair distributions is therefore uniform and identical across the ensembles. For $r=0$, six of the nine triples are permutations and work forever. For $r=1$ or $2$ none are. This distinguishes the **initial** joint laws. A single link observed after stoppage can of course expose failure.

Can the working arrangement form from all E? On a triangle, start with iid uniform site phases, full base stores and no service charges. The exact transition calculation follows proposals, payments, vacancies and births. Once all three links are funded YY, adjacent endpoints cannot both move. There is at most one enabled site. A repeated state under accepted moves proves sustained operation, and a terminal state proves a jam. Denied proposals leave that classification unchanged. At 48 proposals the following masses have already reached their indicated classes, rounded down.

| Loads | Sustained funded YY | All vacant | Funded YY jam |
| --- | ---: | ---: | ---: |
| (3,1), (3,1), (3,1) | 0.23556% | 93.97146% | 0.18775% |
| (2,1), (2,1), (3,1) | 0.32515% | 93.51733% | 0.08948% |
| (2,1), (3,1), (5,2) | 0% | 93.72736% | 0.41790% |

The remainder is unclassified at this horizon. The first two rows give positive lower bounds, with large failure probabilities. On a triangle a fully funded live orbit must visit equal phases. If all three phases differ, every site is ahead of one neighbour and none moves. With only two distinct phases, the lagging sites must catch up before a higher site can advance, unless already jammed. Thus the coprime obstruction rules out sustained fully funded operation in the third row at any horizon. We do not exclude continued activity with vacancies or E gates.

## Verification and limits

[KitLoad.lean](KitLoad.lean) has seventeen theorems. These include the payment identities, inverse and exact orbit criterion, simultaneous targeting, a barrier from local precedence, the factor-two bound given the least-common-period property, parity witnesses, opposite period-two turns and the finite triple counts. The graph argument connecting precedence to the physical moves, tree recruitment, the equality classification and the probability argument are written proofs.

[kit_load.py](kit_load.py) imports [kit_reserve.py](kit_reserve.py). It checks 21,320 paid exchanges and 85,340 reachable states on a four-site path, including positive-probability routes to takeover from every seeded state there. It compares the layer prediction with all enabled asynchronous moves from 46,656 funded triangle starts over 729 load assignments. Exactly 4,884 starts run indefinitely. Four squares exercise genuine competing move orders. At periods 2, 3, 5, 7 none of 210 starts run indefinitely. At 2, 2, 5, 7 exactly 70 of 140 do. The script also verifies the pair histograms, guarded blocks and independent-start calculations by integer arithmetic.

Run in a Lean 4.36 environment with mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and Python 3.10+. Set D to this directory's absolute path.

    python3 -B "$D/kit_load.py"
    lake env lean -j1 -DwarningAsError=true "$D/KitLoad.lean"

The supply of fresh phasors, local orientation of a turn, graph, workloads, charge caps, sensing, copying and random proposals remain supplied. A bigger reserve, bypass, damage, pooled energy or split delivery changes the problem. The charge update on a successful exchange is bijective. The whole open process still exports displaced information and uses prepared energy. This establishes neither a thermodynamic arrow from a closed universe nor selection of the workloads themselves. No observed biological or cosmological frequency is inferred.
