# Can a shared count win when only one site moves at a time?

[Lean inequalities and trace invariant](KitWalk.lean) · [Exact enumeration](kit_walk.py)

Give $n$ sites one shared carrier with $n$ possible internal states. Let each site specialize in any one conversion of that carrier. Its own store changes when it performs the conversion. **Among all wirings, the ones that maximize mean filled storage after sufficiently many attempts are precisely directed cycles through every carrier state.** In every winning wiring the changes in any two stores stay within one unit on every possible history. This includes histories full of reversals.

No simultaneous action, comparison of counts, or reward for matching enters. A shared physical resource matters. The calculation supplies access to the carrier and selects its wiring. It does not explain the origin of that access.

## Reversible moves

Take integers $n,K\ge2$. Each site chooses an ordered pair of carrier states. Repeated pairs, self loops, isolated states and disconnected components are all allowed. Start with empty output stacks of capacity $K$ and choose the carrier's state uniformly. Each site has $K$ untagged input packets. A forward move along its edge $a\to b$ changes the carrier from $a$ to $b$ and transfers one input packet to the site's output, tagging it 0 or 1. A reverse move at $b$ pops the actual top tag, returns the packet and sets the carrier to $a$. Empty sources cannot move. Tags have equal energies. Each operation has an inverse edge, including both choices on the return trip.

For the comparison, give each enabled labelled move probability $1/(4n)$ per attempt and hold otherwise. The finite walk is symmetric with holding probability at least 1/4. Its equilibrium on the component of the start is uniform. Sampling remains stochastic. The reversible edges alone do not provide the sampling law, the low multiplicity initial state, or an arrow. Net storage is a stock measured from preparation. Equilibrium current is zero.

## Why every other wiring loses

Write $x_e$ for the packets stored by edge $e$, $L=nK$, and $D=L-\sum_e x_e$. At vertex $v$, outgoing minus incoming stored packets equals the initial occupancy minus the current occupancy. Each move changes the two sides identically. If any vertex has unequal degrees, some vertex has outdegree exceeding indegree by $d\ge1$. At that vertex

$$
1\ \ge\ Kd-\sum_{\rm out}(K-x_e)+\sum_{\rm in}(K-x_e)\ \ge\ K-D.
$$

Thus $D\ge K-1\ge1$ on every path. If a balanced graph has an isolated vertex, starting there leaves all stores empty, so the mean deficit is at least $L/n=K$. Otherwise every outdegree is positive and their sum is $n$. Every vertex has exactly one entrance and exit. Two or more cycles leave at least one whole store inaccessible. In all losing cases mean storage is at most $L-1$ at every attempt.

On a spanning directed cycle, signed crossings into any proper arc equal its change of occupancy. The two boundary counts therefore differ by at most one. From any start each additional stored packet has a unique site, determined by total depth modulo $n$. Only its tag is free. A reverse move always undoes the last forward step of the reduced walk. Consequently the reachable configurations form a full binary tree up to depth $L$, with $2^j$ distinct states at depth $j$. In particular the same maximal count vector admits $2^L$ tag histories. These are storage alternatives, not a proof of $L$ independent dynamical frequencies.

The stationary mean depth is

$$
L-1+\delta,\qquad \delta=(L+1)/(2^{L+1}-1)>0.
$$

For a finite sufficient horizon, the expected drift before first hitting $L$ is at least $1/(4n)$, so summing the stopped drift gives $\mathbb E\tau_L\le4nL$. Starting at the top, expected depth at any later attempt is at least the stationary mean. Couple depths by using the same proposed increment (up with probability $2/(4n)$, down with $1/(4n)$, otherwise hold), clamped at 0 and $L$. Order is preserved. Conditioning on the first hit therefore bounds the mean from below by $L-1+\delta-4nL^2/t$ after $t$ attempts. Any integer $t>4nL^2/\delta$ suffices. This conservative bound makes no claim about fast selection.

## What competition can and cannot do

If groups reproduce proportionally to expected storage at such a horizon and faithfully transmit their wiring, a positive starting share of winners approaches one by geometric decay of every losing relative share. Copying alone never creates a missing cycle. With independent uniform endpoints, exactly $n!(n-1)!$ of the $n^{2n}$ labelled wirings win. This is a serious founding cost. No external phase or common pulse is used by the sites. Reproduction and the trial budget still impose an outside comparison.

For a control, allow one carrier state for two sites, each with a self loop. Either site can fill while the other stays empty. The carrier alone does not enforce agreement. The equal number of available states and sites and the single carrier are substantive restrictions. Sampling uniformly among available neighbours also changes the stationary law to degree weighting. At $L=6$ mean depth falls from $642/127$ to $193/42$, so the same margin argument fails.

## Checks

With Python 3.11 or newer run `python3 -B kit_walk.py`. At $K=2$ the script checks 4,051 directed multigraphs up to permutation of sites for $n=2,3,4$, retaining all carrier labels. It explores reachable count vectors from every start and weights each by its independently assignable tag strings. The winning counts are 1, 2 and 6 respectively. For three sites the winning mean is about 5.055 of 6 slots and the best competitor has about 3.433.

Run `lake env lean -j1 -DwarningAsError=true /path/to/KitWalk.lean` with Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Eight Lean statements cover the score inequalities, the finite tree sum, and the signed cut invariant given the per-move update. The wiring classification, identification of the reachable tree, finite-attempt estimate and selection argument are written proofs.
