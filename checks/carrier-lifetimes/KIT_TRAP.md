# Can a shared clock be common at equilibrium and almost impossible to start?

[Lean steps](KitTrap.lean) · [Exact checks](kit_trap.py) · [Fixed wiring](../carrier-walk/README.md) · [Who pays for the extra label?](KIT_TAG.md)

A site can make a contact while working, lose it on a reverse move and later choose a different partner. Give each site two storage slots. If packets have just one possible label, the limiting equilibrium probability that one loop links everyone is $e^{-1}$. Give each packet two possible labels and that probability rises to $e^{-1/4}$.

**The order reverses when we ask how quickly the first complete loop forms.** With constant edge weights, one label gives polynomial expected waiting. With two, a complete loop is unlikely to form within *any* polynomial number of attempts as population grows. The very feature that keeps a large loop together also protects its smaller competitors.

## Local rules

There are $n\ge2$ sites, initially unconnected, and one mobile carrier starting at any one of them. Each site has one inlet and one outlet, an empty stack of capacity $K\ge2$ and $K$ input packets. A contact occupies one outlet and one inlet. Self contacts are permitted.

* At the carrier, if the local stack has space, transfer a packet to it with one of $q$ possible labels. If the outlet is unbound choose any vacant inlet and bind it. The carrier follows the outlet.
* The carrier may instead retreat along the contact entering its site, returning the source's top packet to input and releasing that contact if the source stack becomes empty.

All moves, including release, have reverse edges. Select at most one move per attempt, giving each enabled labelled edge probability $1/B$, $B=2n+2$, for $q=1,2$, holding otherwise. Empty input and distinct output tags have equal energy here. The additional state multiplicity and preparation matter. An attempt counts a sampling opportunity external to the sites. Equivalently assign each edge unit continuous-time rate and use uniformization. Sites consult no step number. The model still supplies access to all vacant inlets, a single conserved carrier and the rule for binding it.

### Private variation

Optionally give site $i$ phase $p_i$ on a ring of $b_i\ge3$ states. Allow either private rotation by one step, each with probability $1/(4nB)$. A forward packet move also advances the source phase and has probability $g_i(p_i)/B$ for **each** available target and tag, with $3/4\le g_i\le1$. A retreat undoes that phase step and uses the same weight evaluated at the restored phase. For instance take $g_i(p)=3/4+p/(4(b_i-1))$. Holding fills the remainder. The angular step sizes can differ. These are reversible random phase walks, with no persistent free angular velocity assumed.

Private rotations give every visible configuration exactly $\prod_i b_i$ phase assignments even when the entire loop is present. They are dynamically relevant. At an unsaturated source the probabilities of specific outgoing edges depend on its phase. This is an extensive finite set of independent choices. It supplies no continuum dimension theorem.

## Why a clock appears

From an empty start the positive contacts form either a simple path from the starting site to the carrier, or a cycle containing the starting site. Induct on moves. A path can extend to a fresh site or close at its start, the only visited site with an available inlet. A closed loop has no free outlet on the route. The carrier has at most one predecessor. Backtracking undoes the last surviving edge of the walk, including when a closure comes apart. Private phase moves preserve this description.

On an open path each traversed edge stores one packet. On a closed loop of length $m$, total storage $j$ ranges from $m$ to $Km$. In visit order the stacks contain $\lfloor j/m\rfloor$ each with one extra on the first $j\bmod m$ sites. The next carrier position is specified by that remainder. This invariant holds on pushes and pops, and every such word and tag assignment is reachable by pushes. Thus **any two active counts differ by at most one**. Differences of signed changes between two arbitrary snapshots of the same intact loop are bounded by two. At closure all members start equal.

Each site can read its own stack. Recruitment, order and loop length are outcomes. Neither a common absolute phase nor a monotone arrow follows. A full stack halts further forward travel until a retreat. Every site follows the same rules, including the site where the carrier starts. Every configuration can return to the empty start. The finite symmetric chain is irreducible on this component and has uniform stationary measure, zero net current and eventual return with probability one.

## Counting without a time limit

Fix the starting site. There are $W_m=(n-1)!/(n-m)!$ ordered words visiting $m$ distinct sites. For a given word the open path contributes $q^{m-1}$ states. Closed loops contribute $\sum_{j=m}^{Km}q^j$. Private phases cancel. Thus the stationary probability of spanning closure is

$$
\pi_n=\frac{W_n\sum_{j=n}^{Kn}q^j}
{\sum_{m=1}^n W_m\sum_{j=m-1}^{Km}q^j}.
$$

For fixed $K$ and $q=2$, divide by $(n-1)!\,2^{Kn+1}$. At $m=n-d$ the denominator summand tends to $2^{-Kd}/d!$ and is bounded by it. The numerator tends to one. For $q=1$, divide by $(n-1)!(K-1)n$ instead. The summands tend to $1/d!$ and are bounded by $3/d!$. Hence $\pi_n\to\exp(-q^{-K})$ in both cases. The omitted site count, treating a path as its number of visited sites, converges to Poisson with mean $q^{-K}$. Open paths have vanishing share. At $K=2$ this gives the two probabilities above. The $1/e$ comes specifically from counting the possible missing vertices.

## Waiting for the first complete loop

For the homogeneous chain, use edge-rate units (expected attempts divided by $B$). Let $w_m$ be the mean delay from an open path visiting $m$ sites to first visiting one more, or to closing when $m=n$. A side excursion closes a smaller loop. It starts one level above the open path and its top is $h_m=(K-1)m+1$ levels above it. The mean time to return from level one is $L_m=\sum_{i=0}^{h_m-1}q^i$. Indeed the expected time for one downward level is one at the top and otherwise satisfies $D_i=1+qD_{i+1}$.

At the open path a retreat costs recovery time $w_{m-1}$, a closure costs $L_m$, and $q(n-m)$ edges extend the path. First-step conditioning gives

$$
w_0=0,\quad w_m=\frac{1+w_{m-1}+qL_m}{q(n-m)}\ (m<n),\qquad
w_n=\frac{1+w_{n-1}}q.
$$

The mean first closure takes $B\sum_{m=1}^n w_m$ attempts. With one label it is at most $B n(n+1)((K-1)n+2)/2$. With two, $w_{n-1}\ge 2^{(K-1)(n-1)+1}-1$.

| Sites, capacity two | One label, mean attempts | Two labels, mean attempts |
|---:|---:|---:|
| 4 | 195 | 319.90 |
| 8 | 764 | 9,738 |
| 16 | 3,125 | 4,725,128 |
| 32 | 13,269 | ≈601 billion |

### A tail bound with changing private phases

Long means alone could reflect rare bad luck. For two labels, let $\tau$ be first spanning closure. For any integer $1\le a<n$ and $t\ge0$ attempts,

$$
\Pr(\tau\le t)\le(n-a+1)^{-1/3}+t(2/3)^{(K-1)a}.
$$

Inside a closed branch the forward to backward odds before saturation are at least $3/2$, even conditional on phases. Thus $(2/3)^i$ is a supermartingale until level zero or $h_m$, where $i$ is height above the path. Uniformly positive transition probabilities on this finite interval ensure absorption. Starting at one, the chance of hitting the top before returning is at least $1/3$. From one below the top the chance of returning to zero before revisiting the top is at most $(2/3)^{h_m-1}$.

At an open path visiting $m$ sites, put $d=n-m$. Given a forward move, each of the $d$ fresh destinations and the closing destination has equal weight. Ignore retreats by waiting for the next forward move at this length. A retreat cannot bypass this length. Even allowing renewed trials after every failed closure, the supremum chance $x$ of advancing before saturating this length satisfies $(d+1)x\le d+(2/3)x$. Multiply the bounds through lengths $a$ to $n-1$ using conditional probabilities. The cube of each factor $d/(d+1/3)$ is at most $d/(d+1)$, giving the first term. If any such top was reached, success requires a departure from a top followed by return to zero before a revisit. Union-bound over at most $t$ departures to get the second term. Taking $a=\lceil n/2\rceil$ proves the claim for every polynomial horizon. For one label and constant rates, Markov's inequality gives success tending to one by $n^5$ attempts at fixed $K$.

## Checks and limits

Run `python3 -B kit_trap.py` with Python 3.11 or later. It constructs movements without testing for a loop. It checks every reverse edge and weight, row budget, shape, count profile and stationary multiplicity on 62,563 constant-rate states and 20,160 states with private periods 3, 4 and 5. It also checks the hitting-time equation on every non-target constant-rate state. The large rows use exact recurrences rather than simulated waits.

Run `lake env lean -j1 -DwarningAsError=true /path/to/KitTrap.lean` in Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Fourteen Lean statements check count and multiplicity identities, the local supermartingale inequality, escape and product bounds, and waiting-time algebra. Graph induction, stochastic arguments and limits are written proofs. The carrier assumption excludes independent parallel carrier populations. This model demonstrates local selection of contacts through reversible residence, before adding any reproduction rule.
