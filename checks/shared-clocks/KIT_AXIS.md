# Can a shared clock be read from an undirected graph?

[Lean proofs](KitAxis.lean) · [Exact checks](kit_axis.py) · Earlier finite batches · [Local pulse records](KIT_SPOKE.md)

Suppose we are given possible configurations and which pairs are one reversible operation apart. No dates, event list, central oscillator or selected order of operations. **In the model below the distances between configurations recover a common axis of change, up to reversing it everywhere.** A finite neighbourhood suffices to split the moves at a state into the two directions.

A second result uses an additional physical model. Local transfers have different numbers of available output phases. One group can reverse another's drift when they link. Opposing groups can also bring the net drift to zero while the system keeps moving. The sign survives arbitrary bounded, strictly positive reciprocal changes in contact strength, including changes driven by the oscillators themselves.

In a five-site example, a connection that costs its owner more than 15 units privately adds more than 33 units of shared output. It spreads with two founders and loses with three. Even an initial phase relationship invisible to every four sites changes the break-even price slightly.

The axis is a property of an undirected graph. The drift uses a rule for sampling walks, and the competition uses a preparation and a rule for inheritance. These are separate results. The graph by itself cannot require a system to move, rule out immediate undo or decide which end is the future.

## What exists in a configuration?

Take a finite connected simple network $H$ on $n\ge2$ sites. Each link holds a single unit at one end. A site holding every incident unit can send them all to its neighbours. A site holding none can perform the exact inverse. Each such switch is one edge in an **undirected graph of configurations** $G$. We use the names plus and minus for the two operations when constructing it. They need not be supplied to the procedure reading the graph.

Site $i$ has a phase $z_i$ of unit modulus. A plus switch multiplies it by a fixed unit complex number $u_i$, and the inverse uses its conjugate. Initial phases and turn sizes can differ. These are phase increments per local interaction. There is no oscillation frequency per second in this description.

For the infinite graph first take one or more turns of infinite order. Any one suffices and none of the sites has a special control role. Choose any reference configuration and draw $i\to j$ when $j$ holds that unit there. Assume the reference arrows are acyclic. A convenient coordinate system for the component is

$$
x\in\mathbb Z^n,\qquad 0\le x_j-x_i\le1\quad(i\to j).
$$

Use $z_i=z_i^0 u_i^{x_i}$. At difference zero the unit is at $j$, at difference one it is at $i$. Changing a single coordinate by one in either direction is permitted exactly when the new vector fits these inequalities. The occupations determine every coordinate difference, so two vectors giving the same occupations differ by a common integer shift. The infinite-order turn distinguishes all such shifts. No site stores the integer $x_i$ as a separate timestamp. Exact discrimination of an irrational phase is an idealisation.

An initially directed cycle is a real obstruction. Each site on it has both an incoming and an outgoing link. None can be the first to switch. The other counts stay bounded by their distances to the frozen cycle. In contrast, on a tree **every** initial assignment works. On a ring of $n\ge3$ sites with independent fair end assignments, the probability of avoiding a frozen cycle is $1-2^{1-n}$.

### Distance determines the axis

For any two admissible vectors the graph distance is exactly

$$
d_G(x,y)=\sum_i |y_i-x_i|.
$$

Each move costs one, giving the lower bound. For $x\le y$ choose a site still below its target maximising $r_i-Nx_i$, where $r$ is a topological numbering of the reference and $N$ exceeds its range. If an edge blocks the increase, its other endpoint is also below target with strictly larger priority. Thus a move is possible until the target is reached. For arbitrary endpoints their coordinatewise maximum is feasible. Go up from each endpoint to this maximum and reverse the second walk. The lengths add to the lower bound. This proves that every admissible vector belongs to the component. The numbering is a witness for one shortest path, not a scheduling rule.

Set $W=\max_v\sum_i d_H(i,v)$. If $d_G(x,y)>W$, then **either every coordinate increased or every coordinate decreased**. Indeed $f_i=y_i-x_i$ changes by at most one along each link. If it takes both signs or vanishes anywhere it has a zero $v$, giving $|f_i|\le d_H(i,v)$, a contradiction.

Here is the recovery procedure on the unlabelled graph $G$.

1. From $x$ choose any $y$ on the sphere of radius $W+1$. Such vertices always exist because adding one everywhere is feasible and can be repeated.
2. Group the neighbours of $x$ according to whether they begin a shortest path to $y$. If all $f_i$ are positive, exactly the plus neighbours qualify. If negative, exactly the minus neighbours qualify. A shortest path from $x$ to $y$ stays in the ball, so the procedure only needs its induced graph. Either end produces the same unordered partition.
3. Name one group at one state. At an adjacent state the return edge must have the opposite name. Propagate by connectivity. Consistency follows from the coordinate proof. There are exactly two assignments consistent with these local partitions. If $H$ is unknown the partitions stabilise on sufficiently large spheres. Recognising a sufficient finite radius in advance needs a bound on $H$.

Integrating the resulting unit signs gives $\sum_i x_i$ up to sign and additive constant. A directed path from $x$ to $y$ exists exactly for coordinatewise order in the chosen direction. Independent switches can commute. The order need not be total. On any walk, including those which undo moves, net counts on two sites differ by at most their graph distance in $H$ when measured from the same start. Ordered records of every attempted move are unnecessary for the geometric result.

**Finite version.** If all turns have finite order with least common multiple $Q$, the measured graph identifies shifts by $Q\mathbf1$. A nonzero such shift has distance at least $nQ$. Thus balls of radius $r$ lift without extra identifications or edges for $2r+1<nQ$. The same local procedure works at $r=W+1$ under that condition. It gives orientation around a cycle of states. No single-valued unbounded integer count exists on the finite quotient. Likewise a finite strip of stock levels suffices at states more than $W+1$ from its boundary.

This construction uses familiar [scheduling by edge reversal](https://pesc.coppe.ufrj.br/uploadfile/es60903.pdf) and the height representation of [graph orientations](https://arxiv.org/abs/math/0209005). The question here concerns recovery from distances after forgetting the operation labels and admitting both moves. We make no priority claim.

## Which way does it run?

Add two local stacks of phase-labelled packets at each site. A plus move pops one packet from the first stack, with $q_i$ possible labels, and pushes a packet with any one of $p_i$ labels onto the second. A minus move reverses this exchange. Each packet carries one unit. On the full microstate graph each particular edge has a reverse. A forward request offers $p_i$ possible next states and a backward request $q_i$. The old top label is part of the state before the move. The step with the output alone does not choose a unique predecessor.

Weight each microscopic edge by a positive factor $g_e$ common to both directions, bounded between $g_-$ and $g_+$. Assume it depends on the local configuration, not the private stack labels. Sample a neighbour proportionally to its weight. This is an extra probability law. Equivalently a local competition of exponential waiting times gives this order of jumps. No site has to see a master tick. We analyse jumps rather than elapsed seconds.

Away from stack endpoints the projected transition probabilities are the following weights divided by the outgoing sum $Z(x)$,

$$
w(x,x+e_i)=p_i g_e,\qquad w(x+e_i,x)=q_i g_e .
$$

The construction with finite stacks applies exactly up to the first boundary hit. Use the unbounded graph as the limit when the stocks grow at a fixed starting layout. The typical observation window must be distinguished from equilibrium on a closed finite system. Under the stationary weighted measure on the full finite graph there is no net current. Preparation in an interior layer, rather than equilibrium over the stack lengths, supplies the resource. Multiplicities are phase-space counts. Identifying them with heat or usable energy would need a reservoir model.

Write

$$
R=\prod_i(p_i/q_i),\quad m(x)=\prod_i(p_i/q_i)^{x_i},\quad
\pi(x)=m(x)Z(x),\qquad Tx=x+\mathbf1.
$$

The reversible measure $\pi$ need not be normalisable. Each undirected edge has conductance $c_e=m(x)p_i g_e=m(x+e_i)q_i g_e$ with $x$ its lower endpoint. The weight $m$ counts the dependence of the number of stack labelings on the layer, and $m(Tx)=Rm(x)$. This relation does not require $Z(Tx)=Z(x)$.

* If $R>1$, for some $v,c,C>0$ the probability that **any** site's net count after $k$ jumps is at most $vk$ is bounded by $Ce^{-ck}$. In particular all sites eventually advance at least linearly almost surely. They can reverse on individual moves. No limit of the speed is claimed.
* If $R<1$, the same result holds with negative counts, by using $T^{-1}$.
* If $R=1$, the unbounded chain is recurrent. It returns to its initial state infinitely often almost surely. There is no sustained directional advance.

These statements hold at fixed finite network size, with constants that can deteriorate with size or weak coupling. The common *rate lower bound* is for net counts. Producing an irreversible tick on each new record high would need a register.

### Why irregular phases do not change the sign

Here is the comparison proof for $R>1$. Let $r=1/\sqrt R$ and use a finitely supported real function $f$. With $M=\sum m(x)f(x)^2$, reindexing gives $\sum m(x)f(Tx)^2=r^2 M$. Hence

$$
D=\sum_x m(x)(f(x)-f(Tx))^2\ge(1-r)^2M.
$$

For each $x$ take one length-$n$ increasing path to $Tx$. Each edge is used by at most $2^n$ such paths since the lower endpoint differs from the start by a zero-one vector. On the path $m(x)\le c_e\prod_i\max(1,q_i/p_i)/g_-$. Cauchy–Schwarz along each path gives

$$
D\le K\sum_{e=\{x,y\}}c_e(f(x)-f(y))^2,\qquad
K=n2^n\prod_i\max(1,q_i/p_i)/g_- .
$$

Put $B=g_+\sum_i(p_i+q_i)$. Then $\|f\|_\pi^2\le BM$. The edge sum counts each edge once and equals $\langle f,(I-P)f\rangle_\pi$ for the transition operator $P$. Thus $\langle f,Pf\rangle_\pi\le(1-\epsilon)\|f\|_\pi^2$ for $\epsilon=\min(1/2,(1-r)^2/(BK))$.

The negative end of the spectrum matters since the graph is bipartite. Entrywise nonnegativity gives $|\langle f,Pf\rangle_\pi|\le\langle |f|,P|f|\rangle_\pi$. Apply the upper bound to $|f|$ and polarise using the sum and difference of two unit vectors. This bounds the operator norm by $1-\epsilon$, without assuming a positive spectrum or a normalised stationary probability. It suffices to iterate on finite supports. Testing on normalised point indicators yields

$$
P^k(x,y)\le(1-\epsilon)^k\sqrt{\pi(y)/\pi(x)} .
$$

At each integer level $l=y_i-x_i$, the other coordinates differ from that displacement by at most the diameter. There are uniformly finitely many states per level, and $\pi(y)/\pi(x)\le C_0 R^l$ since $Z$ is bounded above and away from zero. Sum the geometric series over $l\le vk$. Any $0<v<-2\log(1-\epsilon)/\log R$ works. A union bound and summability give the result. The argument applies to the unbounded chain. It does not assert a spectral gap of this kind for the finite closed chain.

At $R=1$ the conductances are bounded above and below since each layer has finitely many shapes and $m$ is unchanged by translation. Cuts between successive levels of one coordinate have bounded total conductance. Pair the cuts on opposite sides to separate the root from infinity. Infinitely many disjoint such cutsets give recurrence by the [Nash–Williams criterion](https://www.stat.berkeley.edu/~aldous/206-SNET/Papers/lyons_peres.pdf). For background on probabilistic currents see [Seifert's review](https://terpconnect.umd.edu/~cjarzyns/CHEM-CHPH-PHYS_703_Spr_20/resources/Rep%20Prog%20Phys%202012%20Seifert.pdf).

### A bridge joins the two clocks

Connect two acyclic components by one link, keeping the local packet alphabets. Either initial holder works. The link cannot make a directed cycle. The new product is $R_A R_B$. If $R_A>1>R_B$ the first group reverses the second when $R_A R_B>1$, both lose persistent drift at equality, and the second reverses the first below it. No site has to know which regime it is in.

With independent fair choices of local ratios $b$ or $1/b$ for $b>1$, either direction is equally likely. At odd size there is always a winning direction, and at even size the tie probability is $\binom n{n/2}2^{-n}$. This assumes a common way of connecting ports. The aggregate bias determines which way the prepared system typically moves along the available axis.

A shared count need not freeze the internal phases. At fixed occupation pattern the phases still have $n$ freely variable initial angles. If the turn angles in turns together with 1 are rationally independent, common shifts yield a dense orbit on that phase torus by the usual irrational rotation theorem. In the advancing regime a fixed site's net count passes through every large integer. The other counts differ from it by bounded integers. Hence the closure of observed phase vectors along the walk, together with finitely many translates, covers the torus. The closure must have nonempty interior since finitely many closed sets with empty interior cannot cover it. This is a statement about the closure across visits. It does not create new independent inputs or assert that all initial angles can be reconstructed from a given pulse record.

## When does it pay to connect two groups?

Here is a finite contest. The initial paths are $A=(0,1)$ and $B=(2,3,4)$ with arrows towards higher indices. A builder installs $1\to2$ at cost $c$ from a reserve. A nonbuilder keeps that reserve. Start at $x=0$ with $M$ packets on each side of each site. Stop each connected component at its first $|x_i|=M$. Linking changes the stopping rule as well as the routes available. Harvest only the surplus above the original right-hand stock, $\sum_i\max(x_i,0)$, separately for A and B. Depleted buffers yield nothing and the unused stocks remain. This values particular packets in particular places. It assumes that these receipts are useful for reproduction, without paying for synchrony.

Take $p=(4,4,1,1,1)$ and $q=(1,1,2,2,2)$. The two separate ratios are $16$ and $1/8$. The connected ratio is $2$. For contacts at site $i$, evaluate the following factor at the lower endpoint $\ell$ of the edge, including when undoing a move,

$$
h_i=(s_i+t_i\ell_i)\bmod 4,\qquad
g_e=\gamma_i\left(2+\sum_{j\sim i}\left[1+\cos\left(\frac\pi2(h_i-h_j)\right)\right]\right).
$$

Here $s=(0,3,1,2,3)$, $t=(1,2,3,1,2)$ and $\gamma=(2,3,1,4,2)$. Each bracket is half the squared magnitude of the sum of two unit phasors. These are quarter turns. The finite packet inventories distinguish counts in this experiment. The infinite-order assumption used to read the axis from phases alone is unnecessary here.

For each expected receipt and the probability of reaching the positive endpoint, solve $\sum_y w(x,y)(F(x)-F(y))=0$ at interior states with the stated boundary values. A path to a boundary exists from each interior point by successive increases. Finiteness and positive transition probabilities give almost sure exit and uniqueness. Sparse elimination uses rational arithmetic and the program substitutes the answers into every original row.

At $M=c=12$ the results are as follows, rounded. The separate A receipt is slightly below 23 and the separate B receipt is strictly positive.

| Component | Interior states | Probability of positive exit | Expected A | Expected B |
|---|---:|---:|---:|---:|
| A | 45 | $1-1.12\times10^{-14}$ | 23.00000000 | — |
| B | 88 | $1.48\times10^{-10}$ | — | <0.00000001 |
| Connected | 336 | 0.99919314 | 19.95048133 | 33.23442161 |

Let $a=A_1-A_0-c$ be the private change and $b=B_1-B_0$ the shared change. Subscripts 1 and 0 indicate linked and separate. We get $a\simeq-15.04951867$ and $b\simeq33.23442161$.

Each group has $f$ founders independently drawn from a large population with builder fraction $z$. Each brings its own pair of paths. A receipts and unspent reserves stay private, B receipts are divided equally within a group. Types copy faithfully in proportion to the resulting resources in the population expectation model. With builder fraction $X$ in the group, a founder of type $I\in\{0,1\}$ has expected output $A_0+c+B_0+aI+bX$. Thus

$$
\bar w\,\Delta z=(a+b)\operatorname{Var}(X)+a\,\mathbb E[X(1-X)]
=z(1-z)(a+b/f).
$$

The first term compares groups and the second compares founders within groups. We used $\operatorname{Var}(X)=z(1-z)/f$. This separates the cost to a builder within a mixed group from the return to the lineage across groups.

* At two founders the margin is $+1.56769213$. At three it is $-3.97137814$. The signs therefore hold throughout $0<z<1$.
* With **all contact factors set to one**, the margins are $+1.77485519$ and $-3.78131447$. Phase sensitivity changes the size of the advantage. The basic reversal with group size survives without it.

The link, the choice to build, the budget, the boundaries, the pooling rule and faithful reproduction are inputs. The calculation supplies the receipts and the selection signs. It does not show how a population first develops those choices or copies its wiring.

## Can a five-site relationship change the decision?

Add a bit to each starting quarter turn modulo four. Draw uniformly from the 16 even-parity strings in one population and the 16 odd strings in another. Flipping any omitted bit pairs the two ensembles while leaving every retained site unchanged. All four-site and smaller starting distributions agree. At fixed coordinates the unnormalised factor for any single contact sees at most three sites and also has the same distribution. The normalising sum across contacts and the subsequent paths can depend on more. We make no claim that the entire event histories agree.

At two founders the break-even price is $c_*=\mathbb E[A_1-A_0]+\mathbb E[B_1-B_0]/2$. The separate terms match exactly. The program solves all 32 linked cases and the four A and eight B cases at each stock size.

| Stock per side | Equations per output over all cases | Even price | Odd price |
|---:|---:|---:|---:|
| 6 | 5,012 | 4.1335403226 | 4.1339512792 |
| 12 | 11,636 | 13.6453491267 | 13.6456522578 |

At 12 the difference is strictly between 303 and 304 millionths of a unit. With a reserve and price of 13.6455, the bridge spreads only under odd parity. **We chose this price after computing the interval.** Both populations favour the bridge at the original price 12. The effect is small. In particular the five-site relationship does not explain the whole benefit of joining.

Odd minus even positive-exit probability is between $-636$ and $-635$ billionths at stock 6 and between 11 and 12 billionths at stock 12. The price difference is positive for both. A preference based on which end is reached can therefore differ from a preference based on how much is retained.

## Verification and limits

The graph check exhausts the 55,894 connected labelled simple link layouts with one direction per present link on two through five sites. For the 26,896 acyclic layouts it searches to radius $W+1$ and checks distance and shortest first moves. For the other 28,998 it checks the finite component containing the frozen cycle. Across the searches it visits 882,146 states, counting each layout separately.

The 23 Lean results include the distance construction, the direction test given a width bound, scalar inequalities used for drift, parity pairing, founder algebra and sign comparisons. The derivation of the width bound from the substrate, recovery from unlabelled balls, random walk estimates, phase closure and interpretation of the finite experiment are analytical arguments. The rational solutions and enumeration are Python checks. Lean does not certify the Python output or the full physical model.

Run the following from this directory for the exact finite checks. For Lean use the project environment with Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and pass the file by path if needed.

```sh
python3 -B kit_axis.py
lake env lean -j1 -DwarningAsError=true KitAxis.lean
```
