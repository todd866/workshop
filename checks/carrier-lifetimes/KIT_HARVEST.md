# Can a change in group lifetime reverse the direction of selection three times?

[Lean steps](KitHarvest.lean) · [Independent stopping check](kit_harvest_race.py) · [Transition checks](kit_harvest.py) · [Contact rules](KIT_TRAP.md) · [Equilibrium selection](KIT_TAG.md)

Give each site space for two packets. An ordinary site can store each packet in one way. A specialist can store it in two ways and pays a maintenance fee. A second label helps a site take a forward step. It also makes it harder to dismantle a small loop to recruit more sites.

**In one 48-site model, the favoured type switches at least three times as mean lifetime increases.** Each group stops independently. The sites never read the lifetime or a common tick. Only the storage at stopping pays. The experiment changes one parameter, holding the interactions, fee and assortment fixed.

| Mean opportunities before stopping | Ordinary group, packets per site | Specialist group, packets per site | Specialist return minus ordinary, outward bounds | Favoured type |
|---:|---:|---:|---:|---|
| 1 | 0.009936 | 0.019525 | [−0.08051, −0.04050] | Ordinary |
| 48 | 0.261527 | 0.361493 | [0.00896, 0.04897] | Specialist |
| 110,592 | 1.361495 | 1.404969 | [−0.04697, −0.00696] | Ordinary |
| 254,803,968 | 1.458917 | 1.573003 | [0.02294, 0.06295] | Specialist |

The two middle columns describe homogeneous groups. The intervals include the worst possible contribution of **all mixed groups**, at every initial frequency of the two types. In this example specialist groups store more at all four lifetimes. The size of that advantage determines whether they cover their cost.

## What competes

Use the empty-start reciprocal carrier model of [KitTag](KIT_TAG.md) with capacity two. A carrier follows an existing outlet or binds a free inlet, transferring a packet at the source. A reverse move pops the last packet and frees the contact when its stack empties. An ordinary source has one available label per forward destination and a specialist has two. Each labelled move has probability $1/B$ per opportunity, $B=2n+2$. At empty storage the carrier may diffuse as in KitTag. The balance is holding. A uniform starting site makes the homogeneous expectations symmetric.

With probability $r$ all sites inherit a single parental type, otherwise they inherit independently. In either case the marginal specialist probability is $p$. Return is one plus the site's stored packets minus fee $f$ for a specialist. Write $S,O$ for expected packets per site in the two homogeneous groups and $M(p)$ for the difference in focal means between types in the independently sampled groups. Then
$$
D(p)=r(S-O)+(1-r)M(p)-f,\qquad -2\le M(p)\le2.
$$
At $0<p<1$, weighting offspring by these positive returns increases specialist frequency exactly when $D(p)>0$. This compares expected offspring per group trial. The model prescribes reproduction, assortment and reset to empty. It does not derive a rate of population growth per second.

## An independent stopping reaction

For the table use $r=99/100$, $f=7/100$. At each opportunity stop with probability $1/(1+H)$ before attempting another move. The number of attempts has mean $H$. Equivalently, let packet edges have unit rate, use the specified empty diffusion rates and allow an independent stopping reaction of rate $B/H$. Uniformization at rate $B$ for the non-stopping chain gives the same law. This supplies a relative rate, with no synchronized harvest.

For a homogeneous type with $q$ labels, write $(m,i)$ for $m$ visited sites and height $i$ above their open path. Storage per site is $u=(m-1+i)/n$, $1\le m\le n$, $0\le i\le m+1$. At height zero the fresh extension rate is $q(n-m)$ and the backward rate is one if $m>1$. On each vertical branch the upward rate is $q$ below its top and downward rate one above zero. These rates follow from counting available moves, including self closure. The shape process forgets tag values and the identities of sites. Empty diffusion leaves its state unchanged.

Let $P$ be its one-attempt matrix and $y$ the expected storage at stopping. First-step conditioning gives
$$
(1+H)y-HPy=u.
$$
The largest absolute component of any solution error is bounded by the largest absolute residual, since $P$ averages its neighbours. This also gives uniqueness. The code eliminates leaves of the shape tree using rational arithmetic, rounds during back substitution, and independently reconstructs every row to bound that residual with integers. A branch of length $m+1$ contributes $m+2$ states including its base. At $n=48$ there are 1,272 rows per solve. For the four means in order, the gaps $S-O$ are respectively below .030, above .099, below .045 and above .113. These conservative inequalities alone separate $D$ from zero by more than .005 for every $p$. For each composition the full finite stopped walk also has an invertible matrix of the same form, so $D$ is continuous in $H>0$ at fixed $p$. Each adjacent pair brackets a sign change. Their locations can depend on $p$. No exact count of zeros is asserted.

## Why a finite lifetime can favour ordinary sites even when labels are free

Here is a separate large-group result with $r=15/16$ and harvest after $t=n^5$ attempts. For every $n\ge4096$:

* With constant packet rates and $0\le f\le1/4$, $D<-1/64$ at harvest but $D>9/100$ at equilibrium.
* With the private phase gates below and $f=1/4$, $D<-1/10$ at harvest and $D>9/100$ at equilibrium.

The ordinary population also forms a spanning count with probability tending to $1/e$ at harvest, while the all-specialist probability tends to zero. At equilibrium the all-specialist value tends to $e^{-1/4}$. This connects the selection reversal to which populations can share a count. Agreement never enters the payoff. The result compares homogeneous groups forming most of the population, without identifying mixed groups' loop probabilities.

For the gated version each site has the same ring size $3\le b\le\sqrt n$ and the same gate function valued in $[3/4,1]$. Phases can differ. Use both independent rotations and packet-linked phase changes with reciprocal gates exactly as in [KitTrap](KIT_TRAP.md#private-variation). The common rule preserves permutation symmetry. Distinct fixed gate functions per site would require another mixing argument.

### The specialist trap bound

Let $Z$ count sites in the current path or loop, including the initial site when empty. At length $m<n$ there are $d=n-m$ fresh inlets and one closing choice. Once closed, the probability of reaching the top before reopening is at least $c=1/2$ for constant rates and $c=1/3$ for gated rates. Indeed, the odds of an upward versus downward move are at least $2$ and $3/2$ respectively, so $(1-c)^i$ is a supermartingale up to hitting zero or the top. The finite interval is exited almost surely. Starting one below the top, reopening before revisiting the top costs probability at most $(1-c)^m$.

Any advance must use a forward choice at this length. Retreats cannot skip the length. Even allowing retries after failed closures, the conditional probability $x$ of advancing before saturation is at most $d/(d+c)$ by $(d+1)x\le d+(1-c)x$ for the supremum over starting configurations. For a cutoff $a<n$ and $a<j\le n$, reaching $j$ requires bypassing saturation at all lengths $a$ through $j-1$, or reopening after at least one such saturation. Union bounding the departures from saturated loops gives
$$
\Pr(Z\ge j)\le F(n-j)+\delta,\quad
F(k)=\prod_{d=k+1}^{n-a}\frac{d}{d+c},\quad \delta=t(1-c)^a.
$$
Set $D_0=n-a$. Since $(k+1)F(k+1)-kF(k)=(1+c)F(k)$ and $F(D_0)=1$, summing gives
$$
\mathbb E Z\le a+\frac{n-a}{1+c}+n\delta,\qquad S\le2\mathbb E Z/n.
$$
Take $a=7\lceil\log_2 n\rceil$ for constant rates and twice that for gated rates. Then $\delta\le n^{-2}$ and $\lceil\log_2 n\rceil\le n/300$ for $n\ge4096$ (bound the ceiling by $1+\log_2 n$). Hence $S\le4/3+1/64$ or $S\le3/2+1/40$ respectively. With $j=n$, $F(0)$ tends to zero by divergence of the harmonic sum.

### Ordinary storage at harvest

Here the packet rate is one per edge before gating. Ignore phases first. At stationarity shape $(m,i)$ has weight $W_m=n!/(n-m)!$, since every ordered path is equally weighted. Write $A$ for the sum of these weights over shapes. Join each shape to $(n,0)$ by descending then extending. These paths have length at most $n+1$. A vertical edge carries at most $(n+2)W_m$ unnormalised mass. The edge from $(m,0)$ to $(m+1,0)$ carries at most $3(n+2)W_m$ since $W_{m-j}/W_m\le1/j!$. Every used edge has stationary conductance at least $W_m/(AB)$. Bounding variance by squared differences to the root, applying Cauchy–Schwarz along each path, and summing by edge gives a variance bound of $3(n+1)(n+2)B$ times the Dirichlet form. Here the form counts each undirected edge once with its stationary conductance.

With phases, consider only functions invariant under simultaneous relabelling of sites, including storage per site and the spanning indicator. This subspace is preserved by the transition matrix. Conditional on the labelled packet state, phases are uniform independent rings, by reciprocal moves and unrestricted private rotations. The phase mean of an invariant function depends only on shape. Averaging the squared differences on a packet edge controls at least $3/4$ of the squared difference of those means by Jensen, since phase translation is a bijection. The preceding shape bound therefore costs at most $4(n+1)(n+2)B$ times the packet part of the form. Conditional phase variance is at most $4nBb^2$ times the rotation part by the product variance inequality and paths of length at most $b$ on each ring with per-direction probability $1/(4nB)$. Both constants are at most $10n^3$. This proves a spectral gap of at least $1/(10n^3)$ **on the invariant subspace**. No rapid mixing of labelled visit orders is needed.

The ordinary walk holds with probability at least half, even counting private rotations and empty diffusion. Its eigenvalues are nonnegative. The uniform state count is at most $3(n+2)n!n^{n/2}$, also valid without phases. Thus for either observable bounded between zero and two, the departure of its mean from stationarity from any start is at most
$$
2\sqrt{3(n+2)n!n^{n/2}}\,\exp(-n^2/10)<1/n.
$$
Indeed the centred $L^2$ norm contracts by the displayed exponential and point evaluation costs at most the square root of the state count. Use $n!\le n^n$, $3(n+2)\le n^2$ and $\log n\le n/16$ in this range.

### Equilibrium and selection

For either homogeneous type the mass of a word of length $m$ is proportional to $\sum_{j=m-1}^{2m}q^j$, increasing with $m$. The missing-site weights therefore satisfy $(k+1)w_{k+1}\le w_k$, giving mean omissions at most one. Conditional on $m$, ordinary total storage averages $(3m-1)/2$. The specialist deficit from $2m$ has truncated geometric weights $2^{-i}$ and mean at most one. Consequently
$$
3/2-2/n\le O_{\rm eq}\le3/2,\quad S_{\rm eq}\ge2-3/n,\quad O_{n^5}\ge3/2-3/n.
$$
The spanning limit for ordinary groups follows by the same observable bound and the [stationary word count](KIT_TRAP.md#counting-without-a-time-limit). Inserting the packet bounds and $|M|\le2$ into the selection equation gives the two large-group comparisons. For a smaller independent control, at $n=20$, $t=8000$, $r=15/16$ and $f=1/4$, interval propagation gives $D<-0.028$ while the equilibrium calculation gives $D>0.11$.

## Scope and reproduction

The starting conditions, a single carrier, free access to vacant inlets, finite packet supplies and the sampling and inheritance laws are supplied. Packet moves admit reverses. Preparing new empty stores for reproduction is external. These results concern selection under a specified lifetime law. They establish neither a thermodynamic cost per label nor the origin of physical time. The two-label mechanism is a choice of state multiplicity, without any assumption that a site predicts its environment.

Use Python 3.11 or later from this directory with [kit_trap.py](kit_trap.py) present. Run `python3 -B kit_harvest.py` and `python3 -B kit_harvest_race.py`. The first compares the shape law against 16,880 reachable raw states for sizes two through four, checks stationary bounds through 64, and encloses finite-horizon means by rounding probability masses downward and charging for all missing mass. The second checks four independent stopping scales and a damaged-certificate control for each.

Use Lean 4.36.0 with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and run `lake env lean -j1 -DwarningAsError=true /path/to/KitHarvest.lean`. The 18 Lean statements cover algebraic steps including the survival sum, stationary deficit, variance constants, residual implication and adversarial selection margins. The Markov reduction, stopping and spectral arguments are written proofs. The rational certificates run in Python, outside Lean.
