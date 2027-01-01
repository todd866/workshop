# When does it pay to send two clock builders together?

[Rotors](CLOCK_RAY_SLIP.md) · [Earlier settlement model](CLOCK_RAY_NEST.md) · [Lean](RayFare.lean) · [Checks](clock_ray_fare.py) · [Index](README.md)

What if the parent can choose whether to send its copies together? A traveller can skip the cost of building a clock, arrive alone and benefit from a neighbour's link. That strategy breaks the collective result when solo and joint travel cost the same per copy.

**Sharing a fixed launch cost changes the outcome.** In the deterministic model below, a parent that builds the cheapest locking link and always sends two of its own copies together spreads from any positive share against any finite set of competing link strengths and travel policies exactly in the following range for a guarantee across all such menus:

$$r=\frac{\text{joint cost per copy}}{\text{solo cost per copy}}\ \le\ \frac{171}{215}\ \simeq\ 0.79535.$$

Beyond this threshold a solo nonbuilder can invade. The threshold is determined by what an opportunist can collect beside a builder. It is more demanding than simply being cheaper per copy.

| One founder in a habitat of 128 sites | Joint cost per copy is 75% of solo | Equal costs per copy |
|---|---:|---:|
| Paired builder entering solo nonbuilders | 8.50141–8.50142% | Below 0.00001% |
| Solo nonbuilder entering paired builders | Below 0.00026% | 19.73610–19.73611% |

Entries give the probability of eventual takeover. “Paired” refers to how the founder sends offspring. It starts as **one** individual. The finite calculation allows chance extinction. The deterministic result concerns population fractions.

## What can be inherited

Each type carries a link strength $0\le x\le2$ and a fraction $0\le s\le1$ of its usable power for sending single copies. The rest funds double launches. A double launch carries **two copies of one parent**. In [the earlier model](CLOCK_RAY_NEST.md) the two parent labels were drawn independently from a local pool and everybody used the same travel budget split. Here each parent pays for its own departures. Both changes matter. No parent compares its type with a neighbour.

Making one copy costs one unit. Launching costs $h\ge0$ regardless of load. A two-copy launch also pays a tether charge $j\ge0$. Thus the solo price is $1+h$ and the double price is $2+h+j$. The threshold is equivalent to $127h\ge88+215j$. For example $h=3,j=1$ gives $r=3/4$. One double launch costs six units and two solo launches cost eight. The extra charge for travelling together is real. The ability to share a launch is supplied.

Use units of time in which one unit of power buys one copy via double launches. An individual with power $b$ funds solo arrivals at rate $rsb$ and double arrivals at rate $(1-s)b/2$. A solo arrival replaces one uniformly chosen site. Two copies replace one uniformly chosen two-site patch. Self-targets are allowed. Replacement is asynchronous. These are continuous rates with no global birth round. We assume faithful copying, buffering, and conversion of steady power to event rates. A mixed strategy allocates power, not a fraction of the number of departures.

## What a partner can extract

Use unit supply and link charge $x/10$ from the [slipping rotor model](CLOCK_RAY_SLIP.md). Write

$$d(x)=1-\sqrt{\max(0,1-x^2)},\qquad
F(x)=8/9-(7/18)d(x)-x/10,\qquad S(x)=24/25+(27/50)d(x).$$

The fast role sets the link strength for both sites. The slow role accepts it. Average the two assignments equally, as in the previous model. A parent of type $i$ next to $j$ then receives $(F(x_i)+S(x_j))/2$. The link's maintenance charge is already deducted. The role averaging and long-run rotor outputs are model inputs. We do not evolve the rotor through the birth transient.

Define the power next to a copy of oneself and the loss imposed on a neighbour relative to a locking partner by

$$W_i=208/225+(17/225)d(x_i)-x_i/20,\qquad
g_i=(27/100)(1-d(x_i)).$$

The actual receipt is $W_i+g_i-g_j$. Since $0\le d(x)\le\min(x,1)$,

* $W_i\le C=19/20$, with equality only at $x_i=1$.
* $W_i+g_i\le U=43/36$, with equality only at $x_i=0$.
* All receipts are positive and $0\le g_i\le27/100<C$.

Consequently the most productive pure patch and the most successful individual next to a builder use opposite strengths. Their ratio $C/U$ is the critical price ratio. The strength $x=1$ is marginal locking at the unit supply. There is no margin against changing loads.

## A quantity that rises even when builder numbers fall

Call $(x,s)=(1,0)$ the focal type. Merge identical policies. Write $p$ for its share of sites and $y_i$ for each rival share. Let $m_i$ be half the fraction of patches containing a focal individual and rival $i$. Normalise all power totals by the number of sites. Focal power is $A=Cp-H$ where $H=\sum_i g_i m_i$. Write $B_i$ for rival $i$'s power. Summing both sides of every exchange gives

$$A+\sum_i B_i=Cp+\sum_i W_i y_i,\qquad 0\le B_i\le(W_i+g_i)y_i.$$

Write $L=\sum_i rs_i B_i$ for the solo rate and $T=A+\sum_i(1-s_i+rs_i)B_i$ for total incoming copies per site. Counting replacements gives

$$\dot p=A-Tp,\qquad
\dot m_i=rs_i B_i p-(T+L)m_i.$$

In particular only a solo arrival beside a retained focal individual can create a mixed focal patch. A double arrival replaces both sites, while either site can be lost to a solo arrival. The equations use deterministic frequencies. The same right sides give conditional drifts of the linear observables in a finite habitat.

For example take $r=3/4$ against solo nonbuilders, initially paired at random. Then

$$\dot p=p(1-p)\left(\frac{27}{400}p-\frac1{75}\right).$$

This formula is for the initial instant. Below $p=16/81$ the builder share initially declines. Applying random pairing again at every instant would miss the subsequent change in neighbours.

### Proof for a finite menu of competitors

Differentiate $A=Cp-H$. This gives $\dot A=A(C-T)+HL-p\sum_i g_i rs_iB_i$. The conservation identity turns it into a sum of contributions, one per rival. Suppress the index in one such term and write $V=W+g$.

$$Z=A(C-W)y+(1-r)sAB-rsB(pg-H).$$

Multiplying by the positive $CV$ gives the useful identity

$$
\begin{aligned}
CVZ={}&(1-s)CVA(C-W)y\\
&+s\big[C A(C-W)(Vy-B)\\
&\qquad +(C+g)A(C-rV)B+rVB(C-g)H\big].
\end{aligned}
$$

All terms are nonnegative for $r\le C/U$. If $0<p<1$ then $A>0$ and at least one rival is present. A present rival with $s=0$ has $W<C$ unless it is the focal type. For $s>0$ the middle term in the brackets is strictly positive unless $r=C/U$ and $x=0$.

At that boundary, vanishing of the whole sum would require every present rival to be a solo nonbuilder, $H=0$ and $B=Uy$. But $H=0$ would mean no mixed patches and hence $B=Wy<Uy$. Thus $\dot A>0$ also at equality.

The patch-frequency simplex for a finite menu is compact. Each event has nonnegative inflow into absent patch types, and the rate equations are continuous polynomials. The bounded increasing quantity $A$ has a limit. Since $p\ge A/C\ge A(0)/C>0$, the trajectory cannot approach extinction. On any closed region with $p$ bounded away from both zero and one the derivative is bounded below by a positive constant. A bounded speed precludes infinitely many visits to such a region without spending unbounded time in a slightly larger one. Hence $p\to1$. There is no mutation or claim of convergence uniformly over infinite menus.

### The opposite direction

Let the only rival have $x=0,s=1$. Its power satisfies $B\ge Um$ because every rival next to the focal type gets $U$ and other receipts are positive. Then

$$\dot m\ge [rUp-(T+L)]m.$$

Near the all-focal state the bracket tends to $rU-C$. When positive, any nonzero presence of the rival prevents convergence back to that state. If initially $m=0$ and both types are present, solo arrivals immediately make $m>0$. This proves failure of the guarantee above threshold. It does not require the rival itself to fix. For example at $r=4/5$ the equations have an interior equilibrium at $p=679/704$ and $m=p(1-p)/(2-p)$.

## What can evolve first?

With both strengths zero, a double-only sender at frequency $p$ against a solo-only sender obeys $\dot p=(208/225)p(1-p)(1-r)$. For $r<1$ joint travel can spread **before either type has a clock**. This removes the need to start with a population-wide instruction to travel together.

There is still a barrier. If all arrivals are double, offspring never create mixed patches. In pure patches the clock trait competes through $W$. The [slipping-link barrier](CLOCK_RAY_SLIP.md) still applies to small substitutions from zero. A locking variant must be available or generated somehow. Nothing here derives the original copying mechanism, a physical tether, the departure tariff, or a shared phase between different patches.

## Evidence and reproduction

* [Lean](RayFare.lean) checks 20 statements including the two power bounds, tariff conversion, finite summation and strict sign for $r<C/U$, the invasion inequality, a coexistence witness and the initial decline formula. The endpoint contradiction, construction of the dynamics, compactness argument and global conclusion are written proofs.
* [Python](clock_ray_fare.py) checks 35,700 two-type drifts and 5,313 exact comparisons with direct replacement events in three-patch habitats from a menu of six policies. It imports the [RayNest transition and band solver helpers](clock_ray_nest.py). For 18 finite chains it checks integer residual bounds at every transient composition. The [maximum principle](RayNest.lean) and [certificate description](CLOCK_RAY_NEST.md#finite-habitats-can-reverse-the-comparison) apply unchanged. The opening table rounds the resulting bounds outward. These are hitting probabilities for the stated rate model, not measured outcomes.
* Use Python 3.10 or later with both Python files in one directory. Run Lean from a Mathlib checkout using Lean 4.36.0.

~~~sh
python3 -B clock_ray_fare.py
lake env lean -j1 -DwarningAsError=true /path/to/RayFare.lean
~~~
