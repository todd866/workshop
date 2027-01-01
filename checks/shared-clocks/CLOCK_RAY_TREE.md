# Can two running clocks transmit a higher-order phase relationship?

[Series comparison](CLOCK_RAY_ORDER.md) · [Transmission law](CLOCK_RAY_PASS.md) · [Lean](RayTree.lean) · [Checks](check_ray_tree.py) · [Index](README.md)

Forty rotors share one alternating phase. Route twenty angles to one shaft and twenty to another. **Exactly one of the 68,923,264,410 unordered balanced partitions makes both shafts turn together for generic incoming rates.** The same partition alone lets two ordinary gates exploit the forty-way relationship. The individual rates can all differ.

Give this wiring a cost and compete against two cheap individual pickups. In the model below, a population starting at 1% share dies out under random encounters. If half of encounters take place within the same wiring type, it eventually takes over from any positive share and any positive initial cosine bias. Both outcomes use the same resource, contacts and inheritance rule.

There is an important counterexample. A rival supplied with perfect internal synchrony can perform at least as well on this task without paying the wiring cost. The calculation identifies a way for diversity to cooperate. It leaves open why selection would maintain that diversity.

## What the shafts do

Use the [RayOrder](CLOCK_RAY_ORDER.md) state and transmission mechanism at $n=40$. With $g=(1,-1,\ldots,1,-1)$, an ideal matched elastic contact takes incoming rates $v$ to $w=v-g(g\cdot v)/40$. The normal energy $(g\cdot v)^2/80$ travels into the matched receiver. Conditional on the resulting setting $x$, angles are uniform on $g\cdot\theta=x$ modulo $2\pi$. Every proper subset has independent uniform angles. Generic continuous incoming rates with positive sum leave 39 rationally independent frequencies, by the hyperplane argument in RayOrder.

Let $P$ sum the odd angles and $N$ the even ones. Then

$$P-N=x,\qquad \dot P=\dot N=\Omega=\tfrac12\sum_i v_i>0.$$

Each root crosses its own zero once per $2\pi/\Omega$. At every crossing of $P$, the other shaft reads $-x$ modulo one turn. The events recur without a chosen population frequency. The elapsed parameter and positive direction are supplied. Different families need not share a rate. A persistent counter for those crossings is a further device.

A second partition would give equal rates on a set of positive volume only if its difference vector were parallel to $g$. Otherwise equal rates impose another proper hyperplane on the incoming rates. This leaves exactly the odd/even split up to swapping the two roots. There are $\binom{40}{20}/2$ choices. Label the block containing rotor 1 first in every family.

Build each sum by a binary tree of 19 additions, retaining the unused coordinate at each step. The angular map $(a,b)\mapsto(a+b,b)$ on a torus has inverse $(s,b)\mapsto(s-b,b)$. Only the two roots are read. This is a reversible representation. We supply ideal sum shafts and assume no loading of rotor motion by the readout. The proof distinguishes partitions, not different tree shapes computing the same sums. The alternating constraint already specifies which split is useful.

## One unit of incident energy per participant

Two groups feed equal counterflows through the same two serial gates. Each side gets the transmitted fraction of its own unit. The gates see the differences of corresponding root angles. A gate passes $H(u)=((1+\cos u)/2)^2$. Assume each addition incurs an independent, symmetric readout error bounded by $0.1$ radian, identically distributed across additions and refreshed per encounter. These perturb readings, leaving the ideal shaft rates unchanged. Charge each group $10^{-4}$ input units per addition, a stipulated cost. A full tree pays $c=38/10000$. A cheap competitor wires two distinct individual angles straight to the same gates for zero extra cost. Both types have the same underlying forty-rotor state.

For the useful partition the noiseless pair of roots conditional on $x$ is $(U,U-x)$ with $U$ uniform. Any other balanced partition produces two independent uniform angles conditional on $x$. Indeed a surviving integer character on the two roots would pull back to a vector constant within each block and proportional to $g$. A mixed block forces that multiple to vanish. Two individual pickups are also independent. Consequently an encounter involving any such uninformative readout has mean return $F=(3/8)^2=9/64$ before costs. This argument uses independent families conditional on their settings.

When two useful partitions meet with setting difference $d$, the mean is

$$F(1+2a\cos d+2b\cos 2d),\qquad
a=\tfrac49(\mathbb E\cos e)^{76},\quad b=\tfrac1{36}(\mathbb E\cos 2e)^{76}.$$

Here $e$ is a single addition error. Integrating the product of the two gates over the common relative angle retains squared Fourier weights $(6,4,1)^2/16^2$ at indices $0,1,2$ and their negative partners. The relative offset contains 76 independent signed errors. Their characteristic functions multiply. Since $\cos e\ge199/200$, we have $2/9\le a\le4/9$ and $0\le b\le1/36$. Thus even the worst conditional expected gross return is at least $F/18>c$.

## Which wiring spreads?

Take an infinite population of families with inherited wiring. Let $p$ be the share using the useful partition. The rest use cheap pickups. With probability $r$ partners are sampled independently within a wiring type, otherwise across the population. A useful family therefore meets another with probability $q=r+(1-r)p$. This supplies assortment by architecture only. It never checks the partners' settings.

Within the useful type start with density $1+\epsilon\cos x$ relative to uniform measure, $0<\epsilon\le1$, around any common origin. Put $z=\cos x$, $m=\mathbb E z$ and $t=\mathbb E\cos(2x)$. Allocate offspring sites in proportion to pooled expected returns by setting and type. The dimensionless multiplier and type mean in energy units are

$$f(z)=1-c/F+q[2amz+2bt(2z^2-1)],\qquad
W=F\,\mathbb E f=F(1+qG)-c,\qquad G=2am^2+2bt^2.$$

Cheap families receive $F$. Thus type odds $p/(1-p)$ multiply by $W/F$. Within the useful type the density is first weighted by $f$ and normalised. Each donor then makes one exact and one shifted copy with the [RayPass](CLOCK_RAY_PASS.md) contacts and 32 randomly oriented stop positions. The first cosine moment after copying is multiplied by $\rho=(1+\sin h/h)/2\ge255/256$, $h=2\pi/32$.

**Random mixing.** If $r=0$ and $p\le1/40$, then $q\le1/40$ and $G\le17/18$ even at perfect agreement. Hence $W/F<999/1000$. The share falls, so the same bound applies forever.

**Half of encounters within type.** If $r\ge1/2$, then $q\ge1/2$ even for a very rare family. As in RayPass, even densities decreasing with angular distance from the peak have $|t|\le m$ and $\operatorname{Var}(z)\ge(1-m)^2/2$. The secant slopes of $f$ are at least $q(2a-8b)m\ge m/9$, so selection preserves this density class. The centred copying kernel preserves it too. The independent-copy covariance identity and $0<\mathbb E f\le2$ now give

$$m'=\rho\left(m+\frac{\operatorname{Cov}(z,f)}{\mathbb E f}\right)
\ge \frac{255}{256}m\left(1+\frac{(1-m)^2}{36}\right).$$

Below $1/2$ this grows by at least a factor $1+1/400$. From $1/2$ upwards the lower bound stays at least $1/2$. Hence eventually $G\ge1/9$ forever, so $W\ge F(1+1/18)-c>(41/40)F$. The useful type may lose share while its bias is small. Strictly positive expected payoffs preserve a positive share at every finite generation. Thereafter its odds grow without bound. The argument gives no finite-population survival guarantee. Exactly uniform settings stay uniform, leaving only the cost disadvantage.

## What the comparison controls

* At 32 stops the original [forty-gate series path](CLOCK_RAY_ORDER.md) loses its bias because $32^2(2/3)^{40}<1/12$. Both read the same forty-way constraint. The energy routes differ. Comparing with cheap pickups and miswired trees keeps the final two gates fixed. A tree with a mixed block pays the cost and gets no extra return.
* If a rival instead has all angles identical within each group and independent uniform common phases across groups, its two cheap pickups in encounters with its own type give $\mathbb E H(U)^2=35/128$. That equals the absolute gross ceiling for the useful partition in its own encounters. This is a comparison of internally matched populations, with no assertion about mixed invasion.
* The accounting prices the 38 extra additions per encounter. It excludes shared preparation, rack construction, maintenance, switching, losses to measurement and delay. For larger groups with fixed independent error, the 76 becomes $2(n-2)$, so noise can erase the benefit. A fixed positive per-addition charge also eventually exceeds the bounded gross gain.
* The model gives two coordinated local clocks, conditional transmission and competition between inherited architectures. It assumes the collective gear, type assortment, generation order, supply of new rotors and a small initial directional bias. It does not explain how a rare split is discovered in the first place or establish a universal time.

## Verification

[RayTree.lean](RayTree.lean) checks 20 lemmas including the clock identities, mixed-sign obstruction, scalar noise and payoff estimates, finite entry into the invariant region and eventual growth of odds given the displayed recurrences. The angular measure, Fourier argument, physical contact assumptions and derivation of the population recurrence remain written mathematics.

[The script](check_ray_tree.py) checks 636 balanced wirings at small even sizes, 512 rational projections at size 40 and 15 angular averages with binomial noise. A numerical control evolves cosine moments at truncations 64 and 128 for 400 generations, starting at 1% useful share and using errors of either sign at 0.1 radian. With initial moment 0.01, final log odds are about 140.81 under half assortment and −15.55 under random matching. With no initial bias they are about −15.55 even under half assortment.

Run here with Lean 4.36.0 and Mathlib and Python 3.10 or later with assertions enabled.

~~~sh
lake env lean -j1 -DwarningAsError=true RayTree.lean
python3 -B check_ray_tree.py
~~~
