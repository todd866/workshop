# Can a steady demand select a moving collective phase?

[Energy selection](CLOCK_RAY_CANOPY.md) · [Quartets](CLOCK_RAY_QUARTET.md) · [Lean](RayReserve.lean) · [Checks](check_ray_reserve.py) · [Index](README.md)

Three continuously hungry loads can select a common rotating rhythm. A stationary signal starves at least one load, slow rotation empties its buffer, fast rotation loses power in transmission, and unequal speeds waste too much power on average. The demand has no periodic component.

**The construction selects among existing rates.** With independent continuous rates, no permanent link occurs almost surely on a countable graph. This is a sharp limitation for explanations of clock formation by selection alone.

## Physical assumptions

A site's collective phase is $S=\theta_1+\theta_2-\theta_3-\theta_4=\phi+vt$ modulo $2\pi$. Here $v$ is the signed sum of the four internal speeds. Three initial phases and three speeds can be chosen freely given the collective pair. For example speeds $(1,5,2,3)$ give $v=1$. Equal internal speeds give $v=0$. This retains internal variation without locking every oscillator.

Each trial link has unit incident power, half from each end. Model its paths by planar amplitude vectors, written as complex numbers. A linear filter $\tau\dot z+z=e^{iS}$ in established steady response gives $z=e^{iS}/(1+i\tau v)$, with $\tau^2=1/8$. The useful vector is $u=(z_1+z_2)/2$. Its squared norm plus that of the difference port is $(|z_1|^2+|z_2|^2)/2\le1$. The model charges the missing power to transmission loss. It assumes sustained driving and excludes filter start-up transients.

Use three real projection axes at angles $\beta_j=j\pi/3$, $j=0,1,2$, with powers

$$P_j=\frac23 [\operatorname{Re}(u e^{-i\beta_j})]^2,\qquad \sum_j P_j=|u|^2.$$

Each load draws $2/9$ continuously from its own store of capacity $C=2/9$, initially full. Surplus spills at capacity. A link fails when any demand cannot be met. A brief touch of zero with no unmet demand is allowed. For each port the exact test is that every interval has integrated demand minus supply at most $C$. Indeed the debt from full is cumulative deficit minus its running minimum including the starting value zero.

## Which links persist?

**Stationary.** One axis lies within $\pi/6$ of a perpendicular to any fixed vector. It receives at most $1/6$, below $2/9$. This exclusion depends on the load geometry. Two orthogonal ports splitting a unit vector at 45 degrees can each cover demand $1/3$ forever. Pooling all three stores also allows a stationary aligned pair to survive.

**Detuned.** At speed gap $d=|v_1-v_2|>0$, integrated useful power over duration $T$ is at most $T/2+1/d$. The cross term has amplitude at most $1/2$ and its cosine integral has magnitude at most $2/d$. Thus survival requires

$$2T/3\le3C+T/2+1/d,\qquad T\le18C+6/d.$$

For independent candidate rates with density bounded by $M$, a given parent with $b$ neighbours has probability at most $\min(1,12bM/(T-18C))$ of any link remaining at $T>18C$. At fixed degree, longer survival forces narrower rate differences. A countable union rules out permanent edges if each pair has zero probability of exact equality. This does not rule out continuing replacement of links.

**Matched rotation.** With equal nonzero speeds, phase gap $\delta$ and $W=|u|^2$,

$$W=\frac{1+\cos\delta}{2(1+v^2/8)},\qquad
P_j=\frac W3(1+\cos(2vt+\gamma_j)).$$

The total mean requirement is $W\ge2/3$. Hence $|v|>2$ fails. At $0<|v|\le1/4$, one trough contains an interval of length $\pi/(3|v|)$ with power at most $1/6$. The deficit is at least $\pi/(54|v|)>C$.

For the exact test when $W\ge2/3$, set $\alpha=\arccos(1-2/(3W))$. Integrate the deficit over a single trough, where the doubled angle runs from $\pi-\alpha$ to $\pi+\alpha$. The required capacity is

$$D(W,v)=\frac{W\sin\alpha-(W-2/3)\alpha}{3|v|}.$$

There is one positive deficit interval per period and the net deficit per period is nonpositive. A longer interval cannot require more capacity. Increasing $W$ increases supply pointwise at fixed phase, so $D(W,v)\le D(2/3,v)=2/(9|v|)$. Thus at $|v|=1$ every pair passing the mean test survives, exactly when $\cos\delta\ge1/2$. This is a range of solutions. For example $v=0.9,\delta=0$ gives $W>0.9$ and $D(0.9,0.9)<C$, with strict slack.

## Recruitment and registration

On a rooted tree assign each site an independent uniform initial phase and independent uniform collective speed from $\{0,1/4,1,3\}$. Give each edge its own power and stores. No power is reused across trials. Conditional on a speed-one root, a fresh child has a permanent link with probability $(1/4)(1/3)=1/12$. The allowable initial phase arc has length $2\pi/3$ at any parent orientation. Fresh subtrees are independent conditional on their parent and their continuation law is independent of that orientation.

Consequently the permanent component below that root has binomial $(b,1/12)$ offspring. The extinction probability is the smallest fixed point of $(11/12+z/12)^b$ by iteration from zero. Convexity gives positive probability of infinite growth exactly at $b\ge13$. Unconditionally multiply that survival probability by $1/4$. This counts connected viable sites. It requires no agent able to decide infinite survival in advance.

Each permanent link supplies recurring maxima on the three ports at spacing $\pi/(3|v|)$ in cyclic order. The same port repeats every $\pi/|v|$. Either endpoint can use these as registration events given access to the link. Different links share a rate while offsets can accumulate along a path. A reversed speed reverses the cycle without changing viability. Nothing selects a direction or establishes a universal phase. Internal phases conditional on each site's tag retain three free angular coordinates per site because viability uses only the tags and their rates.

Time, the three axes, separate storage, filter scale, phase extraction, resources and graph are supplied. The count 13 belongs to this example and changes with the frequency distribution. Reversible phase drift coexists with dissipative loads. No feedback pulls a detuned pair into resonance here. No result about spatial dimension follows from the number of ports.

## Reproduction

~~~sh
python3 -B check_ray_reserve.py
file="$PWD/RayReserve.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

Eight Lean results check the power split, stationary obstruction and scalar inequalities for lifetime, rate, phase and growth. The filtering, interval integration and population arguments are written. Python separately checks 80 integrated storage traces, 4,096 orientations and four phase grids. Grid points on the viability boundary have positive discrete mass. The tree count uses continuous phases.
