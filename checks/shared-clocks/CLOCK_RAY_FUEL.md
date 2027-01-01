# Can a collective rhythm pay for its own transmission?

[Earlier phase model](CLOCK_RAY_COPY.md) · [Lean algebra](RayFuel.lean) · [Reproduce](check_ray_fuel.py) · [Index](README.md)

**Yes, for a particular load and compatible wiring.** Give each population a finite incident wave. A passive splitter sends some of its energy to a store. When the store can pay, it fires a pulse that transfers the population's pattern to a fresh site. No one scores the phases, reads the pattern or sets a firing time.

In this model 32 of 65,536 patterns can pay on all 140 tested routes. Another 1,120 are strict local peaks. They pay on 76 routes, and **every single-bit change reduces that to 73**. A second change can raise it to 84. These are counts of collective labels, not counts of continuous phase states.

The price of this result is quite specific. We supply matched ports, the many-body restoring force, a finite supply of incident energy per site, lossless phase modulation and a tuned delay. We also find that compatible routes are rare under blind wiring. The calculation pays for the pulse in a specified energy ledger. It does not build the apparatus or derive physical time.

## A load with a finite fuel supply

Use the 64 angles $\theta=(p,q,u,v)$ and 16 collective angles $z=A\theta$ from [RayCopy](CLOCK_RAY_COPY.md). Here $A=(-H,H,I,-I)$ for the order-16 Walsh matrix, $AA^T=34I$, and

$$\dot\theta=\omega-\frac{\kappa}{34}A^T\sin(2z),\qquad
\dot z=\Delta-\kappa\sin(2z),\qquad\Delta=A\omega.$$

Take $\kappa\ge1$ and $|\Delta_j|\le0.1\kappa$. After a successful contact the new site has $z_j=\pi b_j+e_j$ modulo $2\pi$, with $|e_j|<1.35$. Use the lifts in these basins. Each $b_j$ is a bit.

Select four entries of $u-v$ and four of $p-q$ with arbitrary signs. Write $h,g$ for the two signed masks. The two arm phases are

$$P=h\cdot(u-v),\qquad Q=4g\cdot(p-q).$$

The factor four is supplied. Each route touches 16 oscillators. Split a unit-power beam equally between two arms, phase shift them by $P,Q$ and recombine. Feed the sum into another balanced splitter that compares it to a delayed copy. The stored power is

$$s(t)=\frac{e^{iP(t)}+e^{iQ(t)}}2,\qquad
J(t)=\left|\frac{s(t)-s(t-\tau)}2\right|^2,\qquad 0<\tau\le1.$$

The beam is on for $T=81920$ local time units starting at occupation. Put $s=0$ outside that interval. These are elapsed times since local activation. Different sites need no common start signal. The delay supplies a physical timescale.

At the first splitter the sum and difference powers add to one. At the second the difference and unused sum powers add to $(|s(t)|^2+|s(t-\tau)|^2)/2$. Integrating including the tail gives $\int J\le\int |s|^2\le T$. Each balanced mixer retains an inverse if both outgoing ports are kept. Storage, the phase reset and the reduced dynamics carry no such guarantee. The model assumes ideal controls with no back reaction.

A site starts with an empty store. When its integral first reaches

$$B=64\cdot32^2+2048=67584,$$

it spends 2048 units on assumed overhead and splits the balance equally into 64 unit-impedance pulse ports, each of amplitude 32. A candidate neighbour supplies unit amplitude per port. The contact gives each pair the phase of the sum, as in RayCopy. We assume coherent emission at the current phase, fresh unit receiver amplitudes, and local fuel available on admission. No pulse goes out below the threshold. The design price is fixed in advance. It need not be optimal.

## When the population pays

Call a route matched if $H^T h=4g$. Then $P-Q=h\cdot z$. Put $w=\omega-A^T\Delta/34$. Treating $P,Q$ as linear forms on lifted angles, $P(w)=Q(w)=\Omega$. Require

$$\big|\,|\Omega|\tau-\pi\,\big|\le0.2.$$

This selects a band of relative motion. The whole population can rotate freely together without affecting the load. The label is the only thing changed in the comparison between even and odd branches.

**Recovery.** By the previous estimate $|e_j|\le1/4$ by time 4. Between errors 0.1 and 0.25, $\sin(2|e_j|)\ge\sin(0.2)>0.19$. Thus the inward speed is at least $0.09\kappa$. By time 6 all errors are within 0.1 and stay there. The stored power never exceeds one, so the store cannot fire prematurely. The RayCopy pulse bound $1/4+34\arcsin(1/32)<1.35$ returns both populations to the stated initial condition for the next step.

**Even parity.** Write $d=h\cdot e$, so $|d|\le0.4$ after recovery. Since $\dot\theta=w+A^T\dot z/34$ and $PA^T=2h^T$, the deviations of the two arms from their common rotating carrier are $d/17$ and $-16d/17$ up to constant phases. For even $h\cdot b$ those constant phases agree modulo $2\pi$. Hence for some $\alpha$,

$$s(t)=e^{i(\Omega t+\alpha)} e^{-15id(t)/34}\cos(d(t)/2).$$

After time 7 both arms of the delayed comparison have recovered. The two ideal carriers in the difference, counting the minus sign, differ by at most 0.2 radians. Project onto their bisector. Each projection is at least $\cos(0.2)\cos(0.3)>0.93$ since $0.1+15(0.4)/34<0.3$. Therefore $J\ge0.86$ and by the end of the beam at least $0.86(T-7)>B$ would be available. The store fires. This argument works again at every admitted site satisfying the same bounds, even with different tangent rates.

**Odd parity.** Now $|s|=|\sin(d/2)|\le0.2$ after recovery. Even crediting the delay tail, work is at most $7+T/25<B$. The same oscillator equations, rates, fuel and load fail to finance a pulse. With uniform settled free phases the [previous visibility bound](CLOCK_RAY_COPY.md) gives identical laws of all histories on any fixed 15 oscillators across these two labels. This 16-port load turns a distinction that those smaller sets miss into a difference in access to the next site.

## Two rivals and a counterexample

* Fully locked oscillators with arbitrary fixed relative phases have constant $s$ during illumination. Even collecting both edges of the beam yields at most $\tau/2$.
* For freely rotating independent arms with constant rate difference $f\ne0$, integrating $|s|^2=(1+\cos(ft+\beta))/2$ gives at most $T/2+1/|f|$. For $|f|\ge1/16384$ this is at most 57344. They cannot fire.
* Independent motion can also **win**. Take $\tau=1$, $P=\pi t$, $Q=(\pi+10^{-8})t$. On $[1,T]$ the delayed amplitude differs from the ideal unit amplitude by at most $10^{-8}T$, using $|e^{ix}-1|\le|x|$. Then $(T-1)(1-10^{-8}T)^2>B$. Such a beat need only last for the fuel window. This is a counterexample to inferring the restoring force from a successful pulse.

Changing the hardware matters too. With no difference stage a static bright input can receive full power. With an ideal direct bypass any site can take the beam. The comparisons concern competition for the same restricted load.

## How much wiring is supplied?

There are $\binom{16}{4}2^4=29120$ choices per signed mask. For a match, four Walsh columns must have inner product of magnitude four with $h$. Each must agree with its signs up to an overall sign on the selected four points. If their affine span has dimension $r$, a single agreeing column gives exactly $2^{4-r}$ such columns by adding any character constant on that set. Four points have $r\ge2$. Thus a match requires an affine plane. Conversely on a plane every signed character restriction gives four such columns, and orthogonality exhausts the squared norm, leaving all others zero.

There are $(15\cdot14)/(3\cdot2)=35$ linear planes and four translates each. Each plane admits eight signed character restrictions. Each fixes $g$ uniquely. Exactly 1120 ordered pairs match, including 280 whose first mask contains the zero index. Uniform independent wiring therefore matches with probability **one in 757,120** before testing the delay or the label. This counts exact structural matches. Near coincidences can still transmit over a finite window.

## Selection among inherited patterns

Now restrict to compatible routes. For each of the 140 affine planes use its positive indicator $h$ and $g=H^T h/4$. Offer one fresh site behind a uniformly drawn route, with its own delay tuned once to the common band for that route. One can realise all these bands simultaneously. Choose a generic tangent vector so that none of the finitely many nonzero linear forms $P(w)$ vanishes, scale it so every magnitude exceeds $\pi$, then set $\tau_h=\pi/|P(w)|$. An open neighbourhood of tangent rates still works. The delay bank is supplied independently of the inherited label.

Each offer succeeds exactly when the selected plane has even parity. A pattern passing every plane has the form $b(x)=c+a\cdot x$ on the four-dimensional binary vector space. Indeed the plane through $0,x,y,x+y$ forces $b(x)+b(y)=b(0)+b(x+y)$ modulo two, also automatic for repeated points. Thus $b-b(0)$ is additive. The converse follows by pairing equal differences. This leaves five freely chosen bits and 32 winners, with the 48 continuous phase directions still available.

For a trap, switch on precisely the four bits of a plane. At a point on that plane, 35 planes pass through it. One is the original and $3\cdot6=18$ others share a line, since each of the three lines through the point lies in seven planes. The remaining 16 intersect at just that point. Thus 64 planes fail. Every outside point also lies on 16 failing planes, by symmetry of the complement under affine maps preserving the original plane and the count $64\cdot3/12$. Flipping any bit therefore adds $35-2\cdot16=3$ failures. The same holds after adding any affine label.

| Bits left on the original plane, removing one at a time | 4 | 3 | 2 | 1 | 0 |
|---|---:|---:|---:|---:|---:|
| Routes that pay | 76 | 73 | 84 | 105 | 140 |

The complete finite check finds exactly 1120 strict suboptimal peaks. The equality to the wiring count above refers to two different sets. In a contest with equal independent offers and faithful transmission, these counts give expected new occupations per 140 offers. A rule accepting only single-bit increases in expected output gets stuck. No mutation law, indefinite access to fresh sites or spontaneous evolution of the wiring has been derived.

## What spreads when each site gets just one offer?

Run a chain with a fresh independent uniform compatible route at each site, one attempt per site, and the same band assumptions. A site funds at most one pulse on that offer. For a label passing $r$ routes, the chance to reach depth $L$ is exactly $(r/140)^L$ by conditioning at each contact. A locally trapped lineage reaches depth ten with probability $(76/140)^{10}$, about 0.22%. An affine lineage reaches every available depth. This is persistence along a frontier, without assuming a replication bonus or exponential growth.

Start independent chains from uniformly random settled labels. The optimal fraction initially is $32/65536=1/2048$. Every other label passes at most 105 routes by the exhaustive count. Thus among chains reaching depth $L$, the conditional fraction of optimal labels is at least

$$\frac{1}{1+2047(3/4)^L}.$$

The fraction exceeds 99% at depth 43. This is a conditional composition, not a promise that a small founding population contains a winner. In particular, a single random founder has only a one in 2048 chance to continue indefinitely even if the supply of compatible sites never ends.

## Reproduce

Run here with Python 3.10+ and the Workshop Lean 4.36.0 environment.

~~~sh
python3 -B check_ray_fuel.py
file="$PWD/RayFuel.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

The Python check imports [the earlier mechanics](check_ray_copy.py). It examines every first mask and computes the unique possible second mask, every label and its single-bit neighbourhood. A seeded 32-transfer relay uses zero detuning, different tangent velocities and an alternating carrier offset. It integrates the transient numerically, then uses settled power after 22 time units. The smallest estimated work available over the full window was 81257.476. Only the fixed price is spent. This numerical check supplements the inequalities.

The 20 Lean lemmas check algebra including the energy split, the projection bound, trigonometric estimates, budget comparisons, the additive characterisation and finite arithmetic. The flow estimates, integrals, wiring argument, geometry of the peaks and relay induction are written proofs. No biological or cosmological mechanism has been inferred.
