# Can selection pay for a clock that sometimes slips?

[Power exchange](CLOCK_RAY_ECHO.md) · [Driven shafts](CLOCK_RAY_DRIVE.md) · [Lean steps](RaySlip.lean) · [Checks](clock_ray_slip.py) · [Index](README.md)

Two rotors start at arbitrary angles. Left to themselves they turn at different rates. The faster one can grow a link to the slower one. The link costs power to maintain, can slip and transfers useful power from its builder to its partner. No one compares timestamps or earns anything for being in phase.

**When does a shared rhythm spread despite the builder's loss?** In the example below, the two partners together gain $23/450$ units of net power at the locking threshold. That advantage spreads only when the probability of drawing a partner from the same inherited type rather than the general pool exceeds $220/243$. Even with perfect matching, a new link has to exceed $6120/6649$ of the locking strength to invade from zero. Small improvements alone can leave the population without a shared rhythm.

The best link depends on what different pairs encounter. For the same cost and perfect matching, the following are optima over continuous link strengths, assuming the winning strength is available.

| Constant supply amplitude drawn once per pair | Best strength | Pairs that lock at that strength |
|---|---:|---:|
| Always 1 | 1 | All, at marginal stability |
| 1 or 1.25, stronger supply in 10% of pairs | 1 | 90% |
| 1 or 1.25, stronger supply in 20% of pairs | 1.25 | All |
| Uniform on [1, 1.25] | 1.242893 | 97.157% |

The last number is a fraction of environments. It is neither a fraction of time spent locked nor a universal reliability target. The model selects a link capacity. Different pairs need not agree in phase or even in rate.

## From resource exchange to rotation

Use massless rotating junctions and matched lines. An incoming scalar wave $A$ and outgoing wave $B$ at impedance $g$ give speed $v=A+B$, torque $g(A-B)$ and net power $g(A^2-B^2)$. Each site receives a constant wave of amplitude $\lambda>0$ at unit impedance. Its useful load has zero incoming wave and impedance $1/2$ at site F and $3/2$ at site S. Only outgoing load power can finance offspring. Supply reflections leave the system.

The inherited trait expressed by F is $0\le x\le2$. For relative angle $\delta=\theta_F-\theta_S$, give the link stored energy $U=x(1-\cos\delta)/2$. Its torque on F is $-x\sin\delta/2$, and the opposite torque acts on S. Balancing torques gives

$$
v_F=\frac{2\lambda-x\sin\delta/2}{3/2}=\lambda+q/3,\qquad
v_S=\frac{2\lambda+x\sin\delta/2}{5/2}=\lambda-q/5,\qquad
q=\lambda-x\sin\delta .
$$

Consequently $\dot\delta=8q/15$. This is the standard [Adler phase equation](https://eprints.whiterose.ac.uk/id/eprint/93697/1/AdlerPRE20151030.pdf#page=3). The weighted mean angle $(3\theta_F+5\theta_S)/8$ advances at $\lambda$. At $x=0$ the two speeds are $4\lambda/3$ and $4\lambda/5$. The constant drive sets a speed scale but supplies no periodic signal. At fixed $\lambda$ increasing $x$ can turn this mean motion into a rotation that both sites can count locally.

**What the energy contains.** The useful powers are $P_F=v_F^2/2$ and $P_S=3v_S^2/2$. They obey

$$P_F+P_S+(v_F-\lambda)^2+(v_S-\lambda)^2+\dot U=2\lambda^2.$$

For the supplies in the table both speeds are positive. Thus F can infer $q=3(\sqrt{2P_F}-\lambda)$ from its own load and local supply. The received power carries the interaction even if the station never stores a reading. Knowledge of the sine alone leaves an angular ambiguity. Neither site needs to perform this inversion for the coupling to work.

The line law reverses under $(A,B)\mapsto(-B,-A)$, keeping angles fixed at reversal, reversing speeds and preserving torques. The link is conservative. Reversing the whole history requires feeding the outgoing waves back. Constant incident power and empty incoming load channels break this symmetry of the boundary conditions. The maintenance charge below comes out of useful output after collection. It does not change the load impedance. Forming a link can require up to $x$ initial stored energy. We allow this finite preparation cost and compare infinite-duration rates.

## The boundary between slipping and locking

At $x<\lambda$ the relative angle increases forever. One full slip takes

$$T_s=\frac{15}{8}\int_{-\pi}^{\pi}\frac{du}{\lambda-x\sin u}
=\frac{15}{8}\frac{2\pi}{\sqrt{\lambda^2-x^2}}.$$

Substitute $z=\tan(u/2)$. The integrand becomes $2\,dz/(\lambda z^2-2xz+\lambda)$ over the real line. Completing the square gives the integral. Hence $\overline q=\sqrt{\lambda^2-x^2}$.

For $x\ge\lambda$, zeroes of the phase equation prevent unbounded slip. Between successive zeroes the phase is monotone toward one of them. An initial zero stays fixed. Both local speeds tend to $\lambda$ and each turn supplies a recurring event at a constant limiting phase offset. At equality the common phase difference tends to $\pi/2$ modulo a turn, with zero linear restoring rate. A perturbation past the fixed point can trigger almost a whole extra slip. For $x>\lambda$ the branch with positive cosine is attracting and the other is unstable. This is deterministic capture, with no stochastic stability claim.

For both regimes set $r=\sqrt{\max(0,\lambda^2-x^2)}$. The identity

$$q^2-\lambda q=\frac{15x}{8}\frac{d}{dt}\cos\delta$$

gives $\overline{q^2}=\lambda r$. These averages also have finite-window controls. On any interval of length $t$, the relative-angle advance differs from $8rt/15$ by at most $2\pi$ by removing full slips, or by trapping between zeroes. Consequently $|\int(q-r)|\le15\pi/4$ and $|\int(q^2-\lambda q)|\le15x/4$. The errors in integrated F and S power relative to the limiting rates times $t$ are bounded respectively by

$$\frac{7\lambda}{18}\frac{15\pi}4+\frac1{18}\frac{15x}4,
\qquad \frac{27\lambda}{50}\frac{15\pi}4+\frac3{50}\frac{15x}4.$$

This controls energy averages even near the threshold where the time needed to see a complete slip diverges.

## A cost to one individual, a gain to the pair

Define $D=\lambda(\lambda-r)$, $B=7/18$ and $G=27/50$. Expanding the powers and charging F a maintenance rate $cx$ gives

$$
W_F=\frac89\lambda^2-\underbrace{(BD+cx)}_{L},\qquad
W_S=\frac{24}{25}\lambda^2+\underbrace{GD}_{J}.
$$

Take $1\le\lambda\le5/4$ and $0<c<1/4$ so long-run outputs stay positive. F loses $L$ against disconnection and S gains $J$. Both potential energy and any supply reflections have been accounted for. If every outgoing channel including reflections were equally usable by the group, total gross power would average $2\lambda^2$ regardless of $x$. The group gain would vanish.

## Which relationships reproduce?

Use a large population with faithful inheritance. Draw a type for F from its current share, then give S the same type with probability $a$ or draw independently with probability $1-a$. Thus $a$ measures assortment above chance. Roles are assigned afresh and each type has the same frequency in each role. All S sites admit the link. Only F sets its strength. Supplies are independent of types and roles. A unit of net output buys the same expected number of descendant slots for either role, with common proportional rescaling to a finite habitat. No offspring are credited for locking. This is a selection rule over long-run outputs. The frequency update uses generations, while the rotor mechanism requires no generation signal.

For carriers of $x$ at frequency $p$ competing with nonbuilders, the probabilities of the four ordered pairs are $p-m,m,m,1-p-m$ with $m=(1-a)p(1-p)$. Let $\bar W$ be mean individual output. The [multilevel Price decomposition](https://www.faculty.luther.edu/~macdonal/Price.pdf#page=7) here is

$$
\bar W(p'-p)=
\underbrace{\frac{p(1-p)}4(1+a)(J-L)}_{\text{between pairs}}
-\underbrace{\frac{p(1-p)}4(1-a)(L+J)}_{\text{within-pair penalty}}
=\frac{p(1-p)}2(aJ-L).
$$

The between term is the covariance of pair mean trait indicator and pair mean output. The within term averages the covariance in each pair. Mixed pairs have opposite role baselines, which cancel in their average. When $a=0$ even a beneficial link loses to nonbuilders. When $a=1$ the within term vanishes and pair output decides. For $0<a<1$ the pair advantage can overcome a strictly negative within term.

The same ranking applies to any finite menu of strengths. Average over the supply distribution and put

$$H=aG-B,\qquad S(x)=H\,\mathbb E[D]-cx.$$

Each type's expected output is a common baseline plus $S(x)/2$. Indeed a random partner contributes the population mean benefit, while a matched one contributes the type's own benefit. The common baseline includes the random-partner term. Relative frequencies multiply by the ratio of outputs. A strict winner initially present tends to fixation because outputs are bounded above and the gap to each other type is fixed and positive. Absent strengths cannot arise through this rule. At a tie, the tied types preserve their relative frequencies.

## Why evolution can miss the best clock

For $\lambda=1$ and $0<x<1$ write $d=1-\sqrt{1-x^2}$. Then $0<d<x$. If $H>0$, $S(x)<xS(1)$, and for $H\le0$ the score is negative. Above one every extra unit of capacity costs power without increasing output. The only possible global winners are zero and one. Locking wins exactly when $a>(B+c)/G$, with a tie at equality.

At $c=1/10$ a locking F gives up $22/45$ while S gains $27/50$. The pair gains $23/450$, and the matching threshold is $220/243$. A small move from zero pays a linear cost for a quadratic gain. In fact $y=x/(1+\sqrt{1-x^2})$ increases from zero to one with $x=2y/(1+y^2)$. A slipping mutant invades precisely when $Hy>c$. At $a=1$ the threshold is $y=45/68$, giving $x=6120/6649$ at neutrality. This is a barrier for rare, individually advantageous substitutions from zero. It does not rule out drift, standing variation, simultaneous mutations or other designs.

## Different supplies select a safety margin

Keep $a=1$ and $c=1/10$. For fixed $\lambda$, $D$ is convex up to $\lambda$ and constant afterwards. This follows from concavity of the upper semicircle. For finitely many supplies the score is therefore convex between successive thresholds. A maximum occurs among zero and the supply values since excess capacity is costly.

If $\lambda=5/4$ with probability $b$ and otherwise one, buying capacity $5/4$ instead of one adds $15b/16$ to mean $D$ at extra cost $1/40$. Hence the higher capacity wins exactly when $b>3/17$. At equality both win. The higher capacity always beats zero here.

For a uniform supply on $[1,M]$ with $M=5/4$, the score is convex below one and strictly decreasing above $M$. On $[1,M]$ it equals

$$S(x)=H\frac{M^3-1-(M^2-x^2)^{3/2}}{3(M-1)}-cx.$$

Its derivative is $Hx\sqrt{M^2-x^2}/(M-1)-c$. The positive factor $x\sqrt{M^2-x^2}$ decreases strictly there because $2x^2>M^2$. The derivative changes from positive to negative. The unique maximiser is

$$x_*=\sqrt{\frac{M^2+\sqrt{M^4-4[c(M-1)/H]^2}}2}.$$

It beats zero since even $S(M)=H\,\mathbb E[\lambda^2]-cM>0$. The locked fraction is $\Pr(\lambda\le x_*)=4(x_*-1)$. Buying enough capacity to lock the last 2.843% would reduce expected reproduction. This is an optimum over possible traits. A finite inherited menu can only select among the available ones.

## Evidence and limits

[Lean](RaySlip.lean) checks 35 statements in Lean 4.36.0 with Mathlib. These include unit-supply port and moment identities, the pair census, both Price terms, the sign of growth, endpoint dominance, the invasion barrier, the two-supply comparison and algebra for the uniform optimum. The phase dynamics, integral, general supply extension, finite-window bounds, population limit and continuous optimisation are written arguments. The scripts do not establish these as a single formal theorem.

[Python](clock_ray_slip.py) checks 12,672 exact two-type censuses, 144 many-type comparisons and 13,634 two-supply scores with integer square-root enclosures. Six slip integrals, 20 capture trajectories and the continuous optimum have separate numerical checks. Run Python 3.10 or later and run Lean from a Mathlib checkout.

~~~sh
python3 -B clock_ray_slip.py
lake env lean -j1 -DwarningAsError=true /path/to/RaySlip.lean
~~~

The link can lose or gain selection pressure through the exchange that produces a readable signal. This example does not evolve the receiver hardware, the assortment rule, the reproductive mechanism or a global clock. It uses continuous time, a directed source and asymptotic power. The many private rhythms of the [earlier construction](CLOCK_RAY_ECHO.md) have not been coupled into this model.
