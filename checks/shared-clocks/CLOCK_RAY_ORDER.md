# How accurately must a population copy a higher-order phase relationship?

[Three-contact transfer](CLOCK_RAY_PASS.md) · [Lean](RayOrder.lean) · [Checks](check_ray_order.py) · [Index](README.md)

**A relation can involve every oscillator while its reward becomes exponentially faint.** In this model, adding two oscillators multiplies the scale of the required number of stops by $3/2$. Even when the contacts themselves are perfect, one of the two copies drifts. The population has to overcome that drift through the return on shared resources.

We use the transfer law of RayPass and change the contest. A single unit passes through all gates in series. Reproduction is proportional to expected **gross transmission**. There is no parallel route, storage saturation, or debit here. This isolates how the order of a relationship affects the signal available to selection. It gives no net energy guarantee for large assemblies.

## A relationship invisible to every proper subset

Take even $n\ge4$, $g=(1,-1,\ldots,1,-1)$ and angles uniform on the torus subject to $g\cdot\theta=x$ modulo $2\pi$. Every set of $n-1$ angles has the independent uniform law. To construct the measure, draw all angles except one freely and solve for the last. Its coefficient is a unit. This gives translation-invariant measure on the specified plane and works for any omitted angle. Even complete histories of a proper subset after recruitment are independent of the setting if the velocity law is independent of the setting and subsequent motion is free. Velocities within a group need not be independent.

At contact the shaft has effective inertia $1/n$ for unit rotors. The projection $v\mapsto v-g(g\cdot v)/n$ removes only normal motion. The matched shaft exchange used in [RayPass](CLOCK_RAY_PASS.md) works with $6$ replaced by $n$, since $g\cdot g=n$. The two fresh groups inherit $x$ and $x+E$, where a fair direction and a randomly oriented rack with $M\ge1$ equally spaced stops give $E$ uniform on $[-h,h]$, $h=2\pi/M$. We assume the required one-pass contacts, fresh independent inputs and nonzero arrival speeds of either sign. Conditional on each setting, $n-1$ free phase coordinates remain. A generic projected velocity retains $n-1$ rationally independent frequencies, since an additional integer relation cuts out a proper hyperplane of raw velocities. The inherited coordinate is still a single angle.

## Resource return

Let two groups of settings $x,y$ encounter one another independently. Each gate passes $H(\phi)=((1+\cos\phi)/2)^2$ at relative angle $\phi$. The difference vector is uniform on the plane of setting $d=x-y$. Each Fourier coefficient of $H$ at indices $0,\pm1,\pm2$ is respectively $6/16,4/16,1/16$. In the product of all $n$ gates, only integer multiples of $g$ survive averaging over the free angles. Thus

$$T(d)=(3/8)^n [1+2a\cos d+2b\cos(2d)],\qquad
a=(2/3)^n,\quad b=(1/6)^n.$$

The same expectation holds for a time average over a prescribed window independent of the free initial phases. No particular alignment enters the reward rule. Removing any gate kills both cosine terms. The maximum gross excess above the independent-phase mean is $2(1/4)^n+2(1/16)^n$. Any fixed positive excess cost per encounter eventually exceeds this gain.

## The population calculation

Use the randomly mixing infinite population, pooled reproduction, equal representation of the two recipients and independent encounter draws of RayPass. For a density $p$ on the circle assume even symmetry and nonincreasing density with distance from its peak at zero. Set $z=\cos x$, $m=\mathbb E z>0$, $t=\mathbb E\cos(2x)$. This includes every $p=1+\epsilon\cos x$ relative to uniform measure with $0<\epsilon\le1$. The [centred arc argument](CLOCK_RAY_PASS.md) gives $|t|\le m$ and $\operatorname{Var}(z)\ge(1-m)^2/2$.

The common factor $(3/8)^n$ cancels when allocating shares. The multiplier before normalisation is

$$f(z)=1+2amz+2bt(2z^2-1).$$

As $a\le1/5$ and $b\le a/256$, the multiplier lies in $[1/2,3/2]$, and its secant slopes lie between $3am/2$ and $5am/2$. Selection preserves the density class, as does the error kernel by the same circular averaging argument as RayPass. Using an independent copy of $z$ to bound the covariance by those slopes times the variance yields

$$m[1+a(1-m)^2/2]\le m_s=m+\operatorname{Cov}(z,f)/\mathbb E f\le m(1+5a).$$

Half of the offspring receive no error. The other half multiply the first moment by $\sin(h)/h$, hence $m'=\rho m_s$ with $\rho=(1+\sin(h)/h)/2$. The bounds

$$1-4/M^2\le\rho\le1-1/(2M^2)$$

follow by averaging $1-\cos u$ on $[0,h]$. Use $1-\cos u\le u^2/2$ and, for $M\ge2$, $1-\cos u\ge2u^2/\pi^2$ by concavity of sine on $[0,\pi/2]$. At $M=1$, $\rho=1/2$ directly.

Put $S=M^2(2/3)^n$. Combining these scalar bounds gives two conclusions for the full iteration.

* **Loss.** If $S\le1/12$, then $m'\le(1-1/(12M^2))m$. The bias decays to zero.
* **Persistence.** If $S\ge64$, then $m'\ge(1+a/20)m$ up to $m=1/2$. Above that level $m'\ge1/2$. For the latter bound use $m(1-m)^2\ge1/8-(m-1/2)/2$. The population eventually stays at or above half bias. Its mean transmission exceeds the independent mean by at least $(1/4)^n/2$, since the relative gain is $2am^2+2bt^2$.

Thus the fewest stops guaranteeing eventual half bias for every such start grow as $\Theta((3/2)^{n/2})$. This statement needs no monotonicity claim in the intermediate region. Exact uniformity is stationary at every order. The largest order that guarantees this level of persistence grows only logarithmically with the stop count.

## Initial growth and lasting bias differ

For a pure cosine perturbation, $t=0$ and $\mathbb E z^2=1/2$. Its exact first-step ratio is $\rho(1+a)/(1+2am^2)$. Infinitesimal growth begins when $\rho(1+a)>1$. Since $1-\rho\sim\pi^2/(3M^2)$, the first such integer is asymptotic to $(\pi/\sqrt3)(3/2)^{n/2}$. For $M\ge2$ the sinc term increases with $M$ by differentiating, and $M=1$ has no growth. The local threshold alone makes no prediction about eventual half bias.

| Order | Loss proved through | First local growth, numerical | Persistence proved from |
|---:|---:|---:|---:|
| 4 | — | 5 | 18 |
| 8 | 1 | 10 | 41 |
| 12 | 3 | 21 | 92 |
| 20 | 16 | 105 | 462 |
| 40 | 959 | 6,032 | 26,603 |

The bounds apply to this single series route. Hierarchical processing, different gates, joint encounters, finite populations or costs for extra stops could change them. This model supplies registration hardware and generations. It does not derive a universal clock, the spontaneous assembly of a copier or the replication of an entire attractor.

## Checks

[RayOrder.lean](RayOrder.lean) checks seven algebraic lemmas on ratios, multiplier range, slopes, selection, loss, persistence and rearranging the sufficient condition. The geometry, Fourier reduction, noise estimate, population iteration and asymptotic interpretation are written mathematics. [The independent script](check_ray_order.py) checks the integer spectra at orders 4, 6 and 8, ten direct angular averages, 49 rational coefficient cases and 76 numerical arc examples.

Run in this directory using Lean 4.36.0 with Mathlib and Python 3.10 or later with assertions enabled.

~~~sh
lake env lean -j1 -DwarningAsError=true RayOrder.lean
python3 -B check_ray_order.py
~~~
