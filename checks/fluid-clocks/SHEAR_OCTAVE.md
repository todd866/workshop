# How many snapshots can a band of fluid modes share?

[Lean lemmas](ShearOctave.lean) · [Checks](shear_octave.py) · [Both results](README.md)

A low harmonic can tell a reader when to keep a fast one. Can the same few occasions serve many fast harmonics with independent phases?

For a band of $K+1$ targets in one smooth viscous shear, **the minimum number of snapshot times grows like $\sqrt K$** at fixed relative sensitivity. Requiring each target to be caught extraordinarily close to its own peak eliminates the saving. Two slow harmonics supply a reference that can trigger the snapshots. Nothing forces the fast phases to agree.

In a finite calculation on modes 24 through 48, one snapshot could serve at most eight of the 25 targets at the $e^{-0.1}$ threshold on the 384-point grid. Four shared snapshots served all 25, with at least 90% of each target's own peak sensitivity. This counts when to read. It still takes a separate projection to read each target.

## The experiment

Use a shear flow in a normalised periodic box of side $2\pi$. Fix viscosity $\nu>0$ and $\lambda\ne0$. Write $H_s=\exp(s\partial_x^2)$ and $s=\nu t$. The unforced solution has constant pressure and

$$
u=(0,\lambda H_sg,w),\qquad
w_t+\lambda(H_sg)w_y=\nu(w_{xx}+w_{yy}),\qquad
w(0,x,y)=f(x)\sum_{k\ge1}a_k\cos(ky+\theta_k).
$$

The smooth odd profiles $f,g$ are nonnegative and nonzero on the positive half-circle, with disjoint positive-side supports compactly inside it. Their minimum gap is $\delta>0$. Take $a_k=2^{-k^2}$ and independent $\theta_k\in[-\pi/2,\pi/2]$. The full velocities differ. The averages along $x$ and all their initial time derivatives agree. Every modal power and the dissipation history are independent of these phases. Diffusion brings the separated profiles into contact, and shear converts phase differences into observable differences.

A snapshot gives access to the **spatially resolved average** over $x$. For each target use the harmonic and its normalised strength

$$
 P_k(t)=2\langle w e^{-iky}\rangle_{x,y},\qquad A_k(t)=|P_k(t)|/(k a_k).
$$

The equation for each harmonic is linear and preserves its multiplicative phase. Thus $|P_k|$ is also the magnitude of the derivative of $P_k$ with respect to $\theta_k$. The positive factor $k a_k$ cancels when comparing a mode to its own peak. A time serves $k$ if

$$A_k(t)\ge e^{-L}\max_{r>0} A_k(r).$$

Let $N_K(L)$ be the smallest number of times serving all integer modes $K\le k\le2K$, once each or more. The set of times can depend on the prepared profiles. Even an oracle may choose it. The benchmark is sensitivity at acquisition, so extrapolating a weak sample to the peak does not count.

This is a different observation channel from one fixed scalar sum of all modes. A snapshot can contain many numbers. No conclusion about the bit cost of storing those numbers follows from counting the times.

## A sharp count and its transition

Put $a=\delta/\sqrt8$. Keep the flow parameters fixed and let $K$ tend to infinity. For positive bounded losses $L=L_K$ with $KL\to\infty$,

$$
\boxed{\displaystyle N_K(L)\sim(\sqrt2-1)\sqrt{\frac{aK}{L}}.}
$$

For $KL\to\ell$ finite, including zero,

$$
\boxed{\displaystyle \frac{N_K(L)}{K}\longrightarrow
 \int_1^2 \frac{dx}{1+\lfloor 2\sqrt{\ell x/a}\rfloor}.}
$$

When $\limsup KL<a/8$, eventually **every mode needs its own time**. The integral predicts a fraction approaching one also at $\ell=a/8$, without ruling out a small number of shared times there. As an example, at $\ell=3a/4$ the optimal fraction tends to $7/18$. Below $x=4/3$ a common time can typically serve two adjacent modes, and above it three.

Viscosity sets the physical delays, to leading order $a/(\nu k)$. It cancels from the leading count. The estimates are for fixed positive viscosity. In the inviscid control the profiles stay separated and the whole averaged response vanishes.

## Why an irregular heat overlap still works

The argument needs a supporting line, without any assumption that the peak is unique or that the log response has a two-sided curvature bound.

Write $z=1/s$. In diffusion units put $M(s)=\int_0^s\langle g H_{2v} f\rangle\,dv$. Keep only the direct Gaussian in the positive half-circle Dirichlet heat kernel to obtain $M_0$. The method of images gives, for some $c>0$,

$$
 M(s)=M_0(s)(1+O(e^{-c/s})).
$$

Indeed the other path lengths come from $|x-y+2j\pi|$ with $j\ne0$ or $|x+y+2j\pi|$. Their squared lengths exceed $(x-y)^2$ uniformly on the two compact interior supports, with a quadratically growing excess for large $|j|$. Bound their sum relative to the positive direct kernel **before** integrating against $f,g$ and over $0<v\le s$. This avoids dividing an absolute error by a vanishing overlap.

Set $H(z)=\log M_0(1/z)$. The substitution $v=r/z$ gives, up to a fixed positive factor,

$$
 M_0(1/z)=z^{-1/2}\int_0^1\int_{(0,\pi)^2}
    r^{-1/2}g(x)f(y)e^{-z(x-y)^2/(8r)}\,dx\,dy\,dr.
$$

The integral is a positive Laplace transform. Its logarithm is convex by Hölder, and $-\frac12\log z$ is convex too. The exponent coefficient has infimum $a^2$ and positive mass arbitrarily close to it. Bounding the integral above by its total mass times $e^{-a^2z}$ and below by the contribution within any fixed distance of the infimum gives $H(z)/z\to-a^2$. Secant bounds on its derivative then give

$$q(z)=\sqrt{-H'(z)}\ \downarrow\ a.$$

Differentiation at $z>0$ is legitimate by exponential damping. In particular, $q$ is nonincreasing and its total variation across any window escaping to infinity tends to zero.

## Passing from the fluid to the supporting line

For the actual response, on every fixed window $c_1K\le z\le c_2K$ with $0<c_1<c_2$, uniformly for the whole band,

$$
 \log A_k(1/(\nu z))=\log(|\lambda|/\nu)+F_k(z)+O(K^{-2}),
 \qquad F_k(z)=H(z)-k^2/z.
$$

To see the error bound, put $D_0(s)=H_s f$ and
$$
D_{j+1}(s)=\int_0^s H_{s-v}\big((H_v g)D_j(v)\big)\,dv.
$$
Duhamel expansion in the $k$th harmonic gives
$$
P_k=a_k e^{i\theta_k-k^2s}\sum_{j\ge0}(-ik\lambda/\nu)^j\langle D_j\rangle_x.
$$
The even-index terms have odd spatial parity. Both heat-evolved profiles have the same sign on each half-circle by Dirichlet positivity. Thus $D_1\ge0$ and its normalised $L^1$ norm is $M$ by self-adjointness of heat evolution. This also explains the common initial readings. At $s=0$ each derivative of $w$ is a sum of a pure diffusion term with zero $x$ mean and mixed terms containing spatial derivatives (possibly of order zero) of both separated profiles. All mixed terms vanish. For each mode the factor $e^{i\theta_k}$ leaves every modal power unchanged.

In diffusion units the first transport overlap is $M(s)$. Its integrand is comparable to a positive mixture of $v^{-1/2}e^{-b/v}$ with $b$ in a compact positive interval. Integrating twice gives $\int_0^s M(v)\,dv\le C s^2 M(s)$, by substituting $1/v-1/s$ in each integral. Heat contraction then bounds the absolute integrated contribution after $m$ further transports, relative to the first, by $(C\|g\|_\infty|\lambda/\nu| k s^2)^m$. Parity kills odd $m$. The remainder starts at $m=2$ and is $O(K^{-2})$ here. Taking logs and using the relative image bound gives the displayed comparison.

Every bounded-loss time of either response, including all maxima, satisfies $z\sim k/a$ uniformly over the octave. Indeed for $s=b/k$ with $b$ in a compact positive interval, the log response divided by $k$ tends uniformly to $-a^2/b-b$, uniquely maximised at $b=a$. To exclude escapes use $M(s)\le C s$ and the all-time bound $A_k\le|\lambda/\nu| M(s)\exp(-k^2s+|\lambda/\nu|k\|g\|_\infty s)$ from heat contraction. For $ks\to0$ use $\log M(s)\le-a^2/(2s)$ at small $s$. For $ks\to\infty$ the damping dominates. The direct proxy obeys the same localisation since $M_0(s)\le C\sqrt s$. These sequence arguments include varying $k$ in the band.

Consequently the losses relative to each response's own maximum differ by at most $e_K=O(K^{-2})$ on the relevant window. This compares the two maxima even if achieved at different times.

## The same tangent gives both bounds

For any $y,z>0$, write $q=q(z)$. Convexity of $H$ gives

$$
 F_k(y)-F_k(z)\ \ge\
 \frac{(k-qz)^2}{z}-\frac{(k-qy)^2}{y}.
$$

* **Necessary.** At any sample $z$, compare with $y=k/q$. If the sample serves the true mode, $(k-qz)^2\le z(L+e_K)$.
* **Sufficient.** At a proxy maximum $z=z_k$, differentiation gives $k=qz$. Thus the loss at a nearby sample $y$ is at most $(k-qy)^2/y$ for the proxy and at most that plus $e_K$ for the flow.

In the first case the comparison point is free. In the second the reference point is the optimum. The direction of the supporting-line inequality stays the same.

If one sample serves $i\le j$ then
$(j-i)^2\le4z(L+e_K)$. For $KL\to\infty$, divide by $(\sqrt j+\sqrt i)^2\sim4az$ to obtain a maximum span $(1+o(1))\sqrt{L/a}$ in square-root frequency. Enclose the served modes in each such interval, even if there are holes. The largest gap between consecutive $\sqrt k$ is $O(K^{-1/2})=o(\sqrt L)$. Extending each interval by that gap on the right covers the entire range of length $(\sqrt2-1)\sqrt K$. This gives the lower bound.

For the upper bound, place equally spaced samples in $\sqrt y$, covering all $\sqrt{z_k}$, with spacing $(1-\epsilon)\sqrt L/a$ for any fixed $0<\epsilon<1$. At the closest sample,

$$
 \frac{(k-qy)^2}{y}
 =q^2(1+\sqrt{z_k/y})^2(\sqrt{z_k}-\sqrt y)^2
 \le (1+o(1))(1-\epsilon)^2 L.
$$

The error $e_K=o(L)$ fits in the margin. The required range has length $(\sqrt2-1+o(1))\sqrt{K/a}$. Rounding the two ends costs at most two more samples. Let $\epsilon$ decrease after taking the limit.

## At nearly perfect sensitivity

When $\limsup KL<a/8$, $4z(L+e_K)<1$ uniformly at good times for large $K$. Two different integer modes cannot share a sample. Taking one actual maximum per mode suffices even with zero tolerance.

For $KL\to\ell>0$ write $x=k/K$ and $d(x)=\lfloor 2\sqrt{\ell x/a}\rfloor$. Away from arbitrarily small neighbourhoods of the finitely many integer crossings of $2\sqrt{\ell x/a}$, a time can serve at most $1+d(x)$ modes by the span bound. Each sample reaches only a bounded number of consecutive indices in its enclosing interval. Splitting the band at the crossings therefore costs at most a bounded number of boundary indices per cut. This gives the integral as a lower bound after shrinking the excluded neighbourhoods.

For the converse pick any proxy maximiser $z_k$ for each integer $k$. They increase with $k$, by adding the two optimality inequalities for two modes. Put $q_k=k/z_k=q(z_k)$. The sequence is nonincreasing, and $q_K-q_{2K}=o(1)$. Split the retained intervals of constant $d$ into consecutive blocks of size $1+d$, with a bounded leftover at each end. For any fixed $\eta>0$, only $o(K)$ disjoint blocks $[i,j]$ can have $q_i-q_j>\eta/K$, by telescoping. Serve those modes individually.

For every other block choose $y=(i+j)/(2q_i)$. Then for $i\le k\le j$,

$$
 |k-q_k y|\le (j-i)/2+(q_i-q_j)y\le d/2+O(\eta).
$$

Since $y/K=x/a+o(1)$ and $d/2<\sqrt{\ell x/a}$ with a uniform margin away from the crossings, choosing $\eta$ small enough makes $(k-q_k y)^2/y+e_K\le L$. The excluded neighbourhoods can be served individually and then shrunk to zero relative size. This proves the upper bound without assuming a smooth dependence of peak location on wave number.

## Can the fluid trigger the schedule?

In the regime $KL\to\infty$ the uniform grid has a direct implementation. The two low modes give $Y=\log(A_1/A_2)=3s+O(s^4)$ near the start. Indeed the common factor $|\lambda/\nu|M(s)$ cancels and the first relative correction at fixed $k$ is $O(s^4)$. For the derivative, $\langle D_{1+m}\rangle'_x=\langle (H_s g) D_m\rangle_x$ for $m\ge1$. The contraction estimate bounds its magnitude by $\|g\|_\infty(C\|g\|_\infty s^2)^{m-1}M(s)$. Also $M'/M=O(s^{-2})$ by the same positive Gaussian mixture estimate. Hence the differentiated relative series, starting at $m=2$, is bounded by a convergent geometric sum of order $s^2$ for $k=1,2$. Thus $Y'=3+O(s^2)>0$ locally. On the target window,

$$\sqrt{3/Y}=\sqrt z+O(K^{-5/2}).$$

Trigger on descending crossings of equally spaced levels of this quantity. The spacing is much larger than the error. Cover $[\sqrt{K/a},\sqrt{2K/a}]$ with a small fixed fractional padding at both ends and use the spacing above. The padding and spacing margin can be taken arbitrarily small in the asymptotic count. This requires the gap, spectral calibration, ordered monitoring and a latch. It needs neither timestamps nor viscosity. No reading is taken by dividing zero by zero at the initial instant. A common gain cancels in the ratio.

The clock itself needs precision. A uniform absolute error $o(\sqrt L/K^{3/2})$ in $Y$ suffices on the window, provided the correct branch is monitored and crossings are resolved. The target amplitudes also become extremely faint. Monitoring the reference, resolving all the channels and saving many real numbers are separate costs. The calculation assumes physical time and supplies no autonomous law for constructing the reader.

## A competition over openings

Here is one way to make the count matter for selection. Consider $N=K+1$ tasks, each worth one unit for reaching the specified sensitivity. Each distinct opening of a shared instrument costs $c$ units. A reference provider costs $h$ more in total, including monitoring. The rules give no payoff for phase agreement. One independent opening per task returns $N-cN$. One compulsory common opening serving at most $m$ tasks returns $m-c$. A shared schedule serving all tasks in $n$ openings returns $N-cn-h$.

The shared strategy beats both precisely when

$$h<c(N-n),\qquad h+c(n-1)<N-m.$$

At fixed $L>0$, $n=O(\sqrt K)$ and $m=O(\sqrt K)$ by the bounds above. For fixed $0<c<1$ and bounded $h$ both comparisons eventually favour sharing. When every target needs a separate time, there is no saving to pay for the reference. This compares three specified strategies. It does not optimise all partial schedules or account for noise by assigning physical energy to a normalised contrast.

Suppose a team splits opening costs equally but one member bears all of $h$. Independent payoff is $b=1-c$, and savings before the reference cost are $d=c(1-n/N)$ per member. The provider loses against an independent individual while the team wins on average exactly when $d<h<Nd$.

Take equal team sizes, a fraction $f>0$ of teams with one provider and the rest independent. A share $r$ of each team's nonnegative returns makes copies in intact team proportions, and the rest makes individual copies in proportion to private returns. In this deterministic one-generation accounting, the provider's share increases exactly when

$$
 (1-f)(d-h/N)>(1-r)(1-1/N)h.
$$

Indeed its effective return is $r(b+d-h/N)+(1-r)(b+d-h)$, against population mean $b+f(d-h/N)>0$. What happens to ungrouped copies next is unspecified. No persistence across generations or spontaneous assembly is inferred.

Taking the four-opening grid result, $N=25$, $m=8$, $c=1/4$, $h=1/2$, the independent, compulsory and shared returns are $18.75$, $7.75$ and $23.50$. The provider receives $0.46$ against the independent $0.75$. At $f=1/2$ it gains share only for $r>77/96$. These prices and the copying rule are model inputs. The differential timing opportunity comes from the flow.

## Checks and scope

See [environment setup](README.md#reproduce-both-results). Run in this directory with Python 3.10+ and Lean 4.36.0 with mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` on the Lean path.

```sh
lean -j1 -DwarningAsError=true ShearOctave.lean
python3 -B shear_octave.py
python3 -B -c 'from shear_octave import pde; pde(384, 8)'
```

The 18 Lean lemmas check the tangent inequality in both uses, error transfer, spacing and counting inequalities, the affine benchmark and the selection algebra. The heat analysis, limiting count and their combination are written arguments. Lean does not verify a PDE solution here.

For the control $H(z)=-a^2z$, the exact least worst log loss over integer modes $i$ through $j$ is $a(j-i)^2/[2(i+j)]$, attained at $z=(i+j)/(2a)$. The two endpoints certify the lower bound, and interior losses are no larger. Taking the longest feasible prefix repeatedly is optimal because every sample covers an interval of indices and choosing the farthest right endpoint leaves a subset of the remaining tasks. At $a=1$, Python checks 32,720 endpoint cases and compares with 160 independent partition optima. At $K=10^6$ the counts for $L=1,3/(4K),1/K^2$ are 415, 388,890 and 1,000,001. These are exact counts for the control only. A further 6,450 rational comparisons check reproduction accounting.

The [finite-grid solver](shear_peak.py) uses separated smooth bumps, $\delta=\pi/6$, $\lambda/\nu=8$, second differences and fourth-order Runge–Kutta. On each sampled grid up to $s=0.12$ we verify that the qualifying row indices form an interval for each target, then stab the intervals at successive earliest right endpoints. The triggering intervals are disjoint, certifying minimality on that grid for the computed values. As a separate retrospective test, use only ordered low-mode log strengths to estimate each target by $\log A_1+(k^2-1)\log(A_2/A_1)/3$. The resulting schedules meet the actual grid threshold with the same number of shots in all 18 cases. This tests an offline choice, separate from the continuous crossing rule.

| Grid points | Band | Shots at $L=0.1$ | $0.01$ | $0.001$ | Worst mode retained at $0.1$ | Best single shot, worst mode |
|---:|---:|---:|---:|---:|---:|---:|
| 192 | 12–24 | 3 | 7 | 13 | 90.95% | 42.46% |
| 288 | 12–24 | 3 | 7 | 13 | 90.67% | 42.14% |
| 384 | 12–24 | 3 | 7 | 13 | 90.52% | 42.51% |
| 192 | 24–48 | 4 | 13 | 18 | 91.07% | 22.52% |
| 288 | 24–48 | 4 | 12 | 23 | 90.89% | 23.40% |
| 384 | 24–48 | 4 | 12 | 25 | 90.73% | 24.32% |

At $L=0.001$ the fine band's counts change substantially with resolution. No finite-grid count here certifies a continuum optimum. In particular, the apparent advantage at that precision on the coarsest grid disappears on the finest.

The shear is globally smooth, one-way coupled and supplied with independent phase choices initially. The resource being shared is a set of registration occasions. No result here establishes that a singular cascade generates independent phases, that measurement is irreversible, or that individual phase choices require extra spatial dimensions.
