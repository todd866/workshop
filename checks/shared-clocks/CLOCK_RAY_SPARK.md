# Can local encounters seed a shared phase without a leader?

[Template selection](CLOCK_RAY_FOUNDRY.md) · [Phase copying](CLOCK_RAY_STAMP.md) · [Lean](RaySpark.lean) · [Checks](check_ray_spark.py) · [Index](README.md)

**Yes in an infinite population with a finite number of locally reused contacts.** Start every population with uniform phase settings. In each patch, a fraction of the founding exchanges use the same randomly encountered local setting. After one round the patches mix and that local setting is never supplied again. The resulting phase preference grows almost surely under the mixed gate law below. No synchronized opponent is needed. The winning angle is uniform across repetitions.

There is a cost to waiting for order. In one numerical comparison, a type destined to take over fell to a share of $6.18\times10^{-8}$ first. A million independent draws at that point would have only a 6% chance of including it.

## One distribution, two ways of using it

Keep the forty-wheel families of [RayFoundry](CLOCK_RAY_FOUNDRY.md), including local sign choices, independent fresh speeds, phase copying, finite storage, $T=4,194,304$ local turns and joint exchange probability $1/4\le\lambda\le0.27$. Allocation follows expected net energy. Half of encounters are within type and half are drawn from the whole population. Assume positive initial shares for A and C.

* A uses fresh independent pickups.
* B, optional, is rigid. Its wheels turn at the same rate with fixed relative offsets. Its two outputs have a uniformly distributed initial lag, inherited without error. This removes the old zero-lag reference.
* C carries a two-sum relationship with setting $x$ on a circle. Each assignment begins with uniform settings, independently of the assignment. All patches start with identical distributions.

There are $K\ge1$ patches of equal mass. In each, draw a setting $Y_j$ independently from the initial C population. During the first round only, a fraction $\epsilon\in(0,1]$ of the **within-type joint** C exchanges in that patch use this same relative setting on the partner side. All other pairings are independent. The common angle of the two partner ports can be fresh each time. Only their difference is reused. Each participant sends its own unit through the gates. The reused setting is a boundary condition on transmission, with no repeated credit for the partner's energy.

Pool offspring across patches by energy return. All later encounters mix independently as in RayFoundry. The temporary local reuse and subsequent mixing are supplied. No patch reads another patch's setting and there is no persistent teacher. A rival control draws a fresh uniform setting in every exchange. Its single-encounter distribution is identical, yet the pooled population stays exactly uniform.

## How the signal arises

Let $J(u)=(1+\cos u)/2$. Keep local storage as before. For the joint path let one gate pass $J^2$ and the other $J$ throughout. The earlier model used $J^2$ twice. The difference matters because the single power removes the second harmonic in the averaged joint response.

With uniform relative mounting angle $u$ and setting difference $d$, averaging $J(u)^2J(u-d)$ gives $F+\cos d/8$ with $F=3/16$. This follows by averaging over four quarter turns before integrating. Independent symmetric addition errors bounded by $0.1$ radian change the response to $F(1+2a\cos d)$ where $a=(\mathbb E\cos e)^r/3$. The number $r$ of errors is 80 for C against C, 40 for C against B and zero for B against B. Thus $1/6\le a\le1/3$.

Write
$$Z=K^{-1}\sum_j e^{iY_j}=R e^{i\psi}.$$
The founding multiplier at setting $x$ for assignment $g$ is
$$f_g(x)=f_{0g}+\lambda\epsilon F a R\cos(x-\psi).$$
Here $a$ is the C against C coefficient. The factor two cancels the half within-type probability. The constant $f_{0g}$ includes costs, recovery and local return. The population calculation uses the sum of local outputs. Nobody computes $Z$.

A uniform density weighted by this multiplier and copied with [RayStamp's centred errors](CLOCK_RAY_STAMP.md) is a pure cosine perturbation about $\psi$. Count $t=0$ immediately after this founding step. With $\rho\ge1-1/65536$ the first copying multiplier, its cosine moment obeys
$$\epsilon R/86 \le m_{g,0}=\rho\lambda\epsilon F a R/(2 f_{0g})\le 27\epsilon R/400.$$
All mean net returns lie between $1/8$ and $1/3$. For the lower bound even B's single-gate local routes alone give $(1-\lambda)(7/8)(61/256)>1/8$. For C use the local bound below and the full debit. For the upper bound use local return at most $39/128$, joint return at most $5/16$ and credit at most the debit.

The last independent unit vector would have to hit one specified point to cancel the rest, an event of probability zero. Rotating all contacts rotates the sum, so no angle is preferred before the draw. Independence gives $\mathbb E R^2=1/K$. Conditional on all but the last contact, the event $R\le u/K$ places that last vector in a disk of radius $0<u<1$. Its arc has angular half-width at most $\arcsin u$, by resolving the vector perpendicular to the disk centre. Consequently $\Pr(R\le u/K)\le\arcsin(u)/\pi\le u/2$.

## Growth and competition after the contacts disappear

Take $\psi$ as angular origin for the proof. The C densities are even and decreasing in angular distance from it. B starts uniform. Write $m$ for the pooled C cosine moment and $s$ for the smallest C assignment moment. Joint fitness is affine increasing in cosine. For a C recipient its slope is at least $\lambda F(1+p_C)a m\ge m/256$, where $p_C$ is its type's share. The B term is nonnegative because the B density stays centred as well. The centred copying averages preserve this class. The [variance estimate](CLOCK_RAY_PASS.md) and [minimum comparison](RayFoundry.lean) therefore give
$$s_{t+1}\ge(1-1/65536)s_t[1+3(1-s_t)^2/512].$$
Up to $0.9$ the growth factor is at least $G=1+1/25000$. Above that threshold the lower bound stays at least $0.9$. With $K=1000$ and $\epsilon=0.01$, for example, $R>0.1/K$ with probability at least 95%. The lower bound then suffices within 500,000 further generations, since $G^{1000}\ge1.04$ and $1.04^{500}(0.01)(0.1)/(86K)>0.9$. This is a conservative mathematical bound.

Once $m\ge0.9$, two independent C settings have expected cosine difference $m^2\ge0.81$. The pooled C relative joint premium is at least $2(1/2)(1/6)m^2\ge27/200$. Write $\mu$ for the common local ceiling in [RayLoop](CLOCK_RAY_LOOP.md). A gets at most $\mu$ locally, B gets at most $\mu-(7/8)(17/256)$, and C gets at least $\mu-1/2048$. Even ignoring C's recovered energy, its net advantages over A and B are at least
$$\lambda(3/16)(27/200)-109/20000-1/2048,$$
$$(1-\lambda)(7/8)(17/256)-\lambda(5/16-3/16)-109/20000-1/2048.$$
Both exceed $1/3000$, so the two rival-to-C ratios contract. C tends to full share. The argument also works with B absent.

**A common sense of rotation is optional for this phase result.** With the original common direction, the pointwise wiring comparison in RayFoundry still holds. With independent fair directions, condition on the sign vector of raw speeds and reflect the corresponding coordinates and fields. This changes the template signs and leaves local storage unchanged, so the same uniform local bounds apply. Every template then ties. For any nonempty split the two sums generically turn at a common nonzero rate and the individual rates have rank 39 over the rationals. The two all-on-one-side templates have stationary sums and total C fraction $2/2^{40}$ under equal shares and neutral wiring. The result selects a relative phase across families. It does not make their speeds equal.

## Why the order of limits matters

Let $M_t$ be the largest of all C assignment moments and the B moment when present. A recipient's fitness slope is at most $(0.27/8)M_t$. With cosine variance at most one, mean return at least $1/8$ and copying multiplier at most one, $M_{t+1}\le1.27M_t$. Thus
$$M_t\le (27/400)\epsilon (1.27)^t R.$$

Let $P(K,t)=\Pr(s_t\ge0.9)$. The previous bounds give
$$1-\frac{0.9\cdot86K}{\epsilon G^t}\ \le P(K,t)\le
\frac{[(27/400)\epsilon(1.27)^t]^2}{0.9^2K}.$$
For the lower bound use the small-disk estimate when its argument is below one, otherwise the stated inequality is trivial. The upper bound uses the second moment of $R$. Hence
$$\lim_{K\to\infty}\lim_{t\to\infty}P(K,t)=1,\qquad
\lim_{t\to\infty}\lim_{K\to\infty}P(K,t)=0.$$
An arbitrarily large finite set of shared local contacts can leave enough of a fluctuation to grow. Taking the perfectly averaged population first removes it.

## A finite settlement can miss the eventual winner

While $M_t\le1/4$, the C premium is at most $\lambda M_t^2/8$. A's local loss from $\mu$ is at most $3/(8T)$ by the [Fourier window estimate](CLOCK_RAY_LOOP.md) without projection. Conditional on the pilot and all but one nonzero-index receiver, the absolute slope is at least $1/2$, so each extra window contributes at most $3/T$ before weighting. With recovery at most $1/1000$ the return of C is therefore at least $1/500$ **below** A. Its odds against A shrink by a factor at most $497/500$ per generation.

Fix a generation $t$ and sample $N$ independent sites once from that generation. With $D_t=(27/400)\epsilon(1.27)^t$, the probability that any earlier moment exceeded $1/4$ is bounded by $16D_t^2/K$, using the same $R$ for all earlier steps. If none did, C share is at most $O_0(497/500)^t$, where $O_0$ is the ratio C to A just after founding and is independent of the sampled angles. Thus
$$\Pr(\text{at least one C})\le 16D_t^2/K+N O_0(497/500)^t.$$
For fixed $N$ this can be made arbitrarily small by choosing $t$ large enough and then $K$ sufficiently large. This is a single settlement draw from infinite-population dynamics. Repeated finite reproduction would be a different stochastic process.

A numerical comparison uses one representative C class, $\lambda=0.26$, initial A/B/C shares $0.495,0.495,0.01$, errors of either sign at $0.1$ radian, and the adverse local endpoints with $\mu$ replaced by $39/128$ and no recovery credit. These are comparison payoffs, not a simulation of every random route. With $\epsilon=0.01$ and $R=0.02$ the following occurred, counting the founding update as generation one.

| Event | Generation | C share |
|---|---:|---:|
| Lowest share | 639 | $6.18\times10^{-8}$ |
| First moment reaches 0.9 | 733 | $1.18\times10^{-7}$ |
| Intermediate check | 1,000 | $5.02\times10^{-6}$ |
| First share above 99% | 1,772 | above 0.99 |

At the minimum, one million independent draws include C with probability about 0.0599. Fresh independent contacts throughout, or exact cancellation, give zero cosine moment and no recovery in the control runs.

## Does the original gate work?

For two patches with the original $J^2,J^2$ joint gates, let $d$ be the shorter separation and $c=\cos(d/2)$. Around their midpoint the two harmonics have coefficients proportional to $a c$ and $b(2c^2-1)$, with $b/a\le1/16$ since the addition errors are symmetric and bounded by $0.1$. The founding density is increasing in cosine if $4c\ge|2c^2-1|$, equivalently $c\ge(\sqrt6-2)/2$. For both centred populations the contribution from the other has nonnegative mean premium since each second moment has magnitude bounded by its own first moment and the first coefficient dominates the second. This gives the same positive seed and the previous [two-harmonic growth and payoff proof](CLOCK_RAY_FOUNDRY.md), now with B initially uniform and then centred. The sufficient event has probability $2\arccos((\sqrt6-2)/2)/\pi\simeq85.57\%$. The remaining cases are undecided by this test.

## Scope and verification

[RaySpark.lean](RaySpark.lean) checks the four-angle identity, null cancellation for a product law with a singleton-null final term, scalar bounds, conditional growth, the two ordered limits given the probability bounds, and settlement inequalities. The experiment-to-measure reduction, angular integration, small-disk probability, population recurrence and wiring application are written mathematics. [The script](check_ray_spark.py) checks the gates, probability constants, threshold direction and five finite-horizon comparisons. The recurrence keeps all Fourier orders able to affect the first moment by the horizon, using floating-point arithmetic.

~~~sh
lake env lean -j1 -DwarningAsError=true RaySpark.lean
python3 -B check_ray_spark.py
~~~

Use Lean 4.36.0 with Mathlib and Python 3.10 or later. Reusing a contact across a patch is a real source of correlation. Its formation, distribution and cost are unresolved. This is an infinite population in a random initial environment, with given reproduction order and hardware. It does not derive chronology or prove finite-population survival.
