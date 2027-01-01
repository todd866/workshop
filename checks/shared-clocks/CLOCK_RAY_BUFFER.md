# Can a synchronised population seed the shared clock that displaces it?

[Two running clocks](CLOCK_RAY_TREE.md) · [Copying](CLOCK_RAY_PASS.md) · [Lean](RayBuffer.lean) · [Checks](check_ray_buffer.py) · [Index](README.md)

**Yes, in a three-way competition with finite storage.** A group of identical rotors gives a population of diverse rotors its first shared phase preference through energy exchange. The diverse population can then maintain that preference while the identical group disappears. Removing the identical group at the start leaves the diverse population stuck at uniformity.

The difference comes from two uses of the same gate. Two gates in series favour agreement. A store with limited capacity favours taking several different samples of the available energy. When every wheel runs in step, one wheel always sees the same opening at each turn of another.

## Contest and budgets

Each family has 40 rotors of unit inertia. In every trial it receives one unit of incident energy. With probability $\lambda\in[1/4,3/10]$ the unit takes the joint route, and otherwise it takes the local route. The gate passes $H(u)=((1+\cos u)/2)^2$ in either case.

| Type | Motion | Two joint outputs |
|---|---|---|
| A | Independent starting phases and unprojected rates | Two distinct wheels |
| B | All wheels identical, with uniform common phase across families | Two distinct wheels |
| C | Diverse wheels on one alternating phase plane | Odd and even sums, each formed by 19 additions |

Use independent raw speeds $v_i$ uniform on $[1,2]$ for A and C. Scale the raw vector to kinetic energy $1/1000$. B starts with this same kinetic energy. For C the matched impact of [RayTree](CLOCK_RAY_TREE.md) projects the scaled rates onto the plane normal to $g=(1,-1,\ldots,1,-1)$. In raw units $w=v-g(g\cdot v)/40$. Reflection of the incoming normal component when required by [RayPass](CLOCK_RAY_PASS.md) leaves the projection and energy unchanged. Conditional on setting $x=g\cdot\theta$, the prepared angles are uniform on that phase plane, independently of the projected rates. The two sums turn together at half the total rotor speed. Generic C families retain 39 rationally independent frequencies.

Charge C $1/200$ every trial, even when only the local route runs. This covers $38/10000$ for the additions, a debit of the entire incoming kinetic budget $1/1000$ including any normal transfer, and $1/5000$ for upkeep. Give A and B full recovery of their kinetic budgets and zero overhead. These are deliberately asymmetric accounting assumptions. The upkeep allowance is stipulated. We have no engineering bound on construction, provisioning resting sliders, reset, friction, loading or counting. Returns are per trial, with no claim of superiority per unit of time.

## Why finite storage matters

Draw two different wheel indices $i,j$ uniformly. At each of $N=2048$ successive crossings of a mark by wheel $i$, offer wheel $j$ a packet of size $1/N$. Its opening relative to an independent uniform field direction is $H$. Hold that direction fixed for the trial. Use the unprojected rates for A and the common rate for B. The local origin is random and there is no external sampling period. The store holds up to a uniform independent capacity on $[0,1]$ without emptying during the trial. For total delivery $X$, averaging the retained amount over capacity gives $U(X)=X-X^2/2$.

For $r=w_j/w_i$ and uniform initial angle $u$ relative to the field,

$$X=N^{-1}\sum_{s=0}^{N-1}H(u+2\pi sr),\qquad D_N(t)=N^{-1}\sum_{s=0}^{N-1}e^{2\pi ist}.$$

The Fourier weights of $H$ at $0,1,2$ are $6/16,4/16,1/16$, with equal negative partners. Orthogonality gives $\mathbb E X=3/8$ and

$$\mathbb E U(X)=L-\tfrac12\left(|D_N(r)|^2/8+|D_N(2r)|^2/128\right),\qquad L=39/128.$$

B repeats one opening, so its local return is $L-17/256$. Fixed offsets between equal-rate wheels do not remove this local penalty. Their joint behaviour could differ from B's.

For C, $1/2\le w_i,w_j\le5/2$. Fix all raw rates except $v_j$. The ratio has derivative $((39/40)w_i-dw_j)/w_i^2\ge1/3$, where $d=-g_i g_j/40$. The overall rescaling cancels. Thus its density is at most 3 on $[1/5,5]$, at most 15 after reduction modulo one. The same bounds hold for A directly from $v_j/v_i$. As the integral of $|D_N(kt)|^2$ over a unit interval is $1/N$ for nonzero integer $k$, **both A and C earn between $L-1/2048$ and $L$ locally**, averaged over fresh rates. This holds at every C setting. The transmission protocol's choice of sign cannot bias this calculation. Rates are redrawn independently of settings and reproduction uses pooled expected returns.

## How B starts the bias

On the joint route use the two serial gates of RayTree, each comparing corresponding outputs across two families. Each side sends its own unit. With probability $1/2$ draw an independent partner of the same type and otherwise draw from the population. This supplies encounters by type, with no matching on phase. Allocation of offspring is proportional to expected net return. Type is inherited. C settings use the RayPass one-exact, one-shifted transfer rule with 512 equally spaced stops and an independent random rack orientation.

Write $F=9/64$. Encounters involving A return $F$ before costs. B meeting B gives $35/128$. For two C families the mean at phase difference $d$ is $F(1+2a\cos d+2b\cos 2d)$. For C meeting B use $d=x$ and coefficients $\alpha,\beta$ instead. B's two outputs always coincide, giving a reference at zero difference even though its absolute phase is random.

Using independent symmetric readout errors $e$ bounded by $0.1$ radian per addition as in RayTree, the coefficients are $(\tfrac49(\mathbb E\cos e)^k,\tfrac1{36}(\mathbb E\cos 2e)^k)$, with $k=76$ for C against C and $k=38$ for C against B. Both pairs lie in $[2/9,4/9]\times[0,1/36]$.

Denote population shares by $p_A,p_B,p_C$. For a C family set $q=(1+p_C)/2$ and $s=p_B/2$. With $z=\cos x$, $m=\mathbb E z$ and $t=\mathbb E\cos 2x$ within C, the multiplier before normalisation is

$$f(z)=(1-\lambda)L_C+\lambda F[1+2(qam+s\alpha)z+2(qbt+s\beta)(2z^2-1)]-1/200.$$

Here $L_C$ denotes its mean local return. All expected net returns are positive and bounded above by $1/3$. Normalise the density weighted by $f$ and then apply the two-copy rule. The copying factor for the first moment is $\rho=(1+\sin(h)/h)/2\ge1-1/65536$, where $h=2\pi/512$.

From **exactly uniform** C settings, $m=t=0$. The next moment is

$$m'=\rho\,\lambda F s\alpha/\mathbb E f.$$

It is positive whenever B has positive share. The population needs no common absolute phase. The symmetry-breaking input is the pre-existing equality of B's outputs. This is a transfer of organisation between types, not creation of a reference from total symmetry.

## Why the preference persists and C takes over

The density stays even and decreasing with angular distance from zero. As in [RayPass](CLOCK_RAY_PASS.md), such a density has $|t|\le m$ and $\operatorname{Var}(z)\ge(1-m)^2/2$. The C contribution to the secant slope of $f$ is at least $\lambda Fq(2a-8b)m\ge m/256$. The B contribution is nonnegative even as B becomes rare. Weighting by this increasing function and averaging the shifted copy over a centred arc preserve the density class.

Using the independent-copy covariance identity,

$$m'=\rho\big(m+\operatorname{Cov}(z,f)/\mathbb E f\big)
\ge (1-1/65536)m[1+3(1-m)^2/512].$$

Below $0.9$ the right side grows by a factor at least $1+1/25000$. Above $0.9$ it stays at least $0.9$. Count from the first positive moment. In finitely many generations the C mean joint premium relative to $F$ is then at least $2qam^2\ge9/50$, since the omitted terms $2qbt^2$ and $2s(\alpha m+\beta t)$ are nonnegative. The mean returns obey

$$W_A\le(1-\lambda)L+\lambda F,\qquad W_B\le(1-\lambda)(L-17/256)+\lambda(35/128),$$
$$W_C\ge(1-\lambda)(L-1/2048)+\lambda F(1+9/50)-1/200.$$

Throughout the stated interval C beats both by **more than $1/1300$** per trial. Each rival's ratio to C therefore contracts according to $p_i'/p_C'\le(499/500)p_i/p_C$. The C share tends to one from any positive initial C and B shares in this infinite population. The bias can take a long time to grow. Finite populations can lose a rare type first.

## Controls and limits

* Remove B and retain A and C with uniform C settings. The uniform law remains exact, C earns no joint premium and A wins on cost. Complete isolation by type also removes B's contribution to the seed.
* With unlimited local storage all three earn $3/8$ locally. In internally matched encounters, B then matches the gross joint ceiling with no wiring cost. The previous advantage proof fails. The numerical mixed-population control below also reverses.
* **One fundamental frequency can suffice.** Take the 40 distinct integer rates 100 through 139. Give each parity class ten complementary pairs summing to 239. The two sums agree. For every ordered pair, neither $r$ nor $2r$ is an integer, so the geometric sum bound gives $|D_N(kr)|\le139/(2N)$ for $k=1,2$. The local loss is below $1/2048$ again. This alternative rate law retains the useful return with only one rationally independent frequency. The model rewards sampling different openings over a finite interval. It cannot certify high dynamical dimension from performance.
* The contact geometry, wiring, finite store, encounter opportunities, inherited types and generation order are supplied. The economic advantage is conditional on these resources and costs. No global clock or origin of chronology follows from the calculation.

## Checks

[RayBuffer.lean](RayBuffer.lean) checks 19 lemmas. They include the derivative bound, conditional seed and moment inequalities, eventual threshold crossing, the margins and convergence of C share given the scalar update assumptions. The physical interpretation, angular integrals, density argument and reduction to those assumptions are written mathematics.

[The script](check_ray_buffer.py) checks rational margins, ten direct angle averages and all 1,560 ordered pairs in the commensurate control. Nine numerical scenarios compare 96 and 160 cosine modes over 800 generations, using local endpoint bounds favourable to A and unfavourable to C, with addition errors of either sign at 0.1 radian. At $\lambda=0.275$ starting from 49.5% A, 49.5% B and 1% C with uniform settings, the first C moment is about 0.01383 and final C share exceeds 99%. Substituting A for all B or making storage unlimited sends the final C share below 0.01%. These are numerical controls using bounding payoffs, separate from the convergence proof.

Run here with Lean 4.36.0 and Mathlib and Python 3.10 or later with assertions enabled.

~~~sh
lake env lean -j1 -DwarningAsError=true RayBuffer.lean
python3 -B check_ray_buffer.py
~~~
