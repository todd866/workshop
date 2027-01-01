# Can a shared clock spread from randomly mixed founders?

[Rotors and energy](CLOCK_RAY_SLIP.md) · [Lean steps](RayNest.lean) · [Reproduction](clock_ray_nest.py) · [Index](README.md)

Two founders can carry the same ability to build a link, pay the same costs and have opposite advantages over neutral inheritance depending on where they start.

| Two builders among 128 sites | Chance their descendants eventually occupy every site |
|---|---:|
| Start in the same local pair | 2.02992–2.02993% |
| Start in separate pairs | 1.08796–1.08797% |
| Neutral inheritance in either arrangement | 1.56250% |

Here 2% of the offspring budget goes to individual settlers. The rest goes to two settlers travelling together. Neither the receiving sites nor the parents check whether two settlers have the same type. Both can descend from one parent.

In the deterministic population model **a rare builder can initially decline and then take over from random mixing**. Which types become neighbours is now a consequence of settlement. We still supply the local nursery, the fraction of single settlers and the ability to copy a trait.

## How power becomes a claim on a site

Use the [two rotors](CLOCK_RAY_SLIP.md) with constant supply amplitude one and maintenance cost $x/10$. A builder carries link strength $x=1$, a nonbuilder $x=0$. Each pair has a fast role F and a slow role S. F expresses its trait and S accepts any link. The following net outputs come from the rotor equations.

| F type | F output | S output | Pair output | Relative motion |
|---|---:|---:|---:|---|
| Nonbuilder | $8/9$ | $24/25$ | $416/225$ | Repeated slips |
| Builder | $2/5$ | $3/2$ | $19/10$ | Approaches a fixed offset |

Building costs F $22/45$ and benefits S by $J=27/50$. The pair gains $D=23/450$. Its rotation is marginally locked. Initial angles can differ. No reward depends on phase. The competition uses these long-run power rates without transients. It does not integrate the rotors during each birth.

Consider $N$ patches of two sites. Use continuous-time replacement with no population-wide birth round. Each source patch contributes rates averaged equally over the two assignments of F and S. Average the event rates **after** computing the offspring distribution for each assignment. Holding a random orientation fixed forever would be a different process.

For one orientation with net outputs $u,v$ and $T=u+v$:

* Single settlers leave at rate $kT$ and replace one uniformly chosen site.
* Two settlers leave together at rate $(1-k)T/2$ and replace one uniformly chosen patch.
* Each settler independently copies the F parent with probability $u/T$ and the S parent otherwise. For a double arrival both draws use the same source and orientation. A source can replace itself.

Thus every unit of power funds one expected site claim per unit time. The two routes cost the same per copy. The expected numbers copied from the two parents per unit time are exactly $u,v$ regardless of $k$. A mixed patch can produce two builders even though no match was requested. The architecture requires neither kin recognition nor a global signal telling parents when to reproduce. It does require fidelity, storage or pooling to fund two claims together, and a rule for targeting sites. There is no added delivery charge in this comparison.

## The evolving neighbourhood

Write $p$ for the fraction of builders and $2m$ for the fraction of patches with one of each type. The patch frequencies are $p-m,2m,1-p-m$ for two, one and zero builders. Define

$$z=p(1-p),\qquad W(p)=208/225+23p/900,\qquad R=96/247.$$

$W$ is mean power per site. The coefficient $R$ comes from the rate of mixed double arrivals from a mixed patch. For each role assignment this rate, before the factor $1-k$, is $(T/2)2uv/T^2=uv/T$. Averaging those two values gives $R$.

The exact conditional drifts of $p,m$ in the finite model are

$$P=\frac{Dz-Jm}{2},\qquad
M=(1-k)(R-W)m+k[2W(z-m)+(1-2p)P].$$

Indeed the incoming builder rate per site is $pW+P$ by counting the three patch types. The outgoing rate for builder sites is $pW$. For double settlements, subtract displaced mixed patches from incoming mixed patches. For singles, a builder hitting a pure nonbuilder patch creates a mixed patch and hitting its nonbuilder site in a mixed patch destroys one. The reverse applies to a nonbuilder. Thus the single contribution before multiplying by $k$ is $(pW+P)(1-p-2m)+((1-p)W-P)(p-2m)$.

Use $\dot p=P,\dot m=M$ for the deterministic population model. This is a separate dynamical system. The drift of a random state need not equal the drift evaluated at its expectation. The triangle $0\le m\le\min(p,1-p)$ is invariant since each missing patch type has only nonnegative inflow. For $0<p<1$ put

$$q=m/z,\qquad d=D/J=23/243.$$

Random pairing has $q=1$, complete clustering $q=0$. Here $1-q$ plays the algebraic role of the formerly supplied assortment parameter and may be negative. The log odds of being a builder obey

$$\frac{d}{dt}\log\frac p{1-p}=\frac{27}{100}(d-q).$$

The right side is bounded since $q\le2$, so an interior frequency stays interior for every finite time. A randomly mixed population initially loses builders for **every** $k$. Subsequent growth requires $q<d$. The rate of mixed neighbourhoods decides whether that can happen.

## Two exact thresholds

The quotient rule gives

$$\dot q=C(p,k)-B(p,q,k)(q-d),$$

$$ C=2kW(1-d)-(1-k)(W-R)d,\qquad
B=2kW+(1-k)(W-R)+(k-q)(1-2p)\frac{27}{100}.$$

Throughout the feasible region $B>1/4$. Indeed $q p,q(1-p)\le1$ give $|q(1-2p)|\le1$, and $W-R-27/100>1/4$. The remaining coefficient of $k$ is positive. $C$ is affine in $p$ and vanishes at $p=0$ and $p=1$ respectively for

$$k_0=\frac{42803}{1455643}\simeq2.94049\%,\qquad
k_1=\frac{63779}{2128699}\simeq2.99615\%.$$

| Fraction of the budget spent on singles | Deterministic outcome for an initially interior frequency |
|---|---|
| $0\le k\le k_0$ | Builders tend to fixation |
| $k_0<k<k_1$ | Both fixation and extinction have basins of attraction |
| $k_1\le k\le1$ | Builders tend to extinction |

**Why the endpoint cases count.** At or below the lower threshold $C<0$ for all interior $p$. While $q\ge d$, the excess $q-d$ falls at least exponentially at rate $1/4$. Even if that lasted forever the total fall in log odds would be at most $4(27/100)(q(0)-d)$. Hence $p$ could not approach zero. Since $p$ is then nonincreasing, it would stay in a compact interior interval where $C$ is strictly negative and bounded away from zero. That forces a crossing. After crossing, $q$ stays below $d$ and $p$ increases. If $p$ approached an interior limit, $C$ would again stay uniformly negative. Bounded $B$ then forces $q$ a fixed distance below $d$ eventually, contradicting bounded log odds. Thus $p\to1$. At and above the upper threshold reverse the inequalities, using the same damping bound. This proves extinction even at $k_1$.

**Between the thresholds.** There is one $p_*$ with $C(p_*,k)=0$. Below it $C>0$ and above it $C<0$. Starting above $p_*$ with $q\le d$ leads to fixation. Starting below it with $q\ge d$ leads to extinction. These regions are invariant and the preceding compact-interval argument applies. At $(p_*,d)$ the linearisation has negative determinant since $\partial_q P=-27z/100$ in the new variables and $\partial_p C<0$. This equilibrium is a saddle. For $k=5609447/188952607$, $p_*=1/2$. Even at the same $p=1/2$, starting just below versus just above $q=d$ sends trajectories to opposite outcomes. The line $p=p_*$ alone does not classify all initial states.

## Finite habitats can reverse the comparison

The opening table uses $N=64$ patches and $k=1/50$. For a single builder the fixation probability is only 0.54460–0.54461%, below its neutral 0.78125%. With no single settlement it rises to 0.87461–0.87462%. The deterministic recovery from low frequency does not guarantee establishment by one founder. Under equal per-site reproductive output the builder fraction is a bounded martingale and fixation probability equals its initial value.

For a check independent of the numerical solver, when $k=0$ and all patches are pure, the count of builder patches moves with down/up ratio $\rho=(416/225)/(19/10)$. Starting from one pure builder patch the fixation probability is $(1-\rho)/(1-\rho^N)$. The computed enclosures contain this value at every tested size.

**Certification.** Count patches carrying zero, one or two builders. There are $(N+1)(N+2)/2$ states. Every transient state has a positive-probability finite path to a homogeneous population. This follows by copying one present type repeatedly, including two identical draws if only double arrivals occur. In the finite chain absorption therefore occurs almost surely. The two boundary values of the fixation function are zero and one. In every other state $i$ the function satisfies

$$\sum_j w_{ij}(f_i-f_j)=0,$$

where $w_{ij}$ are the transition rates scaled by a positive common denominator. A banded floating-point solver proposes a candidate and estimated expected number of jumps. Perturbing the candidate in both directions by a small multiple of this estimate gives trial bounds. The code rounds to integers scaled by $10^{16}$ and checks **strict signed residuals in every transient state with integer arithmetic**. A positive interior maximum of the lower bound minus the true solution contradicts its negative residual. The upper argument is symmetric. No accuracy assumption about the floating-point solver enters the certificate.

## Scope and reproduction

[Lean](RayNest.lean) checks 21 statements covering the power and census algebra, transformation of the drift, damping and threshold signs, the initial decline, and a finite maximum principle for the bounds. The deterministic trajectory proof, construction of the transition graph and link between harmonic values and hitting probabilities are written arguments. Lean does not execute the Python certificates.

[Python](clock_ray_nest.py) checks 220 labelled event enumerations and 4,074 finite conditional drifts. It certifies 20 chains at 2, 8, 16, 32 and 64 patches, each at four single-settlement fractions. Reported interval endpoints are rounded outward. Use Python 3.10 or later and Lean 4.36.0 in a Mathlib checkout.

~~~sh
python3 -B clock_ray_nest.py
lake env lean -j1 -DwarningAsError=true /path/to/RayNest.lean
~~~

The analysis derives neighbourhood composition from local reproduction and dispersal given the settlement rules. It leaves open why evolution would build a nursery or choose a low single-settlement fraction. All clocks are local to a pair. No common phase between distant pairs, origin of time, closed-system attraction or biological history follows from these calculations.
