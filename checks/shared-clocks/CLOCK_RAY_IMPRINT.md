# Can a population copy a relationship that no smaller group retains?

[Passive contact model](CLOCK_RAY_SPREAD.md) · [Frequency drift](CLOCK_RAY_TUNE.md) · [Lean steps](RayImprint.lean) · [Numerical checks](clock_ray_imprint.py) · [Index](README.md)

Consider three rings of oscillators joined by passive springs. The middle ring begins with a pattern of relative phases. The two outer rings begin almost silent. Every site can have a different natural frequency. Can the same collective relationship survive in all three rings?

**Yes, for a prepared family in the contact model.** For each even $n\ge4$ there is a choice of $3n$ distinct frequencies. After a brief exchange, each ring can retain an $n$-body phase relation while exploring an $(n-1)$-dimensional torus. In the free motion, the long-time joint phase distribution of every proper subset is uniform, for either sign of the relation. The whole ring distinguishes the signs. For 64 oscillators in a ring, this leaves 63 independent phase directions.

There are two different claims here. The high-dimensional object is the set of motions compatible with a relation. The example transmits the value of one collective constraint, to finite accuracy. The wiring and available frequencies already support that type of motion. **There is no attraction to the selected relation.** A nearby error in its phase persists. The model also does not copy the energy or create independent new information.

[Triplet locking](https://pubmed.ncbi.nlm.nih.gov/23767595/) and [experiments with nonidentical metronomes](https://www.nature.com/articles/srep17008) illustrate how a collective phase combination can be ordered while pairs are asynchronous. Here the question is how a relation can reach two recipients via the same forces that transfer energy.

## What each ring retains

Write $z_j$ for a complex number of modulus one. Let $\sigma_j=(-1)^j$ for $j=0,\ldots,n-1$. The collective coordinate is

$$C(z)=\prod_{j\ {\rm even}} z_j \prod_{j\ {\rm odd}}\overline{z_j}.$$

A uniform change of phase cancels. No site serves as the reference. For a four-site example the angle is $\theta_0-\theta_1+\theta_2-\theta_3$. Choose any first $n-1$ phases and set the last to give $C(z)=+1$ or $-1$. With independent uniform first phases, every proper subset has the same uniform law for either sign. Indeed an omitted coordinate can always be solved for uniquely, and the missing phase enters with coefficient of absolute value one. More generally the transfer estimate works for any value of $C$ on the circle.

For each row $r$ arrange that the only integer relations on the free frequencies $\omega_{rj}$ are multiples of $\sigma$. For example, for each row independently choose the first $n-1$ frequencies in a sufficiently small open interval about the same positive frequency. Set the last to the alternating sum of those choices. Choosing the interval sufficiently narrow keeps that sum in the allowed band. Except for a countable union of hyperplanes the first frequencies are rationally independent and all $3n$ frequencies are distinct. The last is an integer linear combination with no zero coefficient. Every relation in a row must therefore be a multiple of $\sigma$.

Once incoming packets cease and gates are inactive, each nonzero normalised bound phase moves as $z_j(t)=z_j(0)\exp(-i\omega_{rj}t)$. The relation stays fixed. A Fourier character indexed by $k\in\mathbb Z^n$ then averages to zero unless $k\cdot\omega_r=0$, by integration of a single exponential. The remaining characters are powers of $C$. These are precisely the Fourier averages of uniform measure on the torus $C=C(z(0))$, parametrised by the first $n-1$ phases. Approximation by trigonometric polynomials gives the uniform long-time law there, and the orbit is dense since every relative open set has positive measure. This is the continuous-flow version of the [torus closure criterion](https://encyclopediaofmath.org/wiki/Kronecker_theorem).

Every nonconstant character supported on fewer than $n$ sites averages to zero. Thus every proper subset sees independent uniform **phases under long-time averaging**. This statement excludes amplitudes, the transfer transient and observations with an external phase reference. It gives no estimate for the time required to explore the torus. Extremely close frequencies can require very long observation.

## The physical model and its limit

Each site is one [pair of unequal endpoint oscillators](CLOCK_RAY_CATCH.md) with a bound mode and dispersive chains. Couple nearest neighbours within each ring. Connect each middle site to the corresponding site of each outer ring. All edges use the same difference spring of relative stiffness one, and the local one-sided stops remain in place. The graph is connected. The one-to-one connections across the rows are supplied. There is no device measuring or writing a phase during exchange.

Use the random single-site packets and scaled encounter variable of [RaySpread](CLOCK_RAY_SPREAD.md). With $N=3n$, reference seed amplitude $\varepsilon$, average gap $3L/2$ and $\Delta s=2\beta\varepsilon^{3/2}/N$, choose each bound frequency as

$$\omega_{rj}=\Omega+\delta_{rj}\frac{\Delta s}{3L/2},\qquad |\delta_{rj}|\le1/4.$$

The alternating relation can be imposed directly on each row of offsets. For offsets with only that integer relation, all but countably many positive gap scales give the required frequency ranks. Each shift is realised by a small change in the pair's internal stiffness as in [RayTune](CLOCK_RAY_TUNE.md). The available frequency band shrinks with the gap and seed limits. This is a major qualification.

For each fixed finite graph take long packet separations first, then small seeds, on a compact interval of $s$. The complex bound coefficients in the common rotating frame satisfy the limiting equations

$$u_v'=-i\left[\delta_v u_v+\tfrac12 P(u_v)+\sum_{w\sim v}P(u_v-u_w)\right],
\qquad P(a)=a|a|^{3/2}.$$

The earlier contact calculation only needs a bounded set of coefficients. Each site contributes its local term, both ends contribute to every edge, and each independent gap adds its common random normalised duration times the vector of frequency offsets. Its centred part has second moment of order $(\Delta s)^2$ for the fixed graph. The earlier finite-interval averaging proof therefore applies with the corresponding diagonal drift. As before, opposite edge terms and the local rotations conserve $\sum |u_v|^2$. That sum is now approximately $n$ instead of one. No uniform limit in network size is used.

## Transfer estimate

Let $a_j$ denote middle coefficients, $b_j$ the coefficients in either outer ring. Initially $|a_j-z_j|\le\eta$ and $|b_j|\le\eta$. Background motion in the receivers can have arbitrary phases. For $s\le1/200$ and $\eta\le10^{-5}$,

$$|a_j(s)-z_j|\le\eta+19s,\qquad
 |b_j(s)+i s z_j|\le\eta(1+12s)+40s^2.$$

In the second estimate the target is $-is z_j$, a quarter turn common to every receiving site. To verify the estimates, work until a middle displacement from its initial target or an outer magnitude reaches $1/10$. In this region the speeds are bounded respectively by

$$1.1/4+1.1^{5/2}/2+2(2.2)^{5/2}+2(1.2)^{5/2}<19,$$
$$0.1/4+0.1^{5/2}/2+2(0.2)^{5/2}+1.2^{5/2}<2.$$

Integration prevents exit over the interval. The operator norm of the derivative of $P$ is $(5/2)|a|^{3/2}$, at most $3.3$ on the disk of radius $1.2$. Compare the transverse term $P(b_j-a_j)$ with $P(-z_j)=-z_j$. The remaining terms are bounded using $|P(v)|\le|v|$ on the unit disk. This gives

$$|b_j'+i z_j|\le3.3(21s+2\eta)+4.75(2s+\eta)\le80s+12\eta.$$

Integration proves the claim. A control with all transverse edges removed leaves initially silent recipients silent.

## A bound for the whole population

End the packet train at scaled time $s=1/(1000n)$, with $\eta\le s^2$. Allow an additional absolute error up to $s^2$ per coefficient. The estimate gives errors at most $43s$ at the source and $43s^2$ at each receiver. Divide the receiver coefficients by $s$ for the analysis. Every coefficient is within $43s$ of its intended unit phase, up to a common rotation of the row. All remain nonzero. For $|a|=1$ and $x\ne0$,

$$\left|x/|x|-a\right|\le 2|x-a|.$$

Conjugation preserves the error. A telescoping product of unit factors has error at most the sum of their errors. Thus in **each** row

$$|C_{\rm out}-C_{\rm in}|\le 86ns=0.086<0.1.$$

Opposite signs therefore remain at least 1.8 apart across preparations. No special choice of the source phases beyond the desired product entered the bound. With a fixed background allowance for a chosen $s$, the same estimates give a window of possible stopping points by continuity. Ending the packet supply is external. How a system could do this autonomously remains open.

For each fixed $n$, rounding to an encounter index and random finite-train deviations can share the extra error allowance by convergence in probability in the stated order of limits. Subsequent persistence concerns the free bound modes. The outgoing continuous component disperses locally. The free phase argument uses the actual distinct frequencies of a finite preparation, before replacing any frequencies by a common limit. Exact persistence needs exact balance. A frequency error with signed sum $\rho$ rotates $C$ by $-\rho t$, even if each component error is tiny.

The cost is visible. The two weak copies have amplitudes of order $1/n$ relative to the source sites. The sufficient absolute error budget here scales as $1/n^2$ in normalised coefficients. The model supplies a large number of packets, matching geometry and the resonant frequency constraint. It does not show that a random substrate selects this organisation. A change of initial collective phase survives indefinitely under free motion since a common rotation preserves separation. The torus is invariant and neutrally stable, with no attraction to the encoded value.

## A simpler comparison with a local reference

For a different use of the same estimates, put one internal reference at the first site of a ring of length $m+1\ge3$. Encode $m$ relative phases from $1,i,-1,-i$. For $1/400\le s\le1/200$, background up to $10^{-5}$ and extra error up to $s/25$, the source and both scaled receivers have per-site error at most $1/4$ after allowing an arbitrary common rotation per row. Multiplying by the conjugate of the row's reference gives error at most $9/16$, less than half the minimum symbol separation $\sqrt2$. Nearest-symbol decoding therefore works for all $4^m$ words in all three rows. This is a snapshot result with a reference, weaker in correlation order than the collective construction.

## What was checked

[RayImprint.lean](RayImprint.lean) checks 17 steps. These include the scalar error budgets, the complex nearest-symbol decoder for arbitrary word length, the finite product bound, the cancellation of signed phase drift and preservation of distance under rotation. The mechanics, differential inequalities, averaging limit and torus argument are written proofs.

In a Mathlib project using Lean 4.36.0, run

```sh
lake env lean -j1 -DwarningAsError=true RayImprint.lean
python3 -B clock_ray_imprint.py
```

[The numerical checks](clock_ray_imprint.py) integrate the averaged equations at two resolutions for the collective example. They use distinct square-root offsets, perturb both the initial states and the final readings, and apply independent common rotations to the rows. Across 24 sign trials at each of 4, 6, 8, 16, 32 and 64 sites per row the largest observed error in $C$ was below 0.0012. The script checks the deliberate phase-slip control, enumerates short integer relations for 4, 6 and 8 sites, and checks the separate anchored decoder on all 256 four-symbol words at both ends of its time window. These tests cover neither a full chain simulation nor experimental evidence of an origin of life.
