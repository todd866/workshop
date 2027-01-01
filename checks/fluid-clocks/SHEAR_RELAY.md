# Can a timing circuit evolve if its first contact always hurts?

[Lean checks](ShearRelay.lean) · [Finite certificate](shear_relay.py) · [Earlier contact model](SHEAR_PAIR.md) · [Reproduction](README.md#reproduce-the-results)

A single contact reads mostly the steady motion of the fluid. It drives the actuator even when the timing error is small. A second contact with opposite sign cancels that background. The surviving difference tells the actuator which way to correct the timing.

**Requiring the first contact to spread on its own gives an exponential wait. Allowing a second edit in a short-lived lineage gives a polynomial upper bound on the mean time to a corrective majority.** Both contests use the same 169 controllers, one-slot changes and work formula. Neither scores the contacts against a desired circuit.

This route across a fitness valley is known as [stochastic tunnelling](https://pubmed.ncbi.nlm.nih.gov/15082570/). The calculation here derives the disadvantage, the useful two-contact response and the margins for its persistence from a specific transport load. It permits competing faulty controllers throughout the population. It does not estimate how often real fluids or organisms use this route.

## Result

Let $n$ be the large nominal period in turns, $M=n^3$ the number of founders, and take $n$ divisible by 200 for integer thresholds. The mutation probability per birth is proportional to $n^{-2}$ as specified below. Either of two slot orderings implements the same winning response.

| Rule for introducing changes | Bound for sufficiently large $n$ |
|---|---|
| Resolve each proposal by extinction or fixation before the next | From empty, mean proposals to the first changed resident at least $\exp(10^{-5}(M-1))$ |
| Allow one edit at each birth with probability $\eta$ | From any population, mean births to at least 75% winners with fewer than 0.0005% unbalanced founders is $O(n^{10})$ |
| Continue those same births and edits | From that first success, the probability of keeping more than half winners for $\lfloor\exp(c n)\rfloor$ births tends to one for a specified $c>0$ |

The first count omits all births spent resolving proposals. The polynomial bound is deliberately loose. Neither count measures elapsed fluid time. At any fixed size the process with ongoing mutation can lose the response again.

## Two independent contacts

Use the [periodic transport equation](SHEAR_TRIM.md) on a unit ring. For a stroke of duration $D$ start a fresh profile at one and evolve

$$
r_t+r_\xi=\delta r_{\xi\xi}-(1+\gamma\cos(2\pi\xi))r/D,\qquad
Y(D)=1-\langle r(D)^2\rangle-2\delta\int_0^D\langle r_\xi^2\rangle\,dt.
$$

Here $Y$ is work delivered to the drag, brackets are spatial averages, $\delta=n^{-4}$ and $\gamma=1/2$. First run $L=n+x$ with $x=\pm1/4$ equally likely. Both partners experience the same offset. A slot is off (code 0), positive at one of six sites (1 through 6), or negative at one of those sites (7 through 12). The angles are $\alpha_j=\phi+j\pi/3$ for $j=0,\ldots,5$ and $|\phi|\le\pi/12$. Numbering starts nearest the load maximum for analysis only.

Write the signs as $\sigma,\tau\in\{-1,0,1\}$ and the terminal samples as $r_i,r_j$. For $a=1/16$ the fractional command is

$$d=h(\sigma r_i+\tau r_j),\qquad h=\frac{a\,\mathrm e}{2\gamma}=\mathrm e/16.$$

A partner with command $\tilde d$ shares the next duration $D=L(1+(d+\tilde d)/2)$. Each receives the common work $Y(L)+Y(D)$ and pays $\beta d^2$ for its own actuation, $\beta=9/500$. A founder's score is its expectation over offsets and a uniformly chosen different partner. Reproductive weight is the exponential of this score. All scores have range less than three since $0\le Y\le1$ and $|d|\le\mathrm e/8$. The weight ratio is less than 32.

The mixing step alone has an explicit reversible implementation. Put $p=h\sigma$, $q=h\tau$, $w=-\sqrt{1-p^2-q^2}$ and $v=(p,q,w-1)$. The reflection

$$X\longmapsto X-v(v\cdot X)/(1-w)$$

preserves squared norm and is its own inverse. Applied to $(r_i,r_j,0)$ it puts $d$ in the third component. This requires retaining all three outputs. The preparation of samples, resetting, actuation and reproduction are separate assumptions.

A change randomly chooses either slot and redraws it uniformly from all 13 codes, including its old code. The two slots can attach anywhere and independently choose their signs. There are 73 balanced forms with $\sigma+\tau=0$ including empty, and 96 unbalanced forms. The winners are $(1,10)$ and $(10,1)$, both positive at site 0 and negative at site 3.

## Why the work favours that response

Set $E=\exp(-2)$, $B=E/(8\pi^2n^2)$, $b=\alpha=10^{-5}$, $s=B/1000$. Write $u$ for the unbalanced fraction and $z$ for the winner fraction. For $M\ge12$ and all sufficiently large $n$ we use two uniform score gaps.

1. Every balanced form beats every unbalanced form by at least $b$.
2. Whenever $u\le\alpha$, every winner beats every nonwinner by at least $s$.

For the first, with $\theta=2\pi x$, $H=(\sin\theta,1-\cos\theta)$ and $e_i=(\cos\alpha_i,\sin\alpha_i)$, the [terminal solution](SHEAR_TRIM.md#a-signed-signal-in-the-fixed-frame) gives

$$r_i=\mathrm e^{-1}\exp[-\gamma(e_i\cdot H)/(2\pi L)]+O(n^{-4}).$$

Thus $d=a(\sigma+\tau)+O(n^{-1})$. Every unbalanced form eventually has $|d|\ge1/32$ and pays at least $1/60000$, whereas a balanced form pays $O(n^{-2})$. All second durations lie between $n/2$ and $2n$. Uniformly on this range, expansion of the inviscid harmonic and the diffusion bound below give

$$1-E-Y(D)=E\gamma^2\sin^2(\pi D)/(\pi^2D^2)+O(n^{-3}).$$

The spread of second returns is at most $10B$ eventually. This proves the first gap. It also explains a constraint on the design. With any fixed nonzero mismatch between the two opposing gain magnitudes, the residual command has a nonzero limit. For bounded gains keeping durations comparable to $n$, that pair eventually loses to empty.

For the second gap, represent a balanced pair by $v=(e_i-e_j)/2$ ordered positive then negative, and empty by a coincident pair. Against a balanced partner $w$, the [two-contact calculation](SHEAR_PAIR.md#why-local-movement-finds-the-pair) gives limiting shared surplus over the uncorrected return in units of $B$,

$$W((v+w)/2),\qquad W(y)=\mathbb E[\cos(\theta-a y\cdot H)-\cos\theta].$$

Here $\nabla W(0)=(a,0)$ and the Hessian has norm at most $a^2$ since $\mathbb E[HH^\top]=I$. On the unit disk the gradient differs from its central value by at most $a^2$. Move either contact one site toward its winning location. Then $\Delta v_1>1/8$ and $|\Delta v|=1/2$, giving a gain of at least $3a/64$. Telescope these comparisons from any losing balanced form. The path compares scores and imposes no restriction on mutations. The limiting private cost divided by $B$ is at most $\beta a^2/(2E\gamma^2)<0.0012$.

Consequently for large $n$ the winner gains at least $0.0029B$ against each shared balanced opponent and pays at most $0.0012B$. Compare two founders. Their mutual shared work cancels and $(M-2)/(M-1)\ge10/11$ of the comparison remains. At most $1/90000$ of the denominator consists of unbalanced common opponents. Thus the advantage divided by $B$ is at least

$$(10/11-1/90000)0.0029-10/90000-0.0012>0.001.$$

Against an unbalanced rival the first gap suffices. The same winning pair [contracts timing errors](SHEAR_PAIR.md#does-the-selected-pair-actually-correct-timing) when used with another winner. In a direct encounter with an empty controller the winner actually earns less than its partner by its private cost.

## Crossing the valley

Choose a parent by its weight and replace a uniformly chosen founder, possibly the parent. In the first protocol an edited copy of the resident starts at count one and there are no more edits until absorption. Every nontrivial edit from empty is unbalanced. With $i$ mutants, let $d_i$ be mutant minus resident score. The ratio of down to up probabilities is $\exp(-d_i)$. Solving the nearest-neighbour hitting recurrence by differencing gives fixation probability

$$\left(\sum_{j=0}^{M-1}\exp\left(-\sum_{i=1}^j d_i\right)\right)^{-1}\le\exp(-b(M-1)).$$

Each failed proposal restores empty. This proves the waiting bound even before a useful pair can form.

For ongoing mutation, independently at each birth edit the child with probability $\eta=s/64$. More generally use $0<\eta\le\min(s/32,b\alpha/32,1/8)$ in the finite bounds below. Take $M$ divisible by 400000.

**Drift.** If a group at fraction $p$ beats every outsider by score at least $d\in[0,1]$, the chance $q$ of selecting its parent satisfies

$$q\ge p(1+d)/(1+dp),\qquad q-p\ge(d/2)p(1-p).$$

For $z\le3/4$ and $u\le\alpha$ the winner child probability is at least $(1-\eta)q\ge z+(s/4)z(1-z)$. For the unbalanced group the parent probability instead satisfies $q\le u-(b/2)u(1-u)$. Every unbalanced form has at least one of the 26 edits restoring balance. Thus for $u\ge\alpha/4$ the unbalanced child probability $v$ obeys

$$u-v\ge u-[(1-\eta/26)q+\eta(1-q)]\ge (b/4)u(1-u)+\eta u/26\ge\eta\alpha/104.$$

Here $\eta\le bu/8$. Expected change in a count is child probability minus current fraction. Summing stopped expected decreases in the unbalanced count bounds the mean time to $u\le\alpha/4$ by $104M/(\eta\alpha)$ from any state.

**Escape bound.** If child probability is at least $p+d p(1-p)$ for a desirable count $K=Mp$ with $0<d\le1$, down probability is at most $r=1-d/2$ times up probability. Hence $r^K$ is a supermartingale in that corridor. Starting one step below its top, the chance of descending the full width $w$ before returning to the top is at most $r^{w-1}$. Stop also at any loss of the assumptions and at a finite time, then take the time limit. Up to $H$ births there are at most $H$ possible starts of such an excursion. The bound holds conditionally at each start without independence.

**Acquisition.** After returning to $u\le\alpha/4$, stop at $u\ge\alpha/2$ (failure takes precedence) or $z\ge3/4$ (success). Use the winner count as potential, frozen on success and raised to $M$ on failure. Its expected increment is nonnegative. At any positive winner count before stopping the one-birth drift is at least $s/(16M)$. At zero consider just two births.

* Set the first slot of the first child to 1 with probability $\eta/26$.
* That child becomes the next parent with probability at least $1/(32M)$.
* Set the second slot of its child to 10 with probability $\eta/26$.

The path produces a winner unless stopping has already given the potential at least one. Thus the two-birth drift from any unfinished state is at least $D_0=\eta^2/(21632M)$. Summing at even times up to a finite cutoff and then taking the limit gives mean stopping time at most $2M/D_0$ births. This argument never requires a single-contact lineage to take over.

Set $H=1+\lfloor8M/D_0\rfloor$. Timeout probability is at most $1/4$. Applying the escape bound to the balanced count, the chance of reaching $u\ge\alpha/2$ by then is at most

$$H(1-b/8)^{\alpha M/4-1}.$$

When this is at most $1/4$, each attempt succeeds with conditional probability at least half. Return and retry on failure or timeout. The mean acquisition time is at most $2(104M/(\eta\alpha)+H)$, which is $O(n^{10})$ for the stated schedules.

**Retention.** From success, over the next $T$ births, the chance of reaching $u\ge\alpha$ or dropping to at most half winners is bounded by

$$T(1-b/8)^{\alpha M/2-1}+T(1-s/8)^{M/4-1}.$$

Use the two corridors in order, stopping the winner estimate if the first corridor fails. For $M=n^3$ take $T=\lfloor\exp(c n)\rfloor$ with $0<c<E/(8\pi^2\cdot1000\cdot32)$. Both terms vanish. The acquisition timeout estimate also applies eventually since its polynomial factor is dominated by the exponential in $M$.

## A finite check at positive diffusivity

The [Python certificate](shear_relay.py) checks both score margins at $n=20000$, $\phi=0$ for all 28,561 ordered encounters. Rounded outwards, the shared work gain is at least $0.00770B$ against balanced partners, winner cost at most $0.00105B$, and balanced advantage over unbalanced greater than $0.000070$. The code uses integer intervals throughout the comparisons.

For reproducibility, the inviscid return relative to $1-E$ equals

$$-E\sum_{k\ge1}\frac{t^k}{(k!)^2},\qquad t=\frac{1-\cos(2\pi D)}{8\pi^2D^2}.$$

Expand the squared terminal exponential in the two opposite harmonics and keep equal powers under averaging. The script encloses $\pi$ by Machin's formula, bounds the exponential and cosine Taylor tails and encloses the series after four terms. The positive-diffusion error uses the following deterministic allowances.

* The [profile and energy bounds](SHEAR_TRIM.md) give sample error at most $8.5\delta$ and work error at fixed duration at most $17\delta+8\gamma^2\delta/D\le19\delta$.
* Command error is at most $3\delta$ and cost error at most $\delta$ since both command magnitudes are at most $\mathrm e/8$. The duration shift is at most $3L\delta$.
* Both durations exceed $L/2$. Differentiating the inviscid terminal harmonic gives exponent derivative at most $\gamma/D+\gamma/(\pi D^2)$, hence work derivative at most $2/D$. Duration error costs at most $12\delta$ more. In total allow $31\delta$ for shared return and $\delta$ for private cost. The first return cancels.

For a deliberately large finite example take $M=10^{19}$ and $\eta$ equal to the certified lower endpoint of $B$ divided by 64000. This uses the general bounds independently of the asymptotic schedule. They give mean acquisition below $10^{76}$ births and retention probability above 99% for $10^{200}$ births, compared with at least $\exp(9\cdot10^{13})$ sequential proposals. These inequalities exhibit a nonempty regime. They do not give a practical waiting-time prediction.

## Scope

Run `python3 -B shear_relay.py` and follow the [Lean instructions](README.md#reproduce-the-results). The 20 Lean declarations cover finite controller counts and edits, the reflection, scalar score and drift inequalities, a one-step exponential bound and finite telescoping. The transport, stopping and asymptotic arguments are written proofs. The interval code checks one parameter choice conditional on the analytical error bounds.

The population discovers where to sample and which signs to combine. Equal gain magnitudes, access to the same load, two slots, powered feedback, reset profiles, the initial timing band, expected-score reproduction and the edit law are supplied. The selected response corrects the error of a supplied period. This leaves open how a period, a reliable physical actuator and an inherited gain standard could arise together. The result gives no matrix arithmetic exponent or autonomous clock in an unforced fluid.
