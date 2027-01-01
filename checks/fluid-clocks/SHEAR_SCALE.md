# Can competition select the matrix side as well as the phase width?

[Lean steps](ShearScale.lean) · [Reproduction code](shear_scale.py) · [Contact and phase model](SHEAR_LOOP.md) · [R1 shear construction](https://github.com/todd866/nine-fourths/blob/722da13ac6eb6cf0e12391ff0fb7a421cfb3c145/docs/papers/pulse-r1/PHASE_ROWS.md)

**Yes in a two-stage competition.** Put all competitors in the same environment. Accessing more sites increases the probability of intercepting a useful relationship. Each relay adds uncertainty to its phase. Charge for input edges at one stage of reproduction and for coarse addresses at the other. With the assumptions below, every design within a fixed positive fraction of the best return has

$$N\asymp R,\qquad d\asymp R^{1/4},\qquad (N/d)^3\asymp R^{9/4}\asymp N^{9/4}.$$

Here $N$ is the side chosen by a receiver, $d$ its digit width, and $R=1/(4\pi^2\nu)$ a rescaled inverse viscosity. The choices include arbitrary finite numbers of readings. A competitive design needs at least order $R^{3/4}$ readings. A design with that many readings suffices for a constant fraction of the optimum.

**Shared timing survives much less precise inheritance than a tuned phase table.** Even if every job redraws the three probe positions and all reading times, two banks using the same draws can keep a constant fraction of ideal output. Under independent, identically distributed timing on the two sides, with no shared index-dependent timing signal, that fraction is at most $1/d^3$. In this comparison neither side needs a periodic schedule. Sharing the draws is supplied as an available physical connection.

These results concern the return on a noisy load. They give no general matrix operation count or proof that a passive fluid evolves a receiver. In particular, the winning receiver need not give the exact product.

## What changes when competitors choose their sizes?

In [ShearLoop](SHEAR_LOOP.md) every competitor had the same side. Comparing the rescaled scores there across different sides would give the wrong incentives. Instead use **one** world with $L\ge R\ge16$ sites per bank. One uniformly random triangle per job carries a sign correlation $\gamma>0$ as in that note. Everyone sees the same law. A device attaches to $N$ sites per bank, $1\le N\le L$, without knowing the active sites. The chance it encloses the whole triangle is $(N/L)^3$. Each closed monomial it can use has unconditional mean $\gamma/L^3$. Every other channel has mean zero.

Give a circuit covering $N$ sites a path of $N$ relays. Each relay multiplies one bank's signal by a common phase. Use independent wrapped Gaussian increments of variance $2/R$ in radians before wrapping. Their first Fourier coefficient is $e^{-1/R}$, also the decay of the unit harmonic under diffusion on a unit circle with viscosity $\nu$ for one unit. The path thus attenuates the **mean** by $e^{-N/R}$ while preserving power. A rotation is invertible given its increment. Fresh random inputs, the relation between phase variance and viscosity, and one hop per site are premises. The receiver has no pilot revealing the rotations. Damping the amplitude deterministically would fail here because a free gain could undo it.

Use the same three-array trilinear channels, arbitrary incoming wiring, common real gain $g$ and positive weights of sum one as in ShearLoop. Write $N=bd$, $B=b^3$, $D=d^3$. Let $\rho$ be the correctly wired fraction. Let $F,G$ be the $H$ by $D$ row and column phase tables, with independently selectable positions and offsets. Put

$$a_N=\gamma e^{-N/R}/L^3,\qquad C=F^*\operatorname{diag}(p)G,\qquad X=(g/a_N)C.$$

The reduction in squared mismatch to the unit load is

$$J=1-\mathbb E|1-U|^2=a_N^2 B\,W,\qquad
W=2\rho\operatorname{Re}\operatorname{tr}X-\|X\|_F^2.$$

The sign calculation is unchanged. Every trilinear term contains the rotated bank once, so the common random phase leaves the second moment unchanged. Average over the apparatus too for random designs independent of the signs and of the relay errors. Define $q=\max(0,\mathbb E W)/D$. Completing the square gives $0\le q\le1$. Unit quality requires the complete matched response. Fractional quality measures load improvement, not a probability of correctly multiplying matrices.

## Two stages with different scarce resources

Take an infinite population with faithful inheritance of the device rule. In one habitat a successful unit needs input edges. In the other it needs coarse addresses. Set mean descendant weights proportional to $[J]_+/N^2$ and $[J]_+/B$ respectively, where $[J]_+$ uses the job average. The factor of three for three arrays is common. On returning to the first habitat the relative weights multiply. Equivalently, two successive proportional selection steps multiply the initial odds of two lineages by their score ratio. No stage pays for a particular size, period or phase.

Dropping only factors **common across sizes**, the product is

$$S=N e^{-4N/R} d^3 q^2.$$

This assumes comparable completed jobs, with no extra waiting penalty per relay or charge per reading. It assumes the two different population bottlenecks recur. It is a model of selection under differential resource use, with no derivation of the physical cost of reproduction. The result also holds for any fixed number $j$ of edge stages and $l$ of address stages with $j>l/2>0$, as shown below.

## Why extra readings and large gain cannot evade the bound

For a single job use the R1 unit shear over $[0,T]$ with positive integer wave number $k$. At a probe position $y_i\in[0,1]$ the phase in turns is $\theta_i+k t y_i$. Use the floor $e^{-4/3}$, so

$$k^2(T+T^3/3)\le4R/3,\qquad kT\le2\sqrt R.$$

Allow any times in the window, including irregular or repeated readings. Both banks are fixed within a job. Their positions, offsets, weights and schedules may vary across jobs. The source is a prescribed shear with amplitude normalisation above the floor.

1. **Gain is bounded for any positive return.** Since $\|X-\rho I\|_F^2\le D$, the zero-digit entry has modulus at most $1+\sqrt D\le2D$. This entry is $g/a_N$ because the zero digit always contributes one. Jobs of negative return already satisfy the desired upper bound.
2. **Approximate one bank.** Remove the unit offset factor in each column of $F$. Each remaining entry is $\exp(iw t)$ with $|wt|\le 6\pi d kT\le12\pi d\sqrt R$. Put $p_0=\lceil256d\sqrt R\rceil$. The Taylor polynomial through degree $p_0-1$ has rank at most $p_0$ as a table, since each term separates the slot and digit indices. The integral remainder along the real axis is at most $|wt|^{p_0}/p_0!\le(e|wt|/p_0)^{p_0}\le2^{-p_0}$. Restore the column offsets. Positive normalised weights and unit entries in $G$ give an approximation $Y$ to $X$ of rank at most $p_0$ with entrywise error at most $2D\,2^{-p_0}\le1/D$, using $d\le2^d$.
3. **Convert approximation to return.** For $E=X-Y$ we have $|\operatorname{tr} E|\le1$ and $\|E\|_F^2\le1$. Use $\|Y\|_F^2\le2\|X\|_F^2+2\|E\|_F^2$ and complete the square on the range of $Y$. This gives $W\le 2\operatorname{rank}Y+3$. Separately, projecting onto the range of $X$ gives $W\le\operatorname{rank}X\le H$.

Averaging yields

$$q\le\min\{1,517\sqrt R/d^2,\mathbb E H/D\}.$$

This estimate does not assume orthogonal rows, identical banks, fixed gain or a limit on sample count. The constant is deliberately loose.

## Why both scales are selected

Set $u=R^{1/4}$, $x=N/R$, $v=d/u$. The dimensionless score is

$$S/R^{7/4}=x e^{-4x} v^3 q^2.$$

Take $d=\lfloor u\rfloor$, $N=d\lfloor R/d\rfloor$. These choices have $1/2\le x,v\le1$. The exact Fourier schedule with $k=d^2$, positions $(1,1/d,1/d^2)$, $D$ readings at $j/D$ starting at zero and equal weights fits the floor. Correct wiring and $g=a_N$ give $q=1$. Thus the best score divided by $R^{7/4}$ is at least $e^{-4}/16$.

For any fixed positive fraction of that benchmark, $x$ and $v$ must each stay bounded above and away from zero. Indeed $x e^{-4x}$ vanishes at both ends and $v^3q^2\le\min(v^3,517^2/v)$ does too. Their product is bounded, so the benchmark itself earns a fixed fraction of the supremum. The same argument keeps $q$ bounded below and forces $\mathbb E H\gtrsim D$. Finally $B/R^{9/4}=(x/v)^3$.

With $j,l$ stages as above, the two variable factors become $x^j e^{-2(j+l)x}$ and $v^{3l}q^{j+l}$. The latter has large-$v$ bound proportional to $v^{l-2j}$. This proves sufficiency over a range of stage ratios. Failure of that bound to decay at the endpoint does not prove failure of selection.

## Sharing an event without inheriting its time

Use the benchmark sizes and wave number. Draw the three positions uniformly and independently on $[0,1]$ anew for each job. The two banks use the same probes. Read at $H=D$ independent uniform times on $[0,1]$, shared across banks. All weights are equal and all contacts correct. No ordering of these samples affects the output. The common trigger and window are given. This experiment tests the value of sharing them.

Since $F=G$, $\operatorname{tr} C=D$. Conditional on the positions let $A$ be the squared Frobenius norm of the mean single-row outer product. Counting equal and unequal sample pairs gives

$$\mathbb E_t\|C\|_F^2=D^2/H+(1-1/H)A.$$

The $D$ diagonal terms in $A$ are one. For two different digits with difference $z$, the term is $\operatorname{sinc}^2(k z\cdot y)$ with $\operatorname{sinc}(x)=\sin(\pi x)/(\pi x)$ and value one at zero. Integrate first over a position where $|z_i|=s=\|z\|_\infty$. The bound $\operatorname{sinc}^2(x)\le\min(1,1/x^2)$ gives at most $4/(ks)$. There are $24s^2+2$ possible differences on that shell, each occurring at most $D$ times. Since $\sum_{s=1}^{d-1}(24s^2+2)/s\le13d^2$, the mean power is at most $54D$. Taking $g=a_N/54$ gives **$q\ge1/54$**, uniformly in size.

Now let the banks draw their times independently from fixed distributions identical across slots. Keep their settings fixed conditional on the job, with weights and gain chosen before these draws. They can still use the same positions. Then $\mathbb E_t C$ is one outer product, of rank at most one. Concavity of the quadratic return gives $\mathbb E_t W(X)\le W(\mathbb E_t X)\le1$. Thus **$q\le1/D$**, regardless of sample count. A common slot-dependent schedule would invalidate this control.

The independent class has $d^3q^2\le1$ and hence $S\le R$. The shared random design has $S\ge e^{-4}R^{7/4}/(16\cdot54^2)$. For sufficiently large $R$ it increases its odds from any positive initial share against every such independent resident. Even a fixed multiplicative cost for sharing, bounded away from total loss, preserves the asymptotic advantage. This is invasion by an available trait. We do not derive its first appearance, a common oscillator frequency, or an arrow of time.

For comparison, on the tuned Fourier ladder, uniform random times with replacement give $A=D$ and optimised $q=D/(2D-1)$ at $H=D$. Independent times give $q=1/(D^2+D-1)$ with correct wiring and optimal fixed gain. Shared irregular timing loses accuracy relative to perfect scheduling, but it keeps an order-one share of the signal.

## What can reverse the result?

* With only the input-edge stage, width one already achieves the best quality at every side. With only the address stage, holding the fine design fixed at its best wiring favours the smallest possible side $N=d$.
* Replace the path of $N$ relays by $N^\alpha$ units of diffusion exposure, $\alpha>0$. The side factor becomes $N e^{-4 N^\alpha/R}$. Its continuous maximum for fixed fine settings is $(R/(4\alpha))^{1/\alpha}$, subject to available sites and divisibility. The linear law comes from the transport geometry and noise assumption. Additional waiting costs, separate pilots or different path lengths require new accounting.
* This family still uses a spatially unbounded background shear. The wave number of the benchmark scales as $\sqrt R$. Its length scale differs from the Kolmogorov length. A repeated cycle of competitive habitats is imposed. Nothing here derives a cost in generations for discovering a continuous speed, an exact multiplication algorithm, a preferred clock from reversible dynamics alone or a universal exponent.

## Reproduction and limits

Run the [Workshop checks](README.md#reproduce-the-results). The 24 Lean statements include the projector, gain, approximation and size inequalities, the conditional two-resource bound and the random-sample arithmetic. The physical model, Taylor approximation and rank construction, probabilistic expectations, shell integral and asymptotic deductions are written arguments. The formal checks use supplied hypotheses where those arguments enter.

The finite contest fixes $R=L=16$, $k=4$, zero offsets and $H$ equal readings at $j/H$ starting at zero. It considers all exact splits with $N\le16$, correct coarse wiring, optimised scalar gain and all independent triples of integer rates from zero through four per bank. Exact residue matching gives the cross table. The rank bound skips widths unable to win, and rational bounds for the exponential certify comparisons.

| $H$ | Rate pairs evaluated across widths | Winning $N$ | Winning $d$ | Quality | Ties |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 31,250 | 4 | 2 | 1/2 | 66 |
| 8 | 31,250 | 4 | 2 | 1 | 12 |
| 16 | 46,875 | 4 | 2 | 1 | 12 |
| 32 | 62,500 | 4 | 4 | 4/11 | 6 |

At 32 readings the winner sacrifices accuracy for fewer addresses. The product of resource returns does not enforce exact multiplication. The program also checks a four-channel random-time example by enumeration. The final probe averages use 512 seeded draws at each width and floating-point integration of the time factor by its sine formula. They illustrate the written bound and have no role in the proof.
