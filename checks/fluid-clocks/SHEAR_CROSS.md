# Can selection find a timing signal when the sensors change gain?

[Lean calculations](ShearCross.lean) · [Interval certificate](shear_cross.py) · [Population proof used here](SHEAR_RELAY.md) · [Reproduction](README.md#reproduce-the-results)

Two sensors watch opposite sides of a moving fluid. One might be twice as sensitive as the other. Both might receive some of the other side's signal. The channels can change between encounters. A controller can sample each channel twice, once when the fluid is released and again at the end of a circuit.

**Competition for work selects a comparison that cancels the uniform motion even when the sensors disagree.** The winning rule multiplies the first reading of each channel by the last reading of the other and takes the difference. Geometrically this is the signed area spanned by the two readings. A common linear change of sensors multiplies the area by a single number, the determinant.

That number's sign matters. In this example, always ignoring the signal beats acting on it when the channel order is a fair coin toss. For a single corrective founder in an otherwise silent population, the break-even probability of keeping the orientation tends to **51.18%**. This is a threshold for expected reproductive advantage under a specified load and actuation cost. It is neither a minimum signal accuracy for all controllers nor a probability of eventual takeover.

## What can evolve?

Use the [two-stroke work contest](SHEAR_RELAY.md#two-independent-contacts) with $\gamma=1/2$, $a=1/16$, $\beta=9/500$, diffusivity $n^{-4}$ and first duration $L=n\pm1/4$ with equal probabilities. Each stroke starts with a uniform profile. The two terminal velocities $u,v$ are measured at angles zero and $\pi$. This comparison holds those locations fixed. The earlier [placement problem](SHEAR_PAIR.md) considered different competitors.

Write the two records as column vectors

$$
(x,y)^\top=T(1,1)^\top,\qquad (X,Y)^\top=T(u,v)^\top .
$$

Both founders in an encounter share $T$. Pick one of the following matrices uniformly, independently of the duration. With probability $1-p$ swap its **columns** before both readings.

$$
T_1=\begin{pmatrix}1&0\\0&1/2\end{pmatrix},\quad
T_2=\begin{pmatrix}1/2&0\\0&1\end{pmatrix},\quad
T_3=\begin{pmatrix}1&1/4\\1/4&1\end{pmatrix}.
$$

There are two ordered slots. Each independently holds zero or one of the four products $xX,xY,yX,yY$ with either sign. Codes 1 through 4 give the positive products in this order, 5 through 8 the negatives. Use the same arithmetic unit for both slots. For the sum $P$ of the two terms, the fractional command is $d=(\mathrm e/16)P$. A multiply-add $z\mapsto z+s xY$ is reversible if its inputs and sign are kept. This claim concerns the arithmetic only. It assigns no zero-energy implementation to the sampler or actuator.

Each founder receives the expected work from the two strokes, less $\beta d^2$ for its own command. The second duration is $D=L(1+(d+\tilde d)/2)$ with partner command $\tilde d$. As before, reproduction uses exponential weights, a uniformly chosen different partner in expectation and a uniformly chosen replacement. An edit redraws one random slot uniformly. The score never checks a sign, a product, or a target time.

## Why the signed area survives

At large $n$ the final sample is $\mathrm e^{-1}(x,y)+O(1/n)$. Any response leaving a fixed signal there eventually costs more than the available improvement in work. Look first at **all real bilinear rules**

$$P=A xX+B' xY+C yX+D' yY.$$

To cancel that background under all three sensor settings requires

$$A x^2+(B'+C)xy+D' y^2=0$$

at the three input directions $(4,2),(2,4),(5,5)$, rescaled by four. These three distinct slopes force $A=D'=0$ and $B'=-C$. Two directions alone would allow $2xX-5xY+2yY$. Thus the surviving response is proportional to

$$yX-xY=\det(T)(u-v).$$

This identity works for every common real two-by-two matrix. It can also be read as a norm-preserving change of basis after normalising the reference vector, since the squared dot product plus the squared area is the product of the two squared lengths. A singular sensor matrix makes the area vanish.

Among the 81 slot pairs, nine implement silence, two give $yX-xY$, two its negative, and 68 leak some background. The finite contest selects among these 81 rules. It does not optimise over a continuum of arbitrarily small leakage coefficients.

## Selection and invasion

Write $E=\exp(-2)$, $B=E/(8\pi^2 n^2)$ and $g=|\det T|\in\{1/2,1/2,15/16\}$ with the three entries equally weighted. Let $\rho=2p-1$. For the 13 cancelling rules label the positive area, silence and negative area by $j=1,0,-1$. Against a cancelling partner $k$, the surplus over the uncorrected return in units of $B$ tends to

$$\rho\,\mathbb E_g\sin\!\left(ag(j+k)/2\right)-C_0j^2,\qquad
C_0=\frac{\beta a^2}{2E\gamma^2}\mathbb E_g g^2.$$

Indeed the [terminal profile and energy expansion](SHEAR_PAIR.md#the-fluid-provides-a-local-signal) apply with effective gain $j\det T$ multiplying the original command. At the two quarter-turn offsets the cosine improvement is the same sine for either offset. Reversing orientation changes its sign and leaves squared cost unchanged. The convergence is uniform on the finite contest.

For a single positive-area founder facing $M-1$ silent founders the mutual encounter contributes no difference in shared work. Its limiting advantage in units of $B$ is

$$\frac{M-2}{M-1}\rho A_0-C_0,\qquad A_0=\mathbb E_g\sin(ag/2).$$

As $M,n\to\infty$ the break-even point is $(1+C_0/A_0)/2\simeq0.51183324$. At finite $n$ let $f,r$ be the exact rare score differences for preserved and reversed orientation. When $f>0>r$ the positive rule wins exactly for $p>-r/(f-r)$. At $p=1/2$ a silent rule beats either responder against any common cancelling opponent for sufficiently large $n$. For $p<1/2$ the roles of the two signs exchange.

## Does the population find the rule?

Take $p\ge3/4$. The following margins put the contest under the [ongoing-mutation proof](SHEAR_RELAY.md#crossing-the-valley).

* All rules satisfy $|d|\le(2\mathrm e/16)(5/4)^2<0.54$ by the maximum principle. The score range is below three. For large $n$ the bound tightens to $|d|\le 2(5/4)^2/16+O(1/n)$, so every second duration lies between $n/2$ and $2n$. The spread of shared work is eventually at most $10B$.
* Each leaking rule has $|P(x,y,x,y)|\ge1/4$ in at least one sensor setting, by the integer enumeration in Lean. Hence $|d|\ge1/128$ there eventually. The mean cost is at least $\beta/(3\cdot128^2)>3\cdot10^{-7}$. Every cancelling rule beats every leaking rule by at least $b=10^{-7}$ for large $n$.
* A positive-area rule gains at least $\rho\,\mathbb E_g[g]\,a\cos(a)/2>0.007$ in limiting shared surplus against each common cancelling opponent compared with either alternative. This follows from the minimum derivative of sine on $[-a,a]$. The cost is below $0.0012$ in the same units. Take $M\ge12$ and at most $\alpha=10^{-5}$ leaking founders. Removing the mutual encounter and allowing for all leaking opponents leaves margin at least $s=B/1000$ since $(10/11-1/90000)0.007-10/90000-0.0012>0.001$.
* From any leaking pair, one of the 18 edits cancels the retained term. Every changed first edit from empty leaks. From anywhere the edits setting slot one to 3 and slot two to 6 produce a positive-area rule. Each specified edit has probability $\eta/18$ per birth, at least the $\eta/26$ used in the previous proof. Its weight ratio bound of 32 still applies.

Thus for $M=n^3$, $n$ a sufficiently large multiple of 200 and $\eta=s/64$, the mean time from any state to at least three quarters positive-area founders with fewer than $\alpha/2$ leaking is $O(n^{10})$ births. A strict majority then persists for $\lfloor\exp(c n)\rfloor$ births with probability tending to one for $0<c<E/(8\pi^2\cdot1000\cdot32)$. Requiring each mutant to fix or die out before the next proposal instead takes at least $\exp(b(M-1))$ proposals on average just to leave empty. The two results concern different mutation protocols.

## What precision has been gained?

With preserved orientation and two positive-area founders, write the current turn error as $z$ with $|z|\le1/4$. The next error is

$$z'=z-ag\sin(2\pi z)/(2\pi)+O(z^2/n+n^{-3}).$$

The leading absolute contraction factor is at most $157/160$ since $g\ge1/2$ and $\sin(2\pi z)/(2\pi z)\ge3/5$. Even if the matrix changes arbitrarily between strokes, while retaining positive determinant between $1/2$ and 1 and bounded entries, the [repeated correction estimate](SHEAR_PAIR.md#does-the-selected-pair-actually-correct-timing) therefore still reaches $O(n^{-3/2})$ error after $O(\log n)$ fresh strokes with additive command errors $O(n^{-5/2})$. This deployment statement assumes positive orientation at every correction. The reproductive result at $p=3/4$ does not guarantee that property.

There is a different vulnerability. Suppose the matrix at the second sample is $T'$ and the terminal velocities are both $u$. Let $(x',y')^\top=T'(1,1)^\top$. Then the area is $u(yx'-xy')$. A fixed change in the **direction** of the sensor response to a uniform input can therefore restore the original error. A common rescaling alone leaves this term zero. Similarly, unequal weights on the two products can leak the background. The model trades accurate absolute sensor calibration for stability across two readings and a shared arithmetic operation. It still requires the timing band, a uniform reference, sampling events, powered feedback, and an inheritance rule.

## Finite evidence and proof boundary

Run `python3 -B shear_cross.py` alongside [shear_relay.py](shear_relay.py). The script checks $81^2$ ordered pairs, three matrices, two orientations and two offsets, or 78,732 cases. At $n=20000$ the conservative bounds in units of $B$ are

| Probability of preserving orientation | Verified comparison |
|---|---|
| 100% | Positive area gains over 0.0200 in shared work against each common cancelling partner |
| 75% | The same gain exceeds 0.00995 |
| 50% | Silence earns over 0.00034 more after costs against each common cancelling partner |

Positive-area cost is below 0.00048 in the first two rows. At $M=10^{19}$ the finite rare break-even probability lies between 50.5% and 52%. This very large population is a bound check. It gives no practical estimate of waiting times.

The [interval calculation](SHEAR_RELAY.md#a-finite-check-at-positive-diffusivity) needs adjusted error allowances. The two start readings and the absolute row sums of $T$ are at most $5/4$. The terminal sample error before mixing is at most $8.5\delta$, so the command error is at most $2(\mathrm e/16)(5/4)^2\,8.5\delta<5\delta$. Cost error is below $\delta$. Both durations exceed $0.4L$, so the work derivative bound $2/D$ costs at most $25\delta$ for the duration shift. Adding the $19\delta$ fixed-duration allowance gives $44\delta$. All comparison bounds include these allowances. The proof of the allowances is analytical.

The 20 Lean declarations check the discrete cases, bilinear uniqueness, change of sensors, scalar margins, mutation steps, rare threshold and contraction inequality. Transport, the expected-score limit and the population argument are written mathematics. No unforced flow, self-assembly of the sampling apparatus, or matrix multiplication exponent is derived here.
