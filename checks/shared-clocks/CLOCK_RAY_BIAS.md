# Does a clock have to start over after every encounter?

[Contact model](CLOCK_RAY_MEND.md) · [Lean](RayBias.lean) · [Run the checks](check_ray_bias.py) · [Index](README.md)

When each link has a better chance of keeping its setting if less energy escapes, a ring develops a small preference for wiring that can carry a common rate. How much does it matter that the motion itself continues between trials?

**At 16 sites a fresh drive every two-matching pass keeps the bias below $10^{-15}$ for any number of passes. On a single drive the bias exceeds $0.00037$ after a sufficient finite number of passes.** The local rule, initial speed distribution and order of contacts can be identical. Even the fresh-drive control remembers all the wiring. The reported bias is twice the excess compatible fraction over one half.

More generally, for a running ring with $n\ge4$, write $P$ for the product of the link signs and $m=\mathbb E P$. For independent fair initial signs the final bias satisfies

$$\boxed{\frac{1}{84n}\le m_\infty\le\frac{44}{45n}}.$$

The full-ring correlation is of order $1/n$ even though any proper subset of link signs stays independent and fair. The advantage still vanishes in large rings. This is a selection effect on wiring inside the model. A compatible ring can carry a nonzero common rate, but compatibility alone does not say how fast it turns.

## Same physical rule in both trials

Use [RayMend](CLOCK_RAY_MEND.md). Each site has one exposed signed rate. For example it can be the normalized signed sum of forty wheel velocities, leaving 39 independent internal directions untouched. A link of sign $s$ meets endpoints with velocities $x,y$. Write

$$a=(x+sy)/2,\quad d=(x-sy)/2,\quad t=d^2.$$

The endpoints leave with rates $(a,sa)$ and a wave takes energy $2t$. Including the incoming and outgoing wave makes scattering an involution. Incoming waves are quiet and outgoing waves do not return. The link redraws a fair sign with probability $t$, so it flips with probability $p=t/2$. Tolerances and redraws are independent. Link stability depends on the outgoing energy. No link reads the product $P$.

At the start of a drive draw rates independently, uniform on $[-\sqrt{2/n},\sqrt{2/n}]$, independently of the signs. Thus the collective energy $E=\sum_i x_i^2$ starts at most two with mean $2/3$ at every size. This normalization matters. All prices for fresh inputs, blank wave channels and the physical resetting of a sign lie outside the model.

An encounter order is fixed independently of the rates, signs and redraws. Each edge recurs in every sufficiently long window of bounded length. All bounds for a running ring hold conditional on such an order, including random orders sampled independently. Reversing a site's velocity and its incident signs preserves every loss. Those transformations act transitively on each parity class. This proves the proper-subset statement by symmetry for both protocols.

For fixed wiring, a common rate up to local reversals requires $P=+1$. With that parity choose $g_i=\pm1$ with $s_{ij}=g_i g_j$. Then contacts average the $g_i x_i$. They converge to their mean. For $P=-1$, all rates decay to zero. The finite estimate below gives a proof. Along any one drive the cumulative conditional flip probability is $(E_0-E_\infty)/4\le1/2$. In expectation this bounds the number of flips, so the last flip is finite almost surely. In particular, $E_\infty>0$ implies $P_\infty=+1$.

## The control that restarts the motion

For $n=2k$, run the disjoint pair contacts followed by the disjoint bridges between pairs. Call this one pass. Repeat on fresh independent rates, carrying every sign forward. In the [two-matching expansion](CLOCK_RAY_MEND.md), the mean parity evolves by $m'=A m+D$. For the common initial law used here, $\mu_2=2/(3n)$ and $\mu_4=4/(5n^2)$ are the second and fourth moments of one velocity. Hence

$$D=\left(\frac{\mu_2}{4}-\frac{\mu_4-\mu_2^2}{16}\right)^k
=\left(\frac{1}{6n}-\frac{1}{45n^2}\right)^k.$$

The constant part of each bridge factor is at most one. The first pairs are independent, giving $0\le A\le(1-1/(3n))^k\le e^{-1/6}\le6/7$. Starting fair, $0\le m_j\le7D$ for every pass count. This controls only the specified reset schedule. The single-drive calculation that follows also allows other schedules.

## Why the continuing motion selects a sign product

Use the potential $M=P e^{-E/2}$. At a contact, $E'=E-2t$ and the conditional mean of $P'$ is $(1-t)P$. So

$$\mathbb E[M'-M\mid\text{state, edge}]=-P R,\qquad
R=e^{-E'/2}(e^{-t}-1+t),\qquad 0\le R\le t^2/2.$$

The quartic sum $Q=\sum_i x_i^4$ drops by $12a^2d^2+2d^4$. Thus $\sum R\le Q_0/4$ on every history. This justifies summation of the expectations. The initial potential has mean zero. The terminal energy is positive only in a compatible ring, so bounded convergence gives the identity

$$m_\infty=\mathbb E[1-e^{-E_\infty/2}]-\mathbb E\sum_j P_j R_j,$$

where $P_j$ is the sign product just before contact $j$. It separates a benefit from motion that survives from a correction due to the local replacement rule.

### Lower bound

Consider a compatible start. If no signs change, the final energy is $L=(\sum_i g_i x_i)^2/n$. Conditional on initial values the no-flip path has probability at least $1-(E_0-L)/4$, by the product bound applied along that path. For $0\le L\le E_0\le2$,

$$[1-(E_0-L)/4](1-e^{-L/2})\ge(L/2)(1-E_0/4).$$

This follows from $1-e^{-L/2}\ge L/2-L^2/8$. Conditional on magnitudes and the initial wiring, averaging the independent input signs gives $\mathbb E L=E_0/n$. Compatible starts have probability one half.

Only positive $P_j$ can hurt the lower bound. A negative start must flip at least once to make such a contribution. Its chance of doing so is at most $E_0/4$ conditional on the inputs and wiring. Using the pathwise quartic bound in each case,

$$m_\infty\ge
\mathbb E\left[\frac{E_0-E_0^2/4}{4n}-\frac{Q_0}{4}\left(\frac12+\frac{E_0}{8}\right)\right].$$

Independence and the uniform moments give

$$\mathbb E E_0^2=\frac49+\frac{16}{45n},\quad
\mathbb E Q_0=\frac4{5n},\quad
\mathbb E[Q_0E_0]=\frac8{15n}+\frac{64}{105n^2}.$$

After multiplication by $n$ the lower bound is $1/45-13/(315n)\ge1/84$.

### Upper bound allowing changes chosen by earlier losses

A naive argument that every last configuration averages independent velocities fails. The choice of the last configuration depends on those velocities. Here is how to allow for that dependence.

Fix the schedule and initial wiring. Specify a finite history by the exact indices of its $j$ flips. Along this prescribed history all velocities are linear functions of the input. Its probability is at most $W=\prod_{\rm flips}p_i$, dropping the no-flip factors. In particular $W$ is the square of a polynomial of degree at most $j$, since each $p_i=d_i^2/2$. The final energy for compatible terminal wiring is $(\ell\cdot x)^2$ with $\|\ell\|_2\le1$, by orthogonal projections and the final signed average. Otherwise it is zero.

Two bounds control the sum over histories.

1. **Loss budget.** Pointwise in the input, the sum of $W$ over all $j$-flip histories is at most $(E_0/4)^j/j!$. For the induction follow the trajectory up to the first proposed flip. Setting $b_i=E_i/4$, its probability factor is $b_i-b_{i+1}$. The remaining budget is $b_{i+1}$ regardless of that flip. Sum $(b_i-b_{i+1})b_{i+1}^{j-1}\le(b_i^j-b_{i+1}^j)/j$ and apply the induction hypothesis to each continuation. Finite sums suffice before taking a monotone limit.
2. **Random signs.** Condition on the input magnitudes. If $W=f^2$, expand $f$ in products of the independent fair signs. Repeated sign factors cancel. The degree is at most $j$. Multiplying by $\ell\cdot x$ toggles one index with weight $c_i=\ell_i|x_i|$, where $\sum_i c_i^2\le2/n$. For the terms adding an index, each output has at most $j+1$ inputs and each input sends squared weights totalling at most $2/n$. Cauchy–Schwarz and orthogonality bound the squared norm by $(j+1)(2/n)\mathbb E W$. For removing an index, use the squared weights at the output and at most $j$ removals per input. The bound is $j(2/n)\mathbb E W$. The square of the sum is at most twice the sum of the squares. Thus $\mathbb E[(\ell\cdot x)^2W]\le(4j+2)(2/n)\mathbb E W$ under this conditioning.

For each $j$ exactly half the initial wirings have the parity that can finish compatible. The loss budget is uniform over those wirings. For zero flips use directly the unconditional signed-average bound $1/(3n)$, including the probability of a compatible start. Therefore

$$n\mathbb E E_\infty\le\frac13+\sum_{j\ge1}(4j+2)\mathbb E[(E_0/4)^j]/j!
\le\frac13+1+\frac29.$$

Indeed the $j=1$ term is one. The $j=2$ term is at most $1/6$ since $\mathbb E E_0^2\le8/15$. Ratios thereafter are at most $1/4$ by $E_0/4\le1/2$. Finally $1-e^{-u}\le u$ for $u\ge0$ and $\mathbb E\sum R\le1/(5n)$ give the stated upper bound.

## How long is sufficient?

Take one window to include every edge at least once. Under frozen wiring let $V$ be squared distance to the common fixed space. This is energy minus the compatible signed-mean energy, or all energy for negative parity. Let $V'$ denote its value after the window.

For each edge bound its initial discrepancy $|x_i-s_{ij}x_j|$ by $2|d|$ at its first contact plus all earlier changes at its endpoints. An earlier contact contributes at most $|d|$ to each of at most two other edges. The sum of initial discrepancies is therefore at most $4\sum |d|$ over the window. We use windows of exactly $n$ contacts, each edge once, for the count below. For a window of $w$ contacts replace $8n^2$ below by $8nw$.

In compatible coordinates every deviation from the mean is at most the initial discrepancy sum. For negative parity, going around once bounds twice each absolute velocity by that sum. By Cauchy–Schwarz and the loss identity,

$$V\le 8n^2(V-V').$$

Consequently after $L$ such passes with fixed signs the residual is at most $2e^{-L/(8n^2)}$. The probability of any subsequent flip from that state is at most the residual divided by four, since until the next flip the common component is conserved.

Divide the first $KL$ passes into $K$ blocks of length $L$. If there is a later flip, then either each block contains a flip, or a flip-free block is followed by a flip. The first event has probability at most $2^{-K}$ by the conditional remaining loss budget. For each block, conditional on its starting state, the joint probability of no change inside it and a later flip is at most $e^{-L/(8n^2)}/2$. Take

$$K=\lceil\log_2(504n)\rceil,\qquad L=\lceil8n^2\log(504nK)\rceil.$$

The expected parity differs from its limit by at most twice the resulting probability bound, $1/(168n)$. Thus $m_{KL}\ge1/(168n)$. For $n=16$ this sufficient count is 307,788 passes. It is conservative and supplies no wall-clock time.

If these long drives are repeated on fresh inputs with wiring inherited, write $u,v$ for the chances of going from negative to positive and vice versa. Symmetry makes these depend only on initial parity for a fixed repeated schedule. Then $u-v=m_{KL}$ for a fair start and $u+v\le1/3$ by the expected number of flips for each initial parity. The stationary bias is $(u-v)/(u+v)\ge1/(56n)$. This version uses new energy at each long drive.

## Checks and scope

Run `python3 -B check_ray_bias.py` with the standard library. It checks the moment constants for 997 sizes and exhausts 1,024 eight-contact histories on two four-site schedules. The seeded runs use the potential identity to estimate $n m_\infty$ with less noise than counting the final signs alone. They stop when $V/4<10^{-8}$ and substitute the frozen terminal energy. The chance of a later flip is then below $10^{-8}$ in exact arithmetic. On the no-flip continuation the omitted correction is at most $V^2/8$ by summing squared losses. The code reports Monte Carlo standard errors separately and uses floating point.

| Sites | Around ring | Two matchings | Shuffled per pass | Runs per order |
|---:|---:|---:|---:|---:|
| 4 | 0.1504 | 0.1484 | 0.1544 | 2,400 |
| 8 | 0.1657 | 0.1572 | 0.1445 | 2,400 |
| 16 | 0.1721 | 0.1473 | 0.1553 | 1,200 |
| 32 | 0.1537 | 0.1442 | 0.1593 | 500 |

These are scaled estimates, with standard errors between 0.0056 and 0.0162. The estimator uses the same identity as the proof. Direct counts are much noisier and some samples give negative bias. No universal limiting constant is inferred.

Run `lake env lean -j1 -DwarningAsError=true RayBias.lean` with Lean 4.36 and Mathlib. Nineteen results cover exponential and quartic inequalities, potential drift, telescoping, the history budget step, finite incidence and norm inequalities, the moment comparison and the scalar bounds for restarting, convergence and finite observation. The probability model, sign expansion, geometric convergence argument and passage to the limit are written mathematics. The contact model supplies reversible scattering, an open wave boundary, an encounter order and a stochastic replacement law. It does not derive autonomous chronology or the evolution of that law.
