# Can a lone connector spread without preferential matching?

[Service contest](CLOCK_RAY_POLARITY.md) · [Earlier family model](CLOCK_RAY_CLAN.md) · [Lean](RayLocality.lean) · [Checks](check_ray_locality.py) · [Index](README.md)

A lone carrier is initially disadvantaged. If it reaches a second site on a ring, the two neighbours can use their shared service to compete for a third site. With independent choices of service partner and replacement target, the probability of taking every site exceeds **1/96** for every finite ring of size at least three. Require the service partner to be the target and the probability falls below **one in $10^{25}$** at 1,000 sites.

Neither rule checks ancestry or similarity. Both choose each neighbour with equal marginal probability. Their difference is whether a benefit earned on one contact can be used on another.

## A finite service deadline

Take the [RayPolarity](CLOCK_RAY_POLARITY.md) mechanical preparations, using just one equipped polarity and absence. Call the probabilities of continuous coverage from time 35 through 100,003,300 respectively $P$ for two carriers and $U$ for a pair with at least one absent terminal. Use fresh independent starts on every service trial. The same-polarity energy bound gives $P\ge1/4$.

We can bound $U$ without waiting for an infinite horizon. For a free link the turn rate is $g(d)=d/[\pi(ad+2)]$, with $a=512\sqrt2$. For the specified interval $[0.00998,0.01002]$,

$$|g(x)-g(y)|=\frac{2|x-y|}{\pi(ax+2)(ay+2)}\ge |x-y|/200.$$

A relative turn in the 100 million units beginning at time 36 forces an integer crossing. RayPolarity gives failure within another 3,206 units. Successful coverage thus requires $|x-y|\le 200/10^8$. Conditional on $x$, this cuts out at most one tenth of the uniform interval for $y$, so $U\le1/10$. This is a sufficient deadline in model units. It is conservative.

## Two local choices

On an occupied ring of $N\ge3$ sites, pick a source uniformly and a target uniformly among its two neighbours. Choose the other neighbour for the source's service trial with probability $\rho$, otherwise use the target. For $\rho=1/2$ these two choices are independent. Given binary trial success $Y$ and source equipment indicator $X$, copy the equipment type onto the target with probability

$$\frac{1+Y-cX}{2},\qquad c=1/16.$$

Trial results can be integrated out exactly because this probability is affine. The baseline allows reproduction after service failure. The source survives. No mutation occurs. This update law assumes a transferable resource, sequential replacement and faithful copying. It never inspects phase or relatedness to choose a neighbour.

From a single founder the carriers are always one contiguous interval until absorption. Write $k$ for their number. At each size $1\le k<N$ there are two directed boundaries in each direction. Both ways of growing or shrinking share a common factor $1/(2N)$, including when the two outward edges have the same source or target. Put $b=1+U$. After cancelling this factor, the shrink weight is always $b$. The growth weights are

$$a_1=b-c,\qquad a_k=b-c+\rho(P-U)\quad(2\le k<N).$$

A resident lacks equipment even when probing another carrier. A lone carrier has no carrier neighbour. Every larger carrier interval gives each boundary carrier one cooperating neighbour on its inside. These facts replace the externally chosen matching probability in the earlier contest.

The growth threshold after the first copy is exactly $\rho(P-U)>c$. Our bounds certify it for $\rho>5/12$. Independent choices suffice. Requiring the source to use the target for service sets $\rho=0$ and removes every advantage at the boundary, however well the interior functions.

## From one site to the whole ring

Let $h_k$ be the probability of fixation starting with $k$ carriers. Absorption occurs almost surely because every interior size has a positive path to zero and there are finitely many sizes. Conditioning on an update yields $h_0=0,h_N=1$ and

$$a_k(h_{k+1}-h_k)=b(h_k-h_{k-1}).$$

With $t=b/a_1$ and $r=b/(b-c+\rho(P-U))$, summing the successive differences gives

$$h_1=\left(1+t\sum_{j=0}^{N-2} r^j\right)^{-1}.$$

At independent choices $t\le16/15$ and $r\le88/89$. The sum is at most 89, giving $h_1\ge15/1439>1/96$. At $\rho=0$, $t=r$ and $1/r\le83/88$. The final term alone gives $h_1\le(83/88)^{N-1}$. At exact balance $r=1$ the chance falls as $1/[1+t(N-1)]$.

Fixation spreads a **capacity for coordination**. A ring of terminals does not by itself have a single shared phase. The trials redraw mechanical states. Nor does the calculation derive the copying operation, the ring, or a physical clock for ordering replacements. The two treatments use identical power budgets per trial. Time to fixation and conversion of real service into offspring are open.

## Verification

~~~sh
python3 -B check_ray_locality.py
file="$PWD/RayLocality.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

Ten Lean lemmas cover the speed and interval estimates, growth odds, difference recursion, summation and probability inequalities. The connection to the continuous service model, sampling probabilities and stochastic reduction are written. Python enumerates 5,712 interval states across parameter settings on rings of three through nine sites, checks directed update weights and reconstructs the boundary probability with rational arithmetic. It also checks the critical case and the 1,000-site control. The endpoint inputs $P=1/4,U=1/10$ in the script are analytical bounds.
