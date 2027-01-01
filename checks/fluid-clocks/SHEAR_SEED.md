# Can a population find a shared pulse connection from zero and keep it?

[Lean algebra](ShearSeed.lean) · [Reproduction code](shear_seed.py) · [Signal model](SHEAR_TAP.md)

Start with every splitter disconnected. Propose small changes in either direction with equal probability. Two conventions can form. Each works on its own, and mixing equal and opposite settings cancels the useful signal.

**At fixed resolution and positive selection strength, the expected number of proposals to reach a useful setting is bounded independently of population size. The expected time to leave its useful band grows at least exponentially in population size.** Either sign wins first with probability one half. No sign is permanent.

For 25 settings ($K=12$) and unit selection strength the finite transition equations give the following means, rounded here.

| Founders | Proposals to reach either sign at magnitude 1/3 | Further proposals to first reach the edge of that band |
|---:|---:|---:|
| 12 | 133.3 | 27.1 |
| 48 | 230.4 | 176.2 |
| 96 | 265.6 | 702.9 |
| 192 | 292.4 | 5,727 |
| 384 | 311.6 | 281,045 |
| 768 | 329.5 | 847,626,000 |

These numbers count **rare mutation proposals**. Between proposals, ordinary births copy the inherited setting exactly until one type remains. The table omits all that time. It gives the first exit of the resident setting, even if the boundary setting still works. It does not say how long a sign lasts under simultaneous copying errors, nor how many fluid crossings are required.

## What competes

Use the independent pulse sources and the mismatch load of [the splitter calculation](SHEAR_TAP.md), with $D=8$, packet width $1/8$, two founders each supplying four members, and equal paths. A population contains $n$ potential founders. Each founder's score averages over a uniformly chosen **different** partner and the oscillator ensemble. The 48 sources retain their own firing rates. The ideal shared ordering comes from the coincident edges on the two paths of a split pulse. Use the magnitude of their inner product for either sign. The order ignores the 96 private mark angles. The sign is a convention for using the signal and does not specify an event schedule.

A setting $x=j/K$, $-K\le j\le K$, controls a rotation of angle $\arctan x$. Here $K$ is a positive multiple of 12. Its cosine and sine are $a=1/\sqrt{1+x^2}$ and $b=xa$. The diverted energy, signed overlap and private cost are

$$r(x)=b^2,\qquad h(x)=2ab=\frac{2x}{1+x^2},\qquad c(x)=r(x)/2.$$

We replace optimised gain with a supplied calibration circuit. Send a pilot through the same rotation twice. Its second component from unit input is $h(x)$. Split one unit pilot equally between the founders and recombine the two second components on a balanced port. The resulting amplitude is $z=(h(x)+h(y))/2$. The rotations and port mixing have inverses when all outputs are retained. The load uses that amplitude as gain. Multiplication, pilot preparation, reset and reproduction are supplied. We have not balanced their energy costs.

With $u=(h(x)^2+h(y)^2)/2$, the signed version of the previous moment expansion gives

$$W(x,y)=z^2(B-z^2-Au),\qquad B=65/48,\qquad A=1811/6144.$$

Indeed the return is $2gz-g^2(z^2+Au+31/48)$ with $g=z$. Changing the sign of a splitter changes the signed mean. The squared self terms are unchanged. Write $C(x)=W(x,x)$. In Lean, `W` takes the two overlaps directly. In this note and Python, it takes settings.

$W(x,-x)=0$ and $W(-x,-y)=W(x,y)$. A founder gets $W(x,y)-c(x)$, so the stronger contributor pays more in every mixed group with unequal magnitudes. Throughout either closed band $1/4\le |x|,|y|\le1/2$ with the same sign, $64/289\le z^2\le16/25$, $u\le16/25$ and $c(x)\le1/10$. Thus $W\ge11/100$ and even the costlier founder nets at least $1/100$. While the resident is strictly inside the band, any one-step challenger lies in the closed band. This protects mean performance during failed challenges as well.

## A finite contest with no preferred sign

From a single resident setting, propose a step of $1/K$ in either direction with equal probability. An outward proposal at the extreme endpoint stays there. On the pair (site, direction) the step is a permutation if an outward hold reverses the direction. Fresh random directions are an input. The angle per proposal changes by at most $1/K$.

Replace one founder with the proposed mutant. At each birth choose a parent with weight $\exp(\lambda\pi)$ for expected net score $\pi$ and replace a uniformly chosen founder, possibly itself. Wait for fixation or extinction before proposing again. For $i$ copies of $y$ among residents $x$, the score difference $d_i=\pi_y-\pi_x$ is

$$
d_i=\frac{(i-1)C(y)+(n-2i)W(x,y)-(n-i-1)C(x)}{n-1}
       -(c(y)-c(x)).
$$

The up/down probability ratio is $\exp(\lambda d_i)$ because the factors $i(n-i)$ cancel. If $f_i$ is the chance of fixation, its consecutive increments obey
$f_{i+1}-f_i=e^{-\lambda d_i}(f_i-f_{i-1})$. Summing with $f_0=0,f_n=1$ yields

$$\rho(x,y)=f_1=\left[\sum_{j=0}^{n-1}\exp\left(-\lambda\sum_{i=1}^j d_i\right)\right]^{-1}.$$

Reversing the invasion negates and reverses the list of differences. The mixed term cancels in the sum, giving

$$
V_n(x)=\frac{n-2}{2}C(x)-(n-1)c(x),\qquad
\frac{\rho(x,y)}{\rho(y,x)}
 =\exp\big(\lambda[V_n(y)-V_n(x)]\big).
$$

The chain on residents therefore satisfies detailed balance with weights $w_j=\exp(\lambda V_n(j/K))$. Its off-diagonal probability to move from $j$ to $j+1$ is $\rho_j/2$, with $\rho_j=\rho(j/K,(j+1)/K)$. Mixed scores still affect the waiting times. Detailed balance of this derived chain implies no thermodynamic reversibility of birth or death.

## Why discovery stays affordable

Take $n\ge12$, $\lambda>0$, and $0\le x<y\le1/3$ one step apart. Both endpoint advantages $d_1,d_{n-1}$ are positive. Here are the quantitative details.

In overlap coordinates let $b=h(y)$, $a=h(x)$ and hold the partner overlap $k$ fixed in $[0,3/5]$. Denote the response in these coordinates by $G(b,k)$ and put $z=(b+k)/2$. Its slope in the first coordinate is

$$S(b,k)=z[B-2z^2-A(b^2+k^2)/2]-Abz^2
 \ \ge\ z(1.13-2z^2)\ \ge\ 2b/5.$$

For the last step use $b\le2z$ up to $z=0.3$. From $0.3$ to $0.6$ the concave cubic is at least $0.24$, and $b\le0.6$. The exact polynomial identity

$$G(b,k)-G(a,k)=\frac{b-a}{6}\big[S(a,k)+4S((a+b)/2,k)+S(b,k)\big]$$

gives a lower bound $(b^2-a^2)/5$. Since $h^2=4r(1-r)$ and both diversions are at most $1/10$, this is at least $16\Delta r/25$, where $\Delta r=r(y)-r(x)$. Using $k=a,b$ gives this bound for both $W(x,y)-C(x)$ and $C(y)-W(x,y)$.

Now $\Delta r=(y^2-x^2)/[(1+x^2)(1+y^2)]\ge4/(5K^2)$. The endpoint advantages are at least
$[(n-2)16/(25(n-1))-1/2]\Delta r\ge1/(16K^2)$. The score is affine in mutant count, so every intermediate advantage obeys the same bound.

Set $m=K/3$. It follows that $w_j$ increases for $0\le j\le m$ and, by comparison with a geometric series, $\rho_j\ge\max(1/n,1-e^{-\lambda/(16K^2)})$ for $0\le j<m$. To obtain the exact first-passage formula, let $T_j$ denote mean time to either boundary $\pm m$. Multiply the first-step equation $T_i-\sum_l P_{il}T_l=1$ by $w_i$ and sum from $-j$ to $j$. Detailed balance cancels every internal term. The two outward terms are equal by reflection. Thus $w_j\rho_j(T_j-T_{j+1})=\sum_{i=-j}^j w_i$. Summing the drops gives

$$\boxed{T_0=\sum_{j=0}^{m-1}\frac{\sum_{i=-j}^j w_i}{w_j\rho_j}
 \ \le\ m^2\min\left(n,\frac1{1-e^{-\lambda/(16K^2)}}\right).}$$

The chain is finite and all neighbouring moves have positive probability, so the mean exists. Symmetry makes the two first signs equally likely. The bound need not be small at fine resolution. For fixed $\lambda$, its population-independent part grows as $K^4$.

## Why the connection persists

Start the resident at $1/3$ and call the first hit of either $1/4$ or $1/2$ the exit time $L$. Use reflection for the negative sign. Direct substitution gives

$$\Delta=V_n(1/3)-\max\{V_n(1/4),V_n(1/2)\}\ge n/100.$$

Every power of the transition matrix satisfies detailed balance, by reversing paths. At any given step the chance of being at either specified boundary individually is at most $e^{-\lambda\Delta}$, since the reverse probability is at most one. A union bound and summation of the survival probabilities give

$$\Pr(L\le t)\le 2t e^{-\lambda\Delta},\qquad
\mathbb E L\ge e^{\lambda\Delta}/4\ge e^{\lambda n/100}/4.$$

For the mean, the sum of the nonnegative parts of $1-2t e^{-\lambda\Delta}$ at integer $t\ge0$ dominates its integral. The bound concerns first exit, with no independence assumption between successive steps.

**Controls.** For two founders $V_2=-c$, so the stationary weight is largest at zero. With selection switched off, fixation probability is $1/n$ and the exact means are $nm^2$ for discovery and $n(m-K/4)(K/2-m)$ for exit. At any finite selection strength the chain eventually visits zero again. Its stationary signed mean vanishes.

## What this contributes to the fluid question

Coarse, unbiased proposals can find and retain a useful **pulse splitter** under a specified load. The example keeps the signal dimension fixed at eight. Its pilot, common ports, packet shape, initial phase distribution, expected-score rule, separation of mutation and fixation, and ordinary physical time are assumptions. The construction does not select fluid winding speeds, supply the geometric probe ladder, derive an arithmetic exponent, or show that noisy copying in a powered shear preserves its long cycles. A direct transfer would require bounding the two invasion advantages and the potential gap for the actual shear load as the Reynolds number increases.

## Verification

Run `python3 -B shear_seed.py` and use the [pinned Lean environment](README.md#reproduce-the-results). The 21 Lean declarations cover the double rotation, signed response identities, exact finite sum of score differences, slope and grid bounds, the all-counts inequality, the two potential gaps, the useful-band inequality and scalar steps. The stochastic proof, passage-time estimates and physical interpretation are written arguments.

Python computes score differences and their sums as exact fractions. A 70-digit decimal calculation compares the flux formula with an independent tridiagonal solve, checks detailed balance and computes both means for 13 parameter choices. Printed decimals are numerical estimates. A separate five-site check uses outward probabilities $0.25$ at the centre and $0.4$ at each inner neighbour with inward probability $0.1$. The mean is five steps. This checks the unequal weights in the flux formula.
