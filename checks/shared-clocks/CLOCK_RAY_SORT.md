# Can competition for energy make a shared clock easier to inherit?

[Learning the coupling](CLOCK_RAY_POLAR.md) · [Shared handoffs](CLOCK_RAY_LINK.md) · [Lean](RaySort.lean) · [Reproduction](check_ray_sort.py) · [Index](README.md)

An oscillator population inherits which of two sets of inputs are paired. Each pair drives a mixer. The energy reaching one output pays for new sites. **The wiring that spreads pairs inputs by rank. This also makes the wiring easier for an unfamiliar receiver to learn.** Nothing in the site allocation rule scores learning time, spacing or synchrony.

For two independent uniform bands of rates, the time needed to learn the selected wiring at fixed high reliability grows as $k^{3/2}$, compared with $k^2$ for random pairing. Here $k$ is the number of pairs. The mechanism falls short of the $k$ scaling possible with deliberately even spacing. It does not require the members to run at a common frequency.

These are two linked experiments. Selection takes place in a persistent environment with enough time to copy all candidates. The learning comparison tests the winning wiring on a new receiver. Selection from scratch under a tight communication deadline remains open.

## How the same wiring affects power and phase

Use the [RayPolar](CLOCK_RAY_POLAR.md) oscillator family with $k$ a power of two. A connection at output $i$ selects a Walsh feature $\rho(i)$ and a polarity $s_i\in\{-1,1\}$. The assignment $\rho$ is a permutation. Set

$$a_i=\frac{k}{k+1}\omega_{y,i},\qquad b_j=\frac{(H\omega_x)_j}{k+1},\qquad
r_i=a_i+s_i b_{\rho(i)}.$$

The last equality is the exact drift of the free phase combination in RayPolar. Take distinct values within each list, $3\le a_i\le4$ and $1\le b_j\le2$. These are two bands, with no grid. They can be realised using $\omega_x=(k+1)H^Tb/k$ and $\omega_y=(k+1)a/k$ with sufficiently strong restoration. Assume the same labelled supply persists across sites during selection.

Give each attempt a separate finite load powered by these same input settings. Its incoming real amplitudes are $a_i,b_{\rho(i)}$ in energy units where squared amplitude is energy. The inherited connection controls a lossless mixer with outputs $(a_i\pm s_i b_{\rho(i)})/\sqrt2$. Only the plus port reaches the site. Thus

$$F=\tfrac12\sum_i r_i^2,\qquad S=\sum_i(a_i^2+b_i^2),\qquad F+F_{\rm unused}=S.$$

A site has an independent barrier uniform on $[0,S]$. A bid succeeds if $F$ covers the barrier. Retrying with fresh independent parents and loads until success gives parent shares proportional to $F$. The source supplies a common pilot budget separately. The mixer does not extract work from a phase reading. Its amplitudes must track the rate settings, its reference polarity is fixed and its second port is inaccessible. Making both ports useful gives exactly $S$ to every wiring and abolishes selection. Using only the other port reverses the preferred signs. A strictly increasing success probability preserves the winner but changes the selection margin.

## Winner and strongest rival

Index each list in increasing order for analysis. The circuit never sorts. A negative sign loses $2a_i b_{\rho(i)}>0$ relative to a positive sign. For positive signs, uncrossing two inverted assignments gains $(a_j-a_i)(b_{\rho(i)}-b_{\rho(j)})>0$ for $i<j$. Thus every nonwinner has an improving flip or exchange. The unique winner pairs equal ranks with positive signs. It maximises energy by the rearrangement inequality.

Its advantage over the next best is exactly

$$D=\min_{1\le j<k}(a_{j+1}-a_j)(b_{j+1}-b_j).$$

A neighbouring swap attains this loss. To see why a longer rearrangement cannot do better, write $U(a,b)=(a+b)^2/2$. Choose $v_1=0$ and

$$v_{j+1}-v_j=(b_{j+1}^2-b_j^2)/2+
\tfrac12(a_j+a_{j+1})(b_{j+1}-b_j),\qquad
u_i=U(a_i,b_i)-v_i.$$

The slack $u_i+v_j-U(a_i,b_j)$ vanishes on the diagonal. For $j>i$ it is the sum from $l=i$ to $j-1$ of $((a_l+a_{l+1})/2-a_i)(b_{l+1}-b_l)$. For $j<i$ reverse the interval and the sign. Every term is at least $D/2$. A nonidentity permutation moves at least two indices, and summing cancels the potentials. A sign flip alone costs at least six, while $D\le1$. This proves the margin. A tempting half-sum of paired differences instead averages the losses of a permutation and its inverse. They can differ even on three rows.

## Discovery and retention without a simultaneous sweep

Let $x$ be the fraction carrying the best wiring in a deterministic population. After a successful bid the descendant keeps the connection table with probability $1-\mu$. Otherwise it flips one sign or exchanges two assignments, uniformly over the $k+\binom{k}{2}$ moves. No move inspects the ranking. At each opportunity a fraction $0<\eta\le1$ of sites turns over uniformly. Write $y$ for the winning fraction among incoming descendants, $F_*$ for the maximum, and $\delta=D/F_*$. Ignoring mutations into the winner gives

$$y\ge\frac{(1-\mu)x}{1-\delta(1-x)},\qquad x'=(1-\eta)x+\eta y.$$

Take $0<\mu<\delta$. Every wiring has positive reproductive weight, so positive mass can reach the winner from any founder in at most $2k-1$ opportunities by correcting signs and swapping assignments. This is a support statement for a divisible population. The initial winning mass can be extremely small.

Once $x>0$, put $z=1/x$ and $c=\delta/(\delta-\mu)$. Taking reciprocals and using convexity gives

$$z'-c\le\left(1-\eta\frac{\delta-\mu}{1-\mu}\right)(z-c).$$

Iteration gives $\liminf x\ge1-\mu/\delta$ whenever cumulative turnover diverges. For one random replacement in a finite population of size $N$, the expected change is $(y-x)/N$, positive when $0<x<1-\mu/\delta$. Finite populations can still lose the winner. The argument uses succession of opportunities and physical time in the pilot. It requires no common generation boundary.

For $a=(3,3.31,3.62,3.93)$, $b=(1,1.29,1.58,1.87)$, even the closest signed wiring has minimum absolute rate gap at least $0.02$ between distinct rows. A long pilot of duration 400 therefore suffices for the rate test across the entire contest. Start with all signs negative and reversed assignment. At $\mu=1/5000$, the lower bound is 89.1167% rounded down. In the numerical recurrence the winning share first exceeds 90% at full turnover 3,916 and reaches 96.12% after 10,000. Cycling through turnover fractions 0.15, 0.8, 0.4 and 0.2 gives 96.12% after 20,000 opportunities. These counts depend on the rates and mutation rule.

For generic independent continuous draws, there are finitely many candidate wirings and almost surely no exact rate collision in any one. A sufficiently long common pilot thus exists for each draw. Its cost can be very large. Neither a uniform initial pilot budget across draws nor a uniform mutation tolerance as $k$ increases follows.

## Why learning time changes

Draw the two lists independently and uniformly within their respective unit bands. Compare the ranked winner with a uniformly shuffled all-positive assignment. Let $G$ be the smallest absolute difference of two output rates. For $k=16$ the following compare the **same sufficient spacing event**, $G\ge0.01$, which guarantees recovery by the RayPolar pilot with $T=800$.

| Pairing | Probability bound for passing the spacing test | Passes in 12,000 seeded trials |
|---|---:|---:|
| Ranked | At least 80.8% | 9,985 |
| Shuffled | At most 54.01% | 2,270 |

Failing the sufficient test need not spoil a particular copy. To obtain a two-sided time statement, give a new receiver only the moving pilot comparisons. It has no list of natural rates or wiring from the selection habitat. Fix a positive worst-case phase error $\varepsilon=0.01$. Require 90% success averaged over the source draws and hidden port labels, uniformly over allowable starting phases and errors.

* If $G\ge8/T$ and $T\ge1$, every wrong candidate misses the energy price and every correct one qualifies by the [integral bounds](RayPolar.lean). All rates are at least four, so opposite signs also separate.
* If $G\le2\varepsilon/T$, take the closest pair of rows. At the start set all features to zero and $y_i$ to the settled offset of its own branch. The offsets remain fixed in $z$, and the matched features then advance at their rows' rates. Exchange the two **feature labels together with their natural input settings** and exchange their assignments. This preserves the joint law of the draw under either pairing policy, including rank matching. It keeps the detunings, $y$ histories and starting phases fixed while swapping the two feature velocities. The same closest rows are chosen in both worlds. Every affected comparison differs by at most $GT$ on real lifts. Midpoint errors give identical pilot observations. This involution limits any decoder to half success on that event under worst-case errors. Knowledge of the labelled input settings would defeat this argument.

Thus the latch achieves success at least $\Pr(G\ge8/T)$, while no decoder can guarantee more than $(1+\Pr(G>2\varepsilon/T))/2$ in this experiment. The lower bound on time concerns unfamiliar environments, not a resident that has already learned the source.

### Ranked rates

Each adjacent output gap is the sum of two independent uniform-sample spacings. Each spacing has survival function $(1-t)^k$ for $0\le t\le1$, by translating the part of the ordered simplex above that gap down by $t$. Its density is at most $k$. Integrating the two densities over a triangle gives

$$\Pr(G<g)\le(k-1)k^2g^2/2.$$

For the other direction count indices where both spacings are at most $g/2$. The expected count is $m=(k-1)[1-(1-g/2)^k]^2$. For two distinct gaps in one list, the chance that both exceed $t$ is $(1-2t)_+^k\le(1-t)^{2k}$ by the same translation. Taking complements preserves this covariance sign. Independence between lists gives nonpositive covariance for the paired indicators. Their count has variance at most $m$, hence probability of zero at most $1/m$.

For $k\ge16$, taking $g=8/k^{3/2}$ gives $kg\le2$ and $1-(1-g/2)^k\ge kg/(2+kg)\ge kg/4$. Thus $m\ge15/4$ and the small-gap event has probability at least $11/15$. Taking $g=0.4/k^{3/2}$ instead bounds its probability by 0.08. Substituting these scales into the two pilot tests gives learning time of order $k^{3/2}$.

### Shuffled rates

The sums before sorting are independent with triangular density bounded by one on an interval of width two. The union bound gives $\Pr(G<g)\le k(k-1)g$. Divide the interval into $L=\lceil2/g\rceil$ equal bins. A spacing of at least $g$ requires distinct bins almost surely. The probability of distinct bins is maximised by equal bin masses. Indeed, holding two masses' sum fixed, the probability is a constant plus a nonnegative multiple of their product. At a positive maximum with $k\ge2$ this multiple is positive for unequal masses, since at least $k-2$ other occupied bins exist. Therefore, for $L\ge k$,

$$\Pr(G\ge g)\le\prod_{i=0}^{k-1}(1-i/L)\le\exp[-k(k-1)/(2L)].$$

For fewer bins the probability is zero. At $g=0.01$ the product for 16 rows is about 0.540031. Taking $g=8/k^2$ gives a bound below $1/4$ for $k\ge16$, and $g=0.1/k^2$ gives a small-gap probability below 0.1 by the union bound. The two pilot tests give time of order $k^2$.

The improvement is statistical. Rank matching need not maximise minimum gap. For $a=(3,3.1,4)$ and $b=(1,1.1,1.7)$ it gives 0.2, whereas $(1,1.7,1.1)$ gives 0.3. This three-channel comparison concerns the mixer alone.

## Scope and verification

[Lean](RaySort.lean) verifies passive conservation, the rearrangement bound over arbitrary finite signed permutations, the gap given the potential inequalities, the selection and staggered turnover inequalities, and scalar probability estimates. The construction of the potentials, the population limit, simplex and pairing arguments, and asymptotic orders are written proofs. The scaling is for the pilot channel. The previous fixed-size contact and spring budget does not automatically scale with $k$.

[Python](check_ray_sort.py) exhausts 46,464 signed wirings in two examples, checks the nearest competitor and the improving moves, integrates the population recurrence in floating point, and compares seeded rate samples on a fine discrete grid. This is a model of selection with a supplied mixer, inheritance channel, random site barriers and directional replacement. It does not derive those ingredients from reversible dynamics. No biological or cosmological observation is implied.

Run here with Python 3.10+ and Workshop's Lean 4.36.0 environment.

~~~sh
python3 -B check_ray_sort.py
file="$PWD/RaySort.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~
