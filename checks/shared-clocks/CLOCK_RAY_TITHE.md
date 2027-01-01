# Can a shared rate pay for new sites from local stores?

[Ring mechanics](CLOCK_RAY_MEND.md) · [Continuing motion](CLOCK_RAY_BIAS.md) · [Lean](RayTithe.lean) · [Reproduce](check_ray_tithe.py) · [Index](README.md)

**Yes in a contest with limited extraction.** Give two rings the same initially incompatible wiring, energy supply and weak mechanical load. Let one ring pay to replace connections that lose energy. Each site keeps its own earnings. With the explicit reserves, prices and finite horizon below, the paying ring wins every contested site with probability at least 99%. No member can spend another's earnings.

The restriction on extraction matters. In a smaller numerical comparison the paying ring won 256 of 256 claims against its fixed rival at the same load. It won just one when the fixed rival could take the available energy immediately. A rival that begins with a working clock is also formidable.

This is a result about financing and winning a first layer of sites. It does not provide an apparatus that converts the price into a new oscillator, or prove that a newly occupied layer will keep growing.

## A local load with a cost to the motion

The ring has $n\ge4$ sites. A drive starts with exposed rates independently uniform on $[-\sqrt{2/n},\sqrt{2/n}]$. Write $v=2/(3n)$ for their variance and $S=nv$ for expected input energy. In the forty-wheel interpretation of [RayMend](CLOCK_RAY_MEND.md), each exposed rate is one signed sum. The other 39 directions at each site are left alone and supply no energy to this calculation.

At each encounter choose an edge uniformly and independently. The link sign is $s=\pm1$. For endpoint rates $x,y$ put

$$a=(x+sy)/2,\qquad d=(x-sy)/2.$$

The old contact sends the difference to an outgoing wave. Now attach a load to **each** endpoint of the remaining common motion. Set $0<t<1$, $b=t^2$, $r=1-b$ and $\delta=1-r^2$. The outgoing rates are $ra,sra$. Each endpoint receives $\delta a^2$ in its own store. The complete accounting is

$$x^2+y^2=2r^2a^2+2d^2+2\delta a^2.$$

A reversible tap on a moving port and a blank can use the matrix with rows $(r,\sqrt\delta)$ and $(\sqrt\delta,-r)$. It is its own inverse. This model supplies quiet incoming waves, fresh load modes and ideal storage of their outgoing energy as usable credit. It does not reverse the accumulation of credit or the replacement process.

After contact the adaptive link draws a new fair sign with probability $d^2$, hence actually changes with probability $p=d^2/2$. The frozen rival never changes. Only the escaping difference energy affects replacement. No one tests the global sign product $P$ or receives a reward for agreeing. In the absence of the load, $P=+1$ permits a persistent common signed rate and $P=-1$ forbids it. Under load even the compatible ring eventually runs down. The question is where the initial energy goes.

## Exact work for a frozen ring

Let $W$ be the expected total credit over one infinitely long drive and $w_P=W/S$. Define

$$q=\frac{1-t}{1+t},\quad H=\frac{1+Pq^n}{1-Pq^n},\quad
J=\frac{H/t-1}{r},\quad L=\frac{1-2bJ}{r},\quad D=2-b+(b+\delta)L.$$

Then

$$\boxed{w_P=\frac{\delta(J+L)}{D}}.$$

The formula depends only on the product of the signs. At a fixed positive load, the advantage of compatibility dies away with the size of the ring. Indeed
$w_+-w_-=2\delta(H_+-H_-)/(tD_+D_-)$ and $H_+-H_-=4q^n/(1-q^{2n})$. For $t=1/16$ the exact rational calculation gives the following fractions of the input energy.

| Sites | Compatible | Incompatible |
|---:|---:|---:|
| 4 | 0.253152 | 0.015209 |
| 8 | 0.134013 | 0.028671 |
| 16 | 0.081309 | 0.047223 |
| 32 | 0.064262 | 0.059744 |
| 64 | 0.062003 | 0.061921 |

### Derivation

For edge $ij$ let $u=(e_i+s e_j)/\sqrt2$, $z=(e_i-s e_j)/\sqrt2$. The moving state updates by $M=I-buu^\top-zz^\top$. Each step removes at least $\delta(x_i^2+x_j^2)$ from motion, so conditional expected moving energy contracts by a factor at most $1-2\delta/n$. This applies with adaptive wiring too.

For frozen signs, the summed pre-contact covariance $C=\sum_{k\ge0}\mathbb E[x_kx_k^\top]$ satisfies

$$C=vI+\frac1n\sum_e M_e C M_e^\top.$$

Site sign changes move all negative signs to a single seam with sign $P$. Signed translation symmetry gives the same $h=u^\top C u$ and $\ell=z^\top C z$ for each edge. The mixed term $u^\top C z$ vanishes because the diagonal entries agree. Thus $W=\delta h$ and $S=W+\ell$.

In modes $e^{ij\theta}$ with $e^{in\theta}=P$, the sums of the two edge projectors have eigenvalues $U=1+\cos\theta$ and $V=1-\cos\theta$. Expanding the covariance equation gives the eigenvalue of $C$ as

$$C_\theta=\frac{S+b^2hU+\ell V}{2(bU+V)}.$$

Use angle brackets for the uniform mean over these $n$ angles. Then $h=\langle U C_\theta\rangle$. Put $J=\langle U/(bU+V)\rangle$, $K=\langle U^2/(bU+V)\rangle$ and $L=\langle UV/(bU+V)\rangle$. We have $bK+L=1$, $K+L=2J$ and $2h=SJ+b^2hK+\ell L$. Solving gives the displayed work fraction.

For the closed form expand $1/(bU+V)=(1+2\sum_{j\ge1}q^j\cos(j\theta))/(2t)$. Only multiples of $n$ survive averaging, giving $H/(2t)$. The identity $rU=2-(bU+V)$ gives $J$ as claimed.

### A uniform weak-load range

Suppose $0<t\le1/(64n)$. For the incompatible ring $H\le nt$ because adjoining one step sends $H$ to $(H+t)/(1+tH)$ starting at zero. Thus $J\le(n-1)/r$. Also $0\le L\le1$ by the projector identities. Consequently

$$w_-\le b(J+L)\le bn/r\le1/(2048n).$$

A particular fixed tap satisfies this range only for a finite interval of ring sizes. Applying the result to larger and larger rings requires progressively lighter taps.

## What the adaptive ring can collect

We bound the output from below for **every** initial wiring, so repeated drives may inherit the previous signs.

First freeze a compatible configuration and choose $g_i=\pm1$ with $s_{ij}=g_i g_j$. Write $Y=\sum_i g_i x_i/\sqrt n$. The expected next $Y$ is $(1-2b/n)Y$. The average common input over edges in signed coordinates is $\sqrt{2/n}\,Y$, so mean tap credit is at least $2\delta Y^2/n$ by Jensen's inequality. Iterating and summing a geometric series gives expected work at least

$$\frac{1-b/2}{1-b/n}\,Y_0^2\ \ge\ \frac34Y_0^2.$$

For every prescribed path of sign changes, $\sum p_i\le E_0/4\le1/2$ by the energy ledger, where $E_0$ is actual input energy. Conditional on the input and contact sequence, the chance of no change is at least $1/2$. The chance of changing only at encounter $j$ is at least $p_j/2$ evaluated along that prescribed path. This product bound does not require the loss probabilities to stay fixed.

A compatible start therefore gives at least $3v/8$ in expected work just from no-change paths. For an incompatible start consider each encounter that touches a new site. Write $r_j$ for its number of fresh ends and $l_j$ for the number still untouched immediately afterwards. Compute $p_j$ on the frozen prefix. Each independent fresh end contributes its variance to the squared difference. Conditional on that contact order through $j$,

$$\mathbb E p_j\ge r_jv/8=r_j/(12n).$$

On the path changing only there the remaining wiring is compatible. The still untouched inputs are independent of the prefix including $p_j$. They contribute $l_j v/n$ to the conditional second moment of the new $Y$. Future edges are independently uniform. Multiply the frozen future work by the path probability bound **before** averaging over those future edges. No conditioning on favourable later contacts is needed. Summing the disjoint paths gives

$$W_{\rm adaptive}\ge \frac12\frac34\frac{v}{n}\frac1{12n}\sum_j r_j l_j
\ge v/128.$$

Indeed $2\sum_j r_j l_j=n^2-\sum_j r_j^2\ge n^2-2n\ge n^2/2$. The fresh ends appear almost surely. In this estimate the changing link can be anywhere and the algorithm never counts the fresh ends.

By rotation and change of site signs, every site has the same expected credit conditional on any initial wiring. This equality of expectations does not permit pooling. End the drive after

$$T=\left\lceil\frac{n\log(256n)}{2\delta}\right\rceil$$

contacts. Expected energy left is at most $S e^{-2\delta T/n}\le v/256$. Hence expected adaptive credit per site is at least $v/(256n)$ after truncation. The frozen incompatible rival has at most $v/(2048n)$ even with unlimited contacts.

## A site race with no borrowing

Let $h_0=v/(1024n)$. In each drive an adaptive site prepays $h_0$ to run its link. The frozen site pays nothing. Each starts with $R+h_0$ in reserve. A new slot requires the original reserve to be restored and a further $B=Mh_0$ in net earnings. Each pair of opposing sites competes for one slot. First to cover the price gets priority, conditional on having enough to pay at settlement after $M$ drives. No one withdraws the price during the contest. A team that cannot prepay stops. Each site makes at most one claim. Newly funded slots begin operating only after settlement.

Each drive uses fresh independent input and encounter draws, keeping the signs. Opponents may see the same draws. There is an imposed common opportunity to run $T$ contacts per drive. For each site, conditional on the previous drives, gross credit $X$ lies in $[0,2]$ and has mean at least $4h_0$ for the adaptive ring or at most $h_0/2$ for the incompatible rival. Use hypothetical uninterrupted histories to bound first passage and first default. The success event below covers the full price at settlement even if it was reached earlier.

Convexity gives $e^{-X/4}\le1-3X/16$ and $e^{X/4}\le1+X/3$ on this range. Thus the conditional mean of $e^{-(X-h_0)/4}$ is at most $e^{-h_0/2}$ on the adaptive side and that of $e^{X/4}$ at most $e^{h_0/6}$ on the rival side. The exponential of minus one quarter accumulated net adaptive credit is a nonnegative supermartingale starting at one. Stopping at the first deficit greater than $R$ up to drive $M$ bounds default probability by $e^{-R/4}$. Applying Markov's inequality at $M$ bounds failure to clear $B$ by $e^{-B/4}$ and the rival ever clearing $B$ by $e^{-B/12}$, since the rival's credit is nondecreasing.

A union bound over all sites gives

$$\Pr(\text{all adaptive sites funded and first})\ge1-n(e^{-R/4}+e^{-B/4}+e^{-B/12}).$$

Take $R\ge4\log(300n)$ and $B\ge12\log(300n)$ for at least 99%. This is conservative. With $n=4$, $t=1/256$, $R=32$, $B=96$ it allows 2,359,296 drives of 454,265 contacts each. The bound is about eventual financing in a supplied environment. It does not establish high power, efficient discovery or viability without a reserve.

## Controls and reproducibility

Run `python3 -B check_ray_tithe.py`. The independent rational solver uses every entry of the symmetric covariance and the original contact matrices. It matches 40 exact spectral predictions, checks 157 weak-load sizes and verifies 10,938 fresh-end sequences. The script also runs 64 four-site races with four claims each. The illustrative settings use $t=1/16$, 600 contacts per drive, 110 drives, fee 0.002, reserve 0.05 and price 0.40. These are outside the theorem's sufficient range. The experiment records first threshold crossings, before settlement.

| Rival | Adaptive first | Rival first | Ties | Neither |
|---|---:|---:|---:|---:|
| Fixed incompatible, same tap | 256 | 0 | 0 | 0 |
| Fixed compatible, same tap | 19 | 233 | 4 | 0 |
| Fixed incompatible, full extraction | 1 | 254 | 1 | 0 |

The same adaptive trajectories face all three controls. There were no adaptive prepayment failures before the simulated stopping points. Sites in the same race are correlated. A full tap takes both common outputs immediately and leaves the two rates at zero. It sacrifices persistent rotation for rapid collection. The contest does not select a weak tap if faster harvesting is freely available.

Run `lake env lean -j1 -DwarningAsError=true RayTithe.lean` with Lean 4.36 and Mathlib. Eighteen results check the tap and energy identities, algebra of the spectral formula, weak-load margins, common-mode series, fresh-end count, funding inequalities and exponential bounds. The covariance reduction, path expectations, conditional probability estimates and competition argument are written mathematics. The model leaves the origin of the load constraint, the cost of providing waves and the subsequent dynamics of the new sites open.
