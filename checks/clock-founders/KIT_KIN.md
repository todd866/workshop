# When does keeping a partner help a shared clock spread?

[Overview](README.md) · [Lean identities and inequalities](KitKin.lean) · [Exact checks](kit_kin.py)

A producer that uses only the shared outlet loses ground on its first round when all its partners are private producers. Can it recover without assigning it a fixed chance of meeting its own type?

**Yes, if enough joint deliveries preserve the partnership and some break it.** In this model the fraction $k$ retained determines whether an arbitrarily rare newcomer with only private partners establishes a positive long-run share. The interval is exactly $5/8\le k<1$. At perfect retention such newcomers never find one another. An existing pair can then take over.

| Fraction of joint output retained as pairs | Long-run share of shared-outlet producers |
|---|---:|
| 60% | 0 from every mixture |
| 62.4% | 0 or about 35.16% in two different open regions of starting states |
| 62.5% | $1311/3487$, about 37.60% from every mixture |
| 75% | about 95.66% from every mixture |
| 90% | about 99.34% from every mixture |
| 100% | 0 without an initial shared pair, 100% with one |

A mixture contains both types. A type's share counts individuals. At 75% retention, about 91.62% of pairs consist of two shared producers. Only those pairs have exactly matching signed delivery counts throughout their encounter. No population-wide phase lock follows.

## How output chooses partners

A delivery changes a local packet count by one. Its reversal cancels that change. A joint delivery changes both counts together. Label exclusive joint delivery J and private-capable delivery P. Assume the following net output per producer in common units. These four numbers are inputs to this comparison.

| | J partner | P partner |
|---|---:|---:|
| J producer | 224 | 110 |
| P producer | 225 | 140 |

All of J's output is joint. Each JP pair therefore has 110 units of joint output per member and another 115 private units for P. PP has only private output. P wins within mixed pairs, but a JJ pair produces more than a PP pair.

Assume each unit of net output supports one unit of offspring mass of its producer's type. A fraction $k$ of the joint mass travels in intact pairs of descendants of the **two actual partners**, even if their types differ. All other descendants mix freely. This is a rule for allocating positive net fluxes over a long encounter. It does not match individual forward events to reversals. Fresh prepared stocks, faithful copying, paired transport, a global mixing pool and an infinite deterministic population are supplied. The parent moves have reciprocal microscopic weights. Replacement is a separate, directed operation.

Write $(x,y,y,z)$ for the ordered JJ, JP, PJ, PP frequencies, $x+2y+z=1$. Unpaired J and P masses per end are

$$
u=(1-k)(224x+110y),\qquad v=(225-110k)y+140z.
$$

With $Z=224x+335y+140z$ the update is

$$
Z(x',y',z')=(224kx,110ky,0)+\frac{(u^2,uv,v^2)}{u+v}.
$$

Omit the pool term when empty. The row sums are $224x+110y$ and $225y+140z$ before normalizing. Thus $k$ cannot change next round's individual shares at fixed pair frequencies. It changes who meets whom and hence subsequent production.

If $x=0<y$, the J share immediately falls from $y$ to $110y/Z<y$. For $k<1$ the pool nevertheless seeds JJ pairs, initially of order $y^2$ near PP. At $k=1$ this cannot happen, so J vanishes from that start. If instead $k=1$ and $x>0$, then $x'=224x/Z$ increases to one since $224-Z=113y+84z$. Pure types are absorbing for all $k$.

## Why the result holds

The following convergence argument is analytical. For $0\le k<1$ every mixture enters the positive interior in one step. Divide the ordered table by $y$ and set $q=x/y$, $h=z/y$. Write

$$
X=224q+110,\quad V=225+140h,\quad b=110k,\quad U=(1-k)X,\quad L=V-b,\quad
Y=b+\frac{UL}{U+L}.
$$

Then $q'=X/Y-1$ and $h'=V/Y-1$. The map preserves the order in which larger $q$ and smaller $h$ favour J. Indeed $Y/X=b/X+(1-k)L/(U+L)$ decreases with $X$ and increases with $V$. Also $Y$ increases with $X$ and $V/Y-1=L^2/[b(U+L)+UL]$ increases with $L$. Define $P=X/(1+q)$ and $Q=V/(1+h)$. A point with $Q<Y<P$ moves up in this order, and one with $P<Y<Q$ moves down.

**Fixed points.** At an interior fixed point $P=Q=Y=Z=w$ so $140<w<224$,

$$
q=\frac{w-110}{224-w},\qquad h=\frac{225-w}{w-140}.
$$

The residual pool matrix has determinant zero. Substitution gives

$$
(225-w)(w-110)w(w-224k)=(224-w)(w-140)(w-110k)^2.
$$

Conversely every root in this interval has $w>224k$. After subtracting the retained mass from the target table multiplied by $w$, the positive residual has rank one and the required row sums. This determines exactly the mixing term. The J share $(q+1)/(q+2+h)$ increases strictly with $w$.

Substitute $w=(140+224t)/(1+t)$ and multiply the left side minus right side by $(1+t)^3$. [Lean](KitKin.lean) checks the cubic coefficients (the homogeneous version has one extra factor $1+t$). All are positive for $k\le3/5$. For $5/8\le k<1$ their signs in ascending order are nonpositive, negative, unrestricted, positive. There is exactly one positive root by the sign change rule and continuity. At $k=78/125$ the difference at $140,150,224$ has signs $+,-,+$. There are exactly two interior roots by the degree and endpoint signs.

**Upper comparison.** Choose $h=0$ and take $q$ sufficiently large. Then $Y$ approaches $V=225$ strictly from below, so $P<Y<Q=225$. The first iterate has $h>0$. Iterates from this upper point decrease in the order. Either they reach an interior limit or $h$ grows without bound, giving extinction of J since $q$ stays bounded. A finite limit with $q=0$ is impossible because pooling creates JJ. This proves extinction when there is no interior root.

**Rare entry below the threshold.** For $k<5/8$ choose a positive $q_0$ with
$\max(110,224k)<110+224(1-k)q_0<140$.
As $h$ grows, $Y$ at $q_0$ tends to that middle quantity, giving $P<Y<Q$. For all $q\le q_0$, $Y$ stays below the same strict upper bound of 140, so $h$ grows at least geometrically. Starting from sufficiently rare isolated J producers puts the table in this region after one step.

**Establishment above the threshold.** For $5/8<k<1$, put $q_*=(224k-110)/(224(1-k))$. At finite $h$,

$$
q'>g(q)=\frac{224kq}{110+224(1-k)q}.
$$

The increasing map $g$ iterated from any positive value converges to $q_*$ (take reciprocals). Choose $q_0<q_*$ with $110+224(1-k)q_0>140$. Eventually $q>q_0$. At $q_0$ and arbitrarily large $h$ we have $Q<Y<P$. This lower point increases under iteration. Squeeze between it and the upper comparison. Both limits must be the unique interior fixed point.

**Equality requires a second-order argument.** At $k=5/8$, $q_*=5/14$. Once $q>q_*$ one can place a lower point below the state by taking $h=H$ large and $q=q_*+3/(2H)$. Indeed $H(P-140), H(Y-140), H(Q-140)$ tend respectively to $3(224-140)/(2(1+q_*))$, $126-(285/4)^2/140$, and $85$, strictly decreasing in that order.

To see why $q$ must cross, suppose it always stays at or below $q_*$. The reciprocal iteration for $g$ bounds $q_*-q_n$ by a constant times $(110/140)^n$ from any positive start. In this strip $Y=110+84q-U^2/(U+L)$. If $Y$ is small because $h$ is small, $h'$ is bounded. More generally $140-Y=O((110/140)^n)+O(1/(1+h))$, and $Y\ge b>0$. Consequently $h_{n+1}\le(1+C(110/140)^n)h_n+C$ for some fixed $C$. The product of these factors is bounded, hence $h_n=O(1+n)$. But $q'-g(q)=XU^2/[(U+L)Y(110+84q)]$ is then bounded below by a positive constant times $1/(1+n)$. This eventually exceeds the exponentially small deficit of $g(q_n)$, a contradiction. The same squeeze now applies.

**Two basins at 62.4%.** The exact check verifies $Q<Y<P$ at $(q,h)=(0.47,12.52)$. It lies above the smaller root in the order, so its increasing trajectory and the upper comparison converge to the larger root. Strictly higher starts have the same limit. The extinction region above supplies a second open basin. We make no claim about the entire boundary between them.

## Checks and limits

Run `python3 -B kit_kin.py` from this directory. The script checks 2,057 rational tables, two cubic expansions, the exact threshold equilibrium, root brackets and two comparison points. With Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` run `lake env lean -DwarningAsError=true /path/to/KitKin.lean`. Lean checks the accounting, seeding, initial loss, retained growth threshold, rank identity, cubic and selected signs and root. The comparison proof above has not been formalized.

Tracking intact deliveries generates association without sorting by type. The parameter $k$ still describes a supplied physical transport rule. The second-order seed can be lost in a finite population. The evolution of transport, finite founder survival, competing intermediate outlet strategies and the origin of the joint reaction remain separate questions.
