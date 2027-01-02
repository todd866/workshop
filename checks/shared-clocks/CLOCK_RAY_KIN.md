# Can neighbours become compatible without choosing partners?

[Pair harvest](CLOCK_RAY_DUES.md) · [Local replacement](CLOCK_RAY_LOCALITY.md) · [Lean](RayKin.lean) · [Exact checks](check_ray_kin.py) · [Index](README.md)

Local copying can generate enough shared history for costly phase correction to gain occupied sites. Faster replacement by independent newcomers reverses the result. Every encounter chooses neighbours uniformly, with no inspection of kinship, payment status or phase label when choosing partners.

For four sites the table gives exact stationary calculations rounded to percentages. Both rows have the same newcomer mix and the same energy prices.

| Local copy rate | Newcomer rate | No selection | Selection rate 0.1 | Selection rate 1 |
|---|---|---:|---:|---:|
| 12/13 | 1/13 | 50% | 50.0747% | 50.5715% |
| 5/13 | 8/13 | 50% | 49.8958% | 49.6017% |

These are expected occupied fractions. For every even ring of at least ten sites a separate argument below proves the same directions at selection rate $10^{-5}$. The guaranteed shifts are small. The strong-selection columns apply only to four sites.

## Dynamics

Alternate the two speed classes of RayDues on an even ring. A free receiver has vector $Z=0$. A payer has one of six labels $Z=\pm e_j$ for the three rows and two signs. Write $X=|Z|^2$ for payment status. A site keeps its local speeds when adopting a label.

Use independent local events, expressed as rates per site. Equivalently choose a uniform site and draw the event in proportion to these rates.

* At rate $m$ replace the site by a fresh draw, free with probability half and otherwise uniform on the six labels.
* At rate $a=1-m$ the site copies a uniform neighbour.
* At rate $s$ the site $i$ chooses a target $j$ and a service partner $h$ independently and uniformly from its two neighbours. It replaces the target by its own state with probability $W_{ih}/2$, where

$$W_{ih}=3/2+Z_i\cdot Z_h/2-X_i/8.$$

The last weight is the settled per-site gross harvest after the correction charge from RayDues. A single service contact funds one opportunity. The model assumes settlement, faithful adoption, background copying and this conversion of power to opportunity. It makes no claim that sites use simultaneous full-power beams on both edges. The overwrite process is irreversible at the level described.

Fresh draws make the finite chain irreducible. At stationarity let $p_s$ be the expected payer fraction and let $D_s$ be the mean of $(X_i-X_j)W_{ih}/2$ over states and choices. Background copying has zero total expected drift by edge symmetry. Hence

$$m(p_s-1/2)=s D_s.$$

If service must use the target itself, the dot product vanishes on every mixed edge. The two orientations cancel the baseline and leave the payer charge. Then $D_s<0$ for every positive $s$ since mixed edges have positive stationary probability. Earning on one edge and expanding on another matters.

## Where the correlation comes from

At $s=0$ trace the most recent source of a site backwards. A copy moves the lineage to a neighbour. A fresh draw ends it. Two paths meeting before termination share the same draw and independent draws have mean vector zero. For distance $k$ the common-source probability solves

$$C_0=C_N=1,\qquad 2C_k=a(C_{k-1}+C_{k+1}).$$

Indeed either lineage can move and the next event resets one with probability $m$. For $a=2r/(1+r^2)$ with $0<r<1$ the solution is

$$C_k=(r^k+r^{N-k})/(1+r^N).$$

Substitution verifies it and the interior recurrence contracts maximum differences by $a<1$. This calculation also constructs the neutral stationary law since the finitely many backward paths terminate almost surely.

Let $H$ be the probability that three consecutive sites share one draw. Necessarily $0\le H\le C_2$. The neutral payer disadvantage comes from a payer facing a free target, of probability $(1-C_1)/4$. The bonus vanishes when $h=j$. When $h$ is the other neighbour, its mean contribution before multiplying by the power and acceptance factors is

$$\mathbb E[(X_i-X_j)Z_i\cdot Z_h]=(C_1-H)/4.$$

Only the case where $i,h$ share a source and $j$ has another contributes. In that case the shared source must pay and the other must be free. Separate source labels average to zero by sign symmetry even conditional on payment. Thus

$$D_0=\frac18\left(\frac{C_1-H}{4}-\frac{1-C_1}{8}\right).$$

Shared history helps at the edge of a group. An entire homogeneous triple offers no change in payer count.

For $N\ge10$ put $u=r^{N-2}\le1/24$ in the two cases below.

* With $r=2/3$, $a=12/13$, substitution gives $C_1\ge2/3$ and $C_1-C_2\ge1/5$. Hence $D_0\ge1/960$.
* With $r=1/5$, $a=5/13$, we have $C_1\le1/4$, giving $D_0\le-1/256$.

## Allowing selection to change the neighbourhoods

Run selected and neutral rings with the same fresh draws and copy arrows. Only the selected ring uses the extra events. Take a stationary law of this finite joint chain. Its two marginals are the unique stationary laws. For expected disagreement fraction $b$, shared copying has zero mean drift since it copies the disagreement indicator. Fresh draws remove disagreements and each extra event changes at most one target. Hence $mb\le s$.

Using the same random triple in both rings, the integrand for $D$ is bounded in magnitude by one. Each of the three sites is marginally uniform. A union bound gives $|D_s-D_0|\le6b\le78s$. At $s=10^{-5}$ the stationary balance therefore yields

$$p_s>1/2+3\cdot10^{-8}\quad(a=12/13),\qquad
p_s<1/2-5\cdot10^{-8}\quad(a=5/13).$$

These are bounds on actual selected stationary laws, with no assumption that neutral ancestry persists unchanged. They do not prove fixation, survival without immigration, or the evolution of the copying circuit.

## Verification

~~~sh
python3 -B check_ray_kin.py
file="$PWD/RayKin.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

Nine Lean lemmas check scalar recurrence algebra, bounds and the perturbation inequalities. The ancestry, drift and coupling proofs are written. Python checks the pair recurrence on even sizes 10 through 100. Separately it enumerates all 2,401 four-site configurations, groups them into 33 classes under ring symmetries and signed row permutations, checks identical transition weights to every class for each event type within each class, and solves eight stationary systems with rational arithmetic. It checks normalisation, positivity and every balance residual.
