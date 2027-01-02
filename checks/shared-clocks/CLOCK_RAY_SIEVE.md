# Can a rhythm recruit from uniformly scattered phases?

[Accounts](CLOCK_RAY_CAPITAL.md) · [Handoffs](CLOCK_RAY_NURSERY.md) · [Stable regions](CLOCK_RAY_ISLAND.md) · [Lean](RaySieve.lean) · [Checks](check_ray_sieve.py) · [Index](README.md)

The earlier account bought a prepared receiver. Here every candidate starts uniformly distributed across the whole phase torus. A local test of the candidate alone suffices for propagation. It uses no knowledge of the parent deviation or prediction of the landing point. All bounds concern a lineage that stays in the same phase of the four-step record at each handoff.

| Candidates per retiring site | Information available | Certified outcome from a uniform founder within one stable region |
|---:|---|---|
| At most 194 | Even perfect preview of each landing | Extinction almost surely |
| 208 | Preview of each landing | Survival probability at least 1/5,000 |
| 560 | Candidate state alone | At least 1/10,000 |
| 800 | Candidate state alone | At least 3/25 |

These are sufficient bounds. They leave gaps in both thresholds. The preview and local policies have different information requirements.

## The price and the available states

Keep RayCapital's two accounts, 537,600,000 crossings, fresh loads and transfer of starting reserves. Purchase up to two slots before the search. In the lower comparison keep only sites funding both, with probability thinned to $s=19/20$. Each member pays the same fixed fee of 39,300 per slot even if unused. One slot fee alone covers a common search of up to 800 inspections at 40 each plus 7,300 for a handoff. Two purchased slots cover both handoffs. These are illustrative prices. No refund, extra earnings or time charge is assumed during search.

The source phase pair $p$ stays fixed during inspection. Inspect $n$ independent candidate pairs $z$ uniform on the torus of side 105, independent across sites and independent of earnings. The only write allowed is $z\mapsto p+z$ modulo 105. Each candidate is used at most once. No waiting for a better source phase or trying alternative writes. Only this shear and the free control map are claimed reversible.

Write $D=\{(u,v):u^2+v^2-7uv/4<10\}$. Its area is $80\pi/\sqrt{15}$ by completing the square. The chance of a uniform hit in any specified translate is

$$h=\frac{80\pi}{11025\sqrt{15}},\qquad 1/170<h<589/100000.$$

The **local policy** takes the first two hits in $D$ about zero. Conditional on their count, accepted states are independent and uniform in that ellipse. This reconstructs the earlier prepared distribution by paying for inspection. Some accepted candidates still miss the target after the shear. The **preview policy** takes the first two whose sum with $p$ lies in the target $c+D$ for the current record phase $c$. The probability of a hit is again $h$. All selected landings are then certified. Without any screening, translating an independent uniform receiver leaves it uniform.

## Charging for failures

If the hit count is binomial with parameters $n,h$, let $b_1,b_2$ denote the probabilities of exactly one and at least two hits. The mean capped count is

$$M=b_1+2b_2=2-(1-h)^{n-1}(2+(n-2)h).$$

It increases weakly with both parameters by coupling the trials. Even an oracle with two funded slots cannot produce more certified children than the capped count of preview hits. At 194 candidates $M<0.999$. Expected numbers decay geometrically and hence so does the chance of reaching a given depth.

For preview, if each certified child has continuation probability at least $t$, the next lower bound is $s[b_1t+b_2(2t-t^2)]\ge s(M-t)t$. At 208 candidates $M>1.0529$. Thus $t=1/5000$ is preserved by induction starting at probability one.

## What the local test loses

For local screening use the unit-disk coordinates and symmetric overlap operator $K$ from RayNursery. With normalised disk measure, $Kf(x)$ integrates $f$ over the portion of the disk within unit distance of $x$. Independent fresh subtrees give the thinned recursion

$$f_0=1,\qquad f_{j+1}=s[b_1Kf_j+b_2(2Kf_j-(Kf_j)^2)].$$

These radial functions decrease with depth. If their mean falls to $m$, then all later $Kf_j\le m$ and the next update dominates $s(M-m)Kf_j$. At every finite depth the function has positive infimum because $K1\ge1/4$ and the probability of at least one hit is positive. Symmetry and the square-mean inequality give $\int K^\ell1\ge a^\ell$ for powers of two, where $a=\int K1=1-3\sqrt3/(4\pi)>7/12$. Thus $s(M-m)a>1$ would eventually force a mean above one.

At 560 candidates $M>1.8047$, excluding $m<1/10000$. At 800 candidates $M>1.93$, excluding $m<3/25$. Decreasing events on the finitely branching tree give the same lower bounds for an infinite certified line.

Finally a uniform founder on the **whole** torus lies in one of the four disjoint stable regions with probability $4h$. All four starts have the same financing guarantee. At 800 inspections the unconditional survival probability therefore exceeds $4(1/170)(3/25)>1/360$, given the founder accounts and installed controller.

## What is still supplied

The model spends access to fresh independent sites, a quadratic acceptance gate, initial funding, a long-lived load and a phase-sensitive write. It does not explain the origin of those mechanisms or the physical cost of identifying and retaining accepted candidates. The failure of a certified path does not imply loss of the actual rhythm.

Lean checks the area inequality given numerical bounds, four capped-count inequalities, induction margins and price arithmetic. The binomial, geometric and infinite-lineage arguments are written. Python independently checks the rational brackets and iterates the zero-hit and one-hit probabilities for both endpoints at every size through 800.

~~~sh
python3 -B check_ray_sieve.py
file="$PWD/RaySieve.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~
