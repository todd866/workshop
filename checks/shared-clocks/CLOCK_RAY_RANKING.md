# How much of a phase history must a receiver compare?

[Search costs](CLOCK_RAY_SIEVE.md) · [Financing](CLOCK_RAY_CAPITAL.md) · [Handoffs](CLOCK_RAY_NURSERY.md) · [Lean](RayRanking.lean) · [Checks](check_ray_ranking.py) · [Index](README.md)

With one modular linear reading per uniform candidate, even unlimited screening cannot sustain the certified rhythm under the two-contact rule. A single **nonlinear score using two consecutive phase coordinates** can suffice. The ranking weight can vary from site to site. No selector needs a threshold specifying where the winning motion lives.

## What the selector sees

Keep the paid search, uniform independent sites, phase addition, matched crossing convention and fixed target phase from RaySieve. There are at most two writes, with no preview beyond the specified input, no retry and no later choice of write time. For the lower comparison use the event of financing both slots, thinned to probability $s=19/20$. Divide 800 candidates into two independent pools of 400. From each pool take the smallest score

$$S_c(x,y)=x^2+y^2+c(x-y)^2,\qquad 6\le c\le8.$$

Here $x,y$ are centred representatives of successive control phases. The difference is taken on these representatives. The cost model includes comparison and retention in the inspection fee. The weight can be chosen separately before seeing each pool. The rule favours small excursions and small changes. It presupposes a reference, comparison machinery and a restricted family of scores.

## An obstruction for a single linear phase

Allow a selector to see $mx+ny\bmod105$ for any integer coefficients chosen before observing that candidate. If $n\ne0$, $x$ remains uniform conditional on the reading, because multiplying an independent uniform circle coordinate by a nonzero integer preserves uniformity. If $n=0$, use $y$ instead. Selection by the readings, even across candidates, leaves that coordinate uniform. This also permits adaptive coefficient choices based on earlier candidates with no second look.

Each target ellipse has coordinate half-width below 7. A fixed translation preserves the uniform marginal. Even with both slots always funded, expected certified children are at most $2(14/105)<1$. Iteration excludes infinite certified descent. This obstruction concerns one modular linear observation, not all scalar outputs.

## A lower bound common to varying scores

Let $Q=x^2+y^2-7xy/4$. Transform $Q<10$ to the unit disk, with normalised area measure $\mu$ extended to the plane at density $1/\pi$. A raw uniform candidate has density $h=80\pi/(11025\sqrt{15})$ in these coordinates on its fundamental region. From RaySieve, $1/170<h<589/100000$.

At deviation $z$ of transformed radius $r$, let $F$ be the fraction of raw candidates scoring below it. The full score ellipse has area $\pi S_c/\sqrt{1+2c}$, which bounds the area inside the fundamental region. Writing $w=1+2c$, we have

$$\frac{S_c}{Q}=8\frac{(x+y)^2+w(x-y)^2}{(x+y)^2+15(x-y)^2}.$$

Since $13\le w\le17$, both $\sqrt{15/w}$ and $\sqrt{w/15}$ are below $\lambda=27/25$. Thus $F\le\lambda h r^2$, including zero by continuity. The selected candidate has density $400h(1-F)^{399}$. On differences between points of the unit disk this dominates

$$k(r)=400h(1-\lambda h r^2)_+^{399}.$$

Those differences are unambiguous on the torus since their original coordinates have magnitude below 14. Write $K$ for integration on the unit disk against $k(|x-y|)$. The kernel is symmetric and radial. It is a common lower bound even if different sites use different weights.

On the whole plane $k$ has mass $1/\lambda$. Under its normalised law, $U=\lambda h r^2$ has density $400(1-U)^{399}$ on $[0,1]$, so $\mathbb E r^2=1/(401\lambda h)$ and $\mathbb E r<0.63$. A unit disk translated by $r$ retains at least $1-2r/\pi$ of its area, by slicing parallel to the shift. Averaging overlap yields

$$a=\int K1\,d\mu\ge(1-2\mathbb E r/\pi)/\lambda>11/20.$$

## Survival without exact parameter inheritance

A radial lower recursion for certified survival through depth $j$ starts at $f_0=1$ and uses $f_{j+1}=s(2-Kf_j)Kf_j$. This follows by independence of fresh pools and descendants, or conditional lower bounds applied successively. Free rotations preserve the radial comparison. The functions decrease with depth and retain positive infimum at every finite depth since $k(2)>0$.

If the mean ever falls to $m<3/100$, all later $Kf_j$ are bounded by $400hm\le(59/25)m$. Each subsequent step therefore dominates $s(2-59m/25)Kf_j$. By symmetry $\int K^{2n}1\ge(\int K^n1)^2$. Iterating along powers of two would force unbounded mean because $s(2-59m/25)a>1$. This proves survival probability at least **3%** for a uniform founder in one certified region. From a uniform founder on the whole torus the four regions give a lower bound above **1 in 1,500**, assuming the initial accounts and controllers. These conservative bounds do not rank the actual survival probabilities of different policies.

The case $c=7$ happens to give $8Q$. The inequalities cover the entire interval, including designs that never use 7. This does not derive a spontaneous origin for the scoring family. The long earning window and repeated access to fresh substrate remain assumptions.

## Verification

Lean checks the two quadratic forms, width obstruction, distortion, moment, overlap and growth inequalities. The selection density, conditioning and infinite-depth argument are written. Python independently checks five linear readings and three quadratic rankings on a discrete torus of 11,025 states. For each ranking it rounds transition masses down and verifies a positive survival subsolution on 63 allowed deviations. This fixed-orientation finite control does not prove the continuum result.

~~~sh
python3 -B check_ray_ranking.py
file="$PWD/RayRanking.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~
