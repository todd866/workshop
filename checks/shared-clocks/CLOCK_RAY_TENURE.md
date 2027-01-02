# Can two oscillators take turns without transferring their earnings?

[Load and exit](CLOCK_RAY_ROLES.md) · [Lean](RayTenure.lean) · [Exact checks](check_ray_tenure.py) · [Index](README.md)

Two freely moving phases can distribute access to the stronger role. With enough weight on future loads, both parties prefer staying at every crossing, even with unequal frequencies. There is also a discontinuity. Exact frequency equality can sustain voluntary participation where every sufficiently small nonzero mismatch admits a bad starting phase.

## A reversible clock for assigning roles

Measure phases in turns. Let $x,y$ rotate freely at positive speeds $u,v$. Open the mixer whenever $x+y=0$ modulo one. This is a local phase relation. The next crossing is $1/(u+v)$ later and the return map advances $x$ by

$$\rho=u/(u+v)\pmod 1.$$

Give the first participant the stronger role when $x$ is in $[0,1/2)$ and the second otherwise. Away from the endpoints this is the sign of the first sine, opposite to the second sine. The half-open convention resolves ties. The return map is invertible. The phase gate, switching rule and direction of traversal are supplied. No external schedule or redistribution of earned load is required. This derives an event sequence given motion and a gate. It assumes continuous evolution.

Keep the independent payloads, fresh errors, receivers and costs of [RayRoles](CLOCK_RAY_ROLES.md). Roles exchange the two mixer coefficients while each participant keeps its own payload. Assume switching is free and known locally, with no correlation between control phases and payloads. At the optimal weights $(12,5)/13$ the expected excess over the best private option in units of $3/4480$ is **7 when strong and −5 when weak**.

At any crossing a participant can exit permanently for zero excess. Evaluate continuing forever by $V=\sum_{j\ge0}d^j g_j$, with $g_j$ the expected excess and $0<d<1$ a per-crossing discount. If all continuation values are strictly positive, exit at any finite crossing loses the discounted value of its tail. This also covers stopping on past load observations given fresh independent trials. It assumes risk neutrality, no bankruptcy, an available private option on identical terms and no opportunity to return selectively. A negative value rules out permanent participation from that state. It need not make immediate exit optimal among all temporary stays.

## A small mismatch changes the worst case

At $\rho=1/2$ the roles alternate. The weaker starting value is

$$A=\frac{-5+7d}{1-d^2}.$$

Both strictly prefer permanent participation to exit at any crossing exactly when $d>5/7$.

Write $\rho=1/2+e$. In any window of $N$ crossings with $(N-1)|e|<1/2$, the roles alternate except for at most one repeated role. Indeed the slow unwrapped phase $x+je$ crosses at most one half-turn boundary and the remaining $j/2$ toggles roles. This works in both directions including boundary starts.

Complete such a window by alternating forever after its last entry. Among all these completions the least value is achieved by starting weak twice and then alternating,

$$B=-5+dA=\frac{12d^2-5d-5}{1-d^2}.$$

To verify this, the strong alternating start exceeds the weak one by $12/(1+d)$. Repeating a strong role improves the alternating baseline. Repeating a weak role reduces it by $12d^{j+1}/(1+d)$ when the first of the repeated pair is at index $j$. The largest reduction occurs at zero. For every nonzero small mismatch an initial phase can put a repeated weak role first, by starting just on the weak side of the boundary crossed by the slow phase.

The actual tail differs by at most $12d^N/(1-d)$. Thus for $0<|e|\le1/100$, take $N=50$.

* At $d=9/10$, even $B-12d^{50}/(1-d)>0$. Both members benefit at every phase, rational or irrational.
* At $d=17/20$, even $B+12d^{50}/(1-d)<0$. Some starting phases defeat permanent participation, although exact alternation succeeds.

For each fixed discount the worst value therefore tends to $B$ as the nonzero mismatch tends to zero, since admissible window lengths grow without bound. At zero mismatch it is $A$. The drop is $12d/(1+d)$. The limiting break-even discount off equality is $(5+\sqrt{265})/24$. This is a worst-phase statement. The phase interval producing an immediate weak repeat shrinks with the mismatch.

## Why the mixer optimum survives

Let $r$ be one participant's normalised discounted frequency of strong roles, weighting crossing $j$ by $(1-d)d^j$. At the anchor its normalised surplus is $12r-5$. Thus the patient result forces **each** member's strong fraction above $5/12$. They sum to one. For any fixed mixer the discounted score is exactly the previous weighted score $S_r$, because the controls do not depend on the weights. The [local improvement argument](CLOCK_RAY_ROLES.md) now applies to both members at every phase. They agree on the same improving direction towards $(12,5)/13$ when comparing permanent settings. No transfer parameter was fitted.

This does not solve entry. Equal amplitudes still lose money and the pair might dissolve before improving. Myopic refusal on every weak trial also destroys the arrangement. Selection of the switching gate, its cost, limited reserves and learning the continuation values remain open.

## Verification

Lean checks crossing arithmetic, the drift bound, alternating and repeated-role identities, delay and tail inequalities, both numerical certificates, the fraction threshold and exit subtraction. The rotation coding, infinite sums and decision argument are written proofs. Python independently computes periodic discounted returns over every half-open phase cell for reduced fractions in $[0.49,0.51]$ of denominator at most 300. The mesh of width $1/(2m)$ contains every switching boundary for denominator $m$. Two cycles cover it, including both endpoints under the tie convention.

~~~sh
python3 -B check_ray_tenure.py
file="$PWD/RayTenure.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~
