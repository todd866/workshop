# What survives when an oscillator population copies a relationship?

[Short signals](CLOCK_RAY_DETOUR.md) · [Energy selection](CLOCK_RAY_SORT.md) · [Phase restoration](CLOCK_RAY_POLAR.md) · [Lean](RayHold.lean) · [Reproduction](check_ray_hold.py) · [Index](README.md)

**A population can persist even though every lineage that keeps its exact starting arrangement dies out.** In this model the population inherits a way to recognise when a changing relationship can be passed on. One bit tells it when to transmit. The signal that carries the relationship needs many more distinctions.

With six independently changeable groups of connections, 64 different arrangements have the same spectrum and the same useful energy. They tell a receiver to restore different phase relationships. Making all the input settings identical instead makes the receiver unable to distinguish any of its routes.

## What the recipient inherits

Use the labelled oscillator ports and the restoring dynamics of RayPolar. Write $x$ and $y$ for two vectors of 32 phase differences, each difference formed from an oscillator pair. Let $H$ be the order-32 Walsh matrix. For a permutation $p$ of its rows, set $D_{ij}=H_{p_i j}$. Once settled, a row maintains

$$y_i-\sum_{j=1}^{32}D_{ij}x_j=z_i\pmod{2\pi}.$$

The copied wiring chooses which combination to restore. Each recipient has its own initial phases, and the settled offsets depend on the local dynamics. In the supplied restoring model, $\dot z=A\omega-\kappa\sin(2z)$ with $A=(-D,D,I,-I)$. For $|(A\omega)_i|<\kappa$, roots with $\cos(2z_i)>0$ are locally attracting in the residual. The phases tangent to the constraint remain free to move. This requires a dissipative mechanism and a capture basin. The copying test here concerns the wiring, with time to settle between changes.

A precise sense of high order is available under an extra ensemble assumption. At fixed offsets take the 32 input differences independent and uniform on the circle. In the joint record of those inputs and **one** output, the phase factor of the displayed residual is constant. Omit any one input and the missing uniform angle with coefficient $\pm1$ makes that output uniform and independent of the others. Omit the output and the inputs already have that property. Thus all proper subsets of these 33 variables have identical laws across wirings. This is an ensemble statement, with no claim about time averages or joint observations of several outputs.

## Why diversity makes a difference

Use the exact settings $a_i=3+(i-1)/31$, $b_j=1+(j-1)/31$ from RayDetour and positive connections. A settled output has rate $r_i=a_i+b_{p_i}$. Use a pilot of length 279 referenced to the local contact. A route latches at a fraction $173/200$ of its available energy. Under the comparison error bound of 0.1 radians and the end-of-packet conflict rule there, all rows can be copied exactly when the sums $i+p_i$ are distinct. Call this **clear**. If all $a_i$ agree and all $b_j$ agree, every positive route has the same drift. Every row has competing claims. This failure depends on the receiver.

Allow $m$ disjoint triples of consecutive rows, each permuting its own columns, with $1\le m\le10$. Other rows keep their identity links. The ranges of sums for different triples and fixed rows are disjoint. Within a triple, subtract a common rate and express the rest in units of $1/31$.

| Local assignment | Ordered rates | Can transmit |
|---|---|---|
| 123 | 0, 2, 4 | Yes |
| 231 | 1, 3, 2 | Yes |
| 312 | 2, 1, 3 | Yes |
| Any odd permutation | At least one tie | No |

Choosing either three-cycle in each triple gives $2^m$ distinct labelled records with one unordered spectrum. Their power is identical. There are $3^m$ clear wirings altogether. For six triples, a fixed-length message distinguishing all 729 possibilities without side information would need at least ten bits. The one-bit trigger below cannot carry this payload. The pilot carries it across labelled channels.

## The local decision and its cost

A newborn inherits the current clear wiring and a transmission policy. It must undergo at least one contact before bidding, otherwise immediate copying would bypass the test. At each contact choose a uniform triple and swap a uniform pair of its three assignments, independently across contacts. Each move is reversible given the draw. Each flips exactly one parity. A single bit reports whether any conflict remains after settling. Assume a local preview with the same receiver rule, protected storage during the pilot and no overlapping pilots. No other population needs to count the same contacts.

* Each contact must first survive an independent memory loss risk of $1-s$, with $s=0.99$. This includes waiting for the test.
* A broadcast consumes the parent. A blocked broadcast yields nothing. A clear broadcast makes two bids on independently available sites. Each has **its own** finite load as in RaySort and an independent uniform energy barrier on $[0,S]$. The detector takes a fraction $1-c$ of useful work, with $c=0.95$. The pilot supply is separate.
* Given current wiring $p$, each clear bid succeeds with probability $c w(p)$ where $w=F/S$, $S=\sum_i(a_i^2+b_i^2)=14560/31$ and $F=\frac12\sum_i r_i^2$. The identity loses 64 units to the unused port. Each clear nonidentity triple loses an additional $3/31^2$ by the table. Hence

$$w_{\min}=1-\frac{64+3m/31^2}{S}\le w(p)\le w_{\max}=1-\frac{64}{S}.$$

This is a branching model at low density with independent opportunities for descendants. There is no explicit reward for agreement. Contact order, power, attrition, receiver hardware, inheritance of the policy and availability of sites are premises. Only the internal swaps are explicitly reversible.

## Why counting contacts fails

At any fixed positive contact count, the chance of being clear is at most $1/m$. Just before that contact there must be exactly one odd triple, and the next draw must select it. Odd counts cannot work. Any first bid chosen independently of which triples changed, using only contact count or an independent schedule, therefore has expected offspring at most $2s^2/m<1$ for $m\ge2$, even with two guaranteed births on a clear bid. Expected population decays geometrically, so extinction is almost sure for finite founders. Tracking individual changes is outside this comparison.

## When the first clear return works

Let $\tau$ be the first positive return to all even parities, ignoring attrition. From $j$ odd triples the chance of moving down is $j/m$. The mean time $e_j$ to drop one level satisfies $je_j=m+(m-j)e_{j+1}$ with $e_m=1$. These means are finite since from any positive level there is probability at least $m^{-m}$ of reaching zero within $m$ steps. Put $p_{j-1}=\binom{m-1}{j-1}e_j$ and $p_m=0$. Then $p_{j-1}=\binom m j+p_j$. Summing yields $\mathbb E\tau=1+e_1=2^m$.

The survival probability depends on the return distribution. Let $d_j$ be the expected survival factor until dropping one level. A step up requires returning to $j$ and trying again. Therefore

$$d_m=s,\qquad d_j=\frac{sj}{m-s(m-j)d_{j+1}},\qquad f_m(s)=\mathbb E[s^\tau]=s d_1.$$

The first clear return gives mean offspring between $2cw_{\min}f_m(s)$ and $2cw_{\max}f_m(s)$, uniformly over starting wirings.

| Triples | Mean contacts without loss | Reach first return | Mean offspring bounds, rounded |
|---|---:|---:|---:|
| 4 | 16 | 0.86336 | 1.41682 to 1.41686 |
| 6 | 64 | 0.63518 | 1.04235 to 1.04240 |
| 7 | 128 | 0.49035 | 0.80468 to 0.80472 |

For six triples the process dominates a branching process reaching a bid with probability $f_6$ and then drawing two independent chances $cw_{\min}$. Its mean exceeds one, so there is positive probability of indefinite survival. For seven, even an informed controller with two certain births at the first available return has mean at most $2f_7<0.981$. No policy can transmit successfully earlier. At six, an 8.8% detector charge still permits survival and 8.9% forces extinction for the first-return policy.

## What persists across generations?

Conditional on the sequence of triples touched, a swap takes any permutation uniformly to the three permutations of opposite parity. At a clear return each touched triple has therefore been independently refreshed to one of three clear choices. Untouched ones retain their wiring. If $b$ triples were touched, the chance of reproducing the parent's **birth** wiring at that return is $3^{-b}$. With $b\ge1$, even two certain births give at most $2/3$ exact continuations in expectation. The probability of an unbroken line keeping the founder's wiring tends to zero. Reappearance after an intervening change remains possible.

That conclusion applies to the first-return policy and to decisions independent of the chosen pairs given the triple sequence. The recipient can copy its parent's **transmission** wiring faithfully even while the family keeps changing its birth wiring. The successful lineage preserves a rule and a family of relationships. It does not demonstrate faithful inheritance of one high-dimensional attractor across arbitrary perturbations.

## Selection among timing rules

Let the inherited policy bid independently with probability $u$ when blocked and $v$ when clear. The probability of reaching a clear bid alive is

$$L=\frac{f_m(s(1-u))}{1-u},\qquad Y=\frac{vL}{1-(1-v)L}.$$

Here $L$ counts survival through a return with $\tau-1$ blocked decisions. Skipping a return restarts the parity process. Set $Y=0$ at $u=1$. Replace $f_m$ by $Y$ in the offspring bounds. For six triples at the stated price, premature bidding with probability 0.1% per blocked decision permits survival, while 0.2% forces extinction with $v=1$. With $u=0$, missing 10% of clear returns permits survival, while missing 11% forces extinction.

The first-return rule also maximises asymptotic expected growth per generation at equal prices, allowing for variation in power. Index the clear wirings by their $m$ ternary labels. Conditional on the touched set $B$, the transition averages over those coordinates. Its matrix $P_B$ is an orthogonal projection. Averaging more coordinates can only decrease its quadratic form, by the sum-of-squares inequality for triple averages.

Couple each rule to the same potential sequence of contact draws. On a clear bid at count $N$, the discounted transition contributes $s^N P_{B_N}$, otherwise zero. Allow decisions based on the conflict history, touched triple identities and independent randomness, with the same rule for all starting labels and no access to the exact swapped pairs or powers. On success $N\ge\tau$ and $B_N\supseteq B_\tau$. Taking expectations gives $0\preceq K\preceq K_*$ in quadratic forms, where the star denotes first return. With $W$ diagonal in $w(p)$, the mean offspring matrix $2cKW$ is similar to $2c\sqrt W K\sqrt W$. The largest eigenvalue is ordered by the same comparison.

For the independent $(u,v)$ rules the mandatory first contact is blocked. Skipping the first clear return requires at least two more contacts to succeed. Conditioning on these two independent decision coins gives $K\preceq(1-u)[v+(1-v)s^2]K_*$. The factor is strictly below one for every alternative. This ranks inherited policies by expected generational growth. It does not derive the sensor, the first policy variant, a universal period or competitive fixation in a finite habitat.

## Reproduction and proof scope

From this directory with the Workshop mathlib environment available, run

~~~sh
python3 -B check_ray_hold.py
file="$PWD/RayHold.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

Lean checks 18 finite and algebraic steps covering parity, equal spectra, rate degeneracy, energy loss, scalar recurrence identities, averaging, the exact-copy bound and numerical margins. The oscillator reduction, ensemble argument, stochastic process, projection comparison and population conclusions are written arguments.

Python checks 1,554 schedules, 54 swap paths, the 64 labelled records and 1,470 exact policy cases by a separate linear system. It also checks the return formula against $1-1/U$ with $U=2^{-m}\sum_{j=0}^m\binom m j/(1-s(1-2j/m))$. Indeed the indicator of all-even parity is the average of all parity characters. Each character on $j$ coordinates has one-step multiplier $1-2j/m$. Summing their discounted means gives $U$, and splitting at the first positive return gives $U=1+f_m U$.
