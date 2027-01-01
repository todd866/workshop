# Can two different designs be selected for the same return time?

[Spring contest](CLOCK_RAY_SPECTRUM.md) · [Inherited settings](CLOCK_RAY_GERM.md) · [Lean](RayTariff.lean) · [Finite checks](check_ray_tariff.py) · [Index](README.md)

A ring has 16 output shafts. A randomly selected pair can fund a pulse if its speed gap reaches one. Let the ring inherit which inputs drive each shaft and how strongly. How little drive can guarantee payment under independent losses?

| Supply rule | Upkeep per input | Least total cost per shaft | Winning input count | Relative strengths |
|---|---:|---:|---:|---|
| Adjustable allocations | $p>0$ | $100+4p$ | 4 | $1,2,4,8$ |
| Equal allocations | $0<p<4/117$ | $100+15p$ | 15 | All equal |

Both optima have the **same 16 ideal speeds**. The differences between the block phases return together after $3\pi/4$ during free motion. The selection rule has no target frequency. The number of outputs, speed threshold, allowed losses and mechanical units set the scale. The result concerns relative phases before capture. Neither the noisy system nor the full population has to repeat.

## What the pulse can change

Keep the 16 inherited collective bits $b_i$ of [RaySpectrum](CLOCK_RAY_SPECTRUM.md) and use the 32 additional bits of [RayGerm](CLOCK_RAY_GERM.md) for wiring and gains instead of the spending rules. The pulse and recovery bounds apply before the new loading. The old spending process is switched off. Assume a recipient has a compatible decoder, switches and drive. The code chooses a setting of that apparatus.

Consider first all real gains. Each output uses the same set $J$ of $k$ distinct offsets modulo 16, real nonzero signed coefficients $a_j$, and signs $s_i=2b_i-1$. Its ideal speed and the sum of the gain magnitudes are

$$v_i=\sum_{j\in J}a_j s_{i+j},\qquad S=\sum_{j\in J}|a_j|.$$

Each individual term can be attenuated by a factor in $[31/32,1]$, independently across inputs and outputs. This changes the previous model. We read the recovered signs and then apply independent arm losses. A common error in a shared phase need not allow these independent extremes. Only shaft motion is loaded. The other directions remain as in the earlier model.

The collector still uses the spring with inertia $I=4B$ and pulse cost $B=67584$. It can capture exactly when the two actual speeds differ by at least one. The selected pair is uniform and it gets a quarter spring period to reach the price. Robust success means payment on every pair for every allowed loss.

## Two ways to supply an input

Measure drive cost in units of $I/2$ per shaft. Feed speeds $r_j\ge0$ through a mixer with row $u$ of norm at most one, so $a_j=r_j u_j$. The earlier orthogonal completion accounts for uncollected energy. Write $D$ for drive cost alone. Add $kp$ for upkeep.

* With adjustable supplies, Cauchy–Schwarz gives $D=\sum r_j^2\ge S^2$. Equality is feasible with $r_j=\sqrt{S|a_j|}$ and $u_j=a_j/r_j$.
* With the same input speed on all arms, the minimum is $D=k\sum a_j^2$. Use the common speed $\|a\|_2$ and row $a/\|a\|_2$. This also costs at least $S^2$.

These are costs of a specified one-shot drive. A cheaper bypass, reusing unused energy or charging for the decoder itself could change the winners. There is no claim that this apparatus is efficient in absolute terms.

## Why a common return appears

Each actual speed ranges over the full interval with centre $63v_i/64$ and radius $S/64$. Order the ideal speeds increasingly as $v_{(0)},\ldots,v_{(15)}$. Robust success is equivalent to

$$\frac{63}{64}(v_{(i+1)}-v_{(i)})\ge 1+\frac{S}{32}.$$

Summing all 15 gaps and using $|v_i|\le S$ gives $S\ge10$. This requires $D\ge100$. Each ideal gap is therefore at least $4/3$. Counting from either end gives

$$\left|v_{(i)}-\left(-10+\frac{4i}{3}\right)\right|\le S-10.$$

At equality every position is forced. This argument uses only the intervals, speed range and payment threshold. It does not assume integer or commensurate rates.

In the phase coordinates of the earlier model let $\Phi_i=p_i+q_i+u_i+v_i^{\rm phase}$ be the sum of the four angles in block $i$. Each unit of shaft speed adds $1/2$ to each angle rate. Other motions orthogonal to the shaft give zero sum, and any common rotation cancels in differences. Thus the ideal relative rate of two such sums is twice the shaft speed difference. At $S=10$ these rates are multiples of $8/3$, including adjacent differences of $8/3$. The least common positive return time of their relative phases modulo $2\pi$ is $T=3\pi/4$. No common initial angle is required.

More generally the unwrapped relative advance at $T$ misses the corresponding full turns by at most $3\pi(S-10)$. With constant actual speeds within $\epsilon$ of the nominal ones the bound becomes $3\pi(S-10+\epsilon)$. Arbitrarily small generic perturbations can remove exact returns. The spring changes the speeds after engagement. We assume a free interval if this return is to occur, and the collector does not look for it. Physical time is already present.

## Why four inputs can win

At most $2^k$ ideal speeds are possible, so $k\ge4$. At four, all 16 local sign words must occur. Flipping a coefficient sign just permutes those words. At $S=10$ the subset sums of $3|a_j|/2$ must be the integers zero through 15, each once, by subtracting the lowest speed and dividing by $4/3$. The first positive weight must be one. Once the smaller weights cover zero through $m$ uniquely, the next must be $m+1$ to avoid a duplicate or a gap. This forces $1,2,4,8$ in some order. The [previous winning ring](CLOCK_RAY_SPECTRUM.md) attains this with four consecutive taps. Adjustable supplies attain $100+4p$, and any positive upkeep excludes wider designs at this price.

This conclusion about width holds on an interval. A total budget in $[100+4p,100+5p)$ permits the four-input winner and excludes every wider robust competitor. Away from the exact minimum continuous ratios need not be unique.

## Why fifteen can win instead

For equal supplies consider $4\le k\le14$. Scale the absolute coefficients to $t_j=3|a_j|/2$. Write $m$ for the smallest and $w$ for the sum of the others. Then $m+w\ge15$. The second largest ideal output is at most $S-2\min|a_j|$, since at most one distinct output can use all positive contributions. It must be at least 14 gaps above the smallest. Hence $w\ge14$.

Cauchy–Schwarz on the remaining arms gives

$$D\ge\frac{4k}{9}\left(m^2+\frac{w^2}{k-1}\right)
\ge 100+\frac{4(15-k)^2}{9(k-1)}.$$

For the last step expand the squares at $(1,14)$. The linear remainder after multiplication by $k-1$ is $2(k-1)(m+w-15)+2(15-k)(w-14)$, which is nonnegative. Even after saving $(15-k)p$ in upkeep this loses for $p<4/117$. A sixteenth input cannot improve the drive floor and costs extra.

Use eight positive signs followed by eight negative signs on the ring. Take offsets 0 through 14, the first eight coefficients $+2/3$ and the other seven $-2/3$. The ideal speeds are exactly the forced grid in a different order. This attains $100+15p$. At this minimum equality in Cauchy–Schwarz forces equal magnitudes. By contrast a four-input competitor must pay at least $1360/9$ in equal drive alone. Indeed its 16 equally weighted ideal outputs have mean square $\sum a_j^2$, and their pair gaps are bounded below by those of the forced grid. That grid has mean square $340/9$.

At $p=1/32$ the wider design still wins with up to $1/512$ extra budget. The proof bounds the other widths directly. It gives no full phase diagram at higher prices.

## From feasibility to inherited competition

Here is one finite decoder that can represent both optima. The first 16 settings bits select the offset mask. For its $k$ active offsets in increasing order, use the next $k$ bits for signs. Split the remaining bits into $k$ equal fields of width $\lfloor(16-k)/k\rfloor$ and ignore the remainder. Each integer field plus one gives a relative magnitude. A field of zero width gives one. The empty mask produces no drive. Scale the resulting vector to spend the available drive under the chosen supply rule. All sites use the same decoder. The two supply laws are different environments.

Choose a uniform pair and independent fair endpoint attenuations on every loaded arm. Every robust design transmits with probability one. For the budgets below, any nonrobust design has a failing endpoint choice. Indeed, at the offending ordered pair take the lower ideal speed to its upper endpoint and the higher to its lower endpoint. The resulting signed gap is less than one and at least $-S/32>-1$, since $S\le\sqrt{125}$. Thus the absolute gap fails too. A fixed failing pair and its arm choices have probability at least $1/(120\cdot 2^{2k})$. For a population with initial robust fraction $f$ strictly between zero and one and mean rival success $r<1$, the fraction among successful transfers is

$$f'=\frac{f}{f+(1-f)r}>f.$$

With one successor per success, independent fresh trials and perfect inheritance of the 48 bits, a type of success $q$ survives $L$ sites with probability $q^L$. This is selection among initially present types. Starting without a winning setting and without mutation cannot produce one. Neither the number of sites nor the power supply grows in this argument.

### How common are the winners?

* **Adjustable, $p=6$, total budget 125.** Even 16 inputs can afford upkeep. Only four can guarantee transmission. They have $S^2=101$. The 330 sorted integer gain choices allowed at this width give just one successful ratio, $1,2,4,8$. For each candidate the check sorts all signed sums, computes the smallest gap and tests the squared exact interval inequality. For the 1,820 masks there are 116 rotation classes. Rotating the offsets permutes the output rows. Intersecting the bit sets of rings distinguishing each pair gives 800 workable masks and 86,016 mask and ring pairs. Including 24 permutations and 16 signs gives 33,030,144 winning labels out of $2^{48}$.
* **Equal, $p=1/32$, total budget $100+15/32$.** All 15 magnitudes must agree. Full range requires opposite signs on the 15 active positions at the extreme rows. The two shifted strings must also differ on the omitted position because their Hamming distance is even. The ring therefore has a shift taking it to its complement. Its least period is 16 since all output rows differ. Twice the shift is a period, so the shift must be eight. For each of the resulting 256 candidates, a peak position and an omitted input fix the tap signs. The check finds 64 viable rings and 4,096 choices of ring, peak and omission. There are 8,192 winning labels including the unused setting bit.

Under uniform 48-bit initial labels these fractions are $63/2^{29}$ and $1/2^{35}$. Scarcity depends on the encoding and the initial ensemble. These numbers are not estimates for the origin of life. The two extreme examples are compatible with different internal motions in the remaining free directions. A common return of some differences does not establish large dynamical dimension.

## Reproduction and limits

From this directory with Python 3.10+ and the Workshop Lean 4.36.0 environment, run

~~~sh
python3 -B check_ray_tariff.py
file="$PWD/RayTariff.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

[Lean](RayTariff.lean) checks 18 results, including the ordered gap argument, exact grid and return error, scalar cost bounds and change in share. The [finite check](check_ray_tariff.py) enumerates the reduced searches above, tests both decodings, and checks the endpoint margins and ideal return in rational units. The mechanical interpretation, Cauchy–Schwarz reductions, subset-sum argument, enumeration reductions and subsequent transmission rely on the written assumptions and arguments. No part derives a universal clock, a new spatial dimension or the origin of the decoder.
