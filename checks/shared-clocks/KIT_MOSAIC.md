# Can a shared clock emerge from an unorganised line?

[Lean checks](KitMosaic.lean) · [Exact enumeration](kit_mosaic.py) · [Contact physics and single-boundary case](KIT_SPREAD.md)

Give every cell its own fair, independent binary setting. Give every neighbouring pair a local oscillator and a finite store. No common setting is imposed. The line can start with many boundaries at once. A connection pays only when it carries a payload all the way across the line.

**At 64 cells, spreading the stored wave gives at least a 75.39% chance of joining the line. Reversibly refocusing it gives at most 38.48%.** These are bounds at 72 units of stored signal energy per contact. They hold for every order of local encounters that keeps trying and cannot anticipate the next copying coin. A strategy that loses within mixed groups gains population share with the first device and loses with the second under the stated reproduction rule.

In the large population limit the minimum equal initial signal energy per contact for half success grows as $\Theta(\sqrt n)$ with spreading and $2^{\Theta(n)}$ with refocusing. These orders survive arbitrary changes to the encounter order within the model. At a finite budget the order still matters, as the five-cell example shows.

## What must happen for a common period to appear?

Use the two lossless mixers, switch threshold and separate travelling signal of [KitSpread](KIT_SPREAD.md). Number the $n-1$ contacts or seams from left to right. When its private rotor fires, a seam with equal endpoints does nothing. At a disagreement either endpoint is equally likely to be the target. An adjustable target takes the neighbour's setting. A rigid target stays put. The seam spends one visit of its budget either way. The first visit beyond its cap cuts that seam permanently, even if the copy succeeded. A trace failing this test can be stopped immediately.

Each seam retains a fraction $e_m=\binom{2m}{m}/4^m$ of its initial energy after $m$ mismatches in the spreading device. The second device applies an additional lossless rotation bringing the surviving signal back to one bin after every mismatch. Its fraction is $2^{-m}$. All outgoing modes, copied distinctions and switch changes remain available in the reversible description. With initial stock $B$ and operating threshold one, use the largest $K$ with $Be_K\ge1$, or $\lfloor\log_2 B\rfloor$ for refocusing. Provide at least $K+2$ amplitude bins through the first failure. This compares stored signal energy only. Preparing blank inputs, making the controller and furnishing the independent coins are separate resources.

The timing channel transmits at matching live seams and reflects elsewhere. With reflecting ends and one-way delays $\tau_i>0$, full agreement with every seam live joins the right- and left-going paths into one closed circuit. A travelling crest unique in height then visits each directional port once per $2\sum_i\tau_i$. A constant field supplies no readable pulse. The private rotor phases keep changing at their own rates. The path, travel times, available waves, chronological direction and initial low-entropy supplies are given. This derives the acquisition of a common return period in physical time. It leaves the origin of the path and of time itself open.

## A small timing effect

First take five adjustable cells. Set $B=2$, so each device permits one mismatch per seam. Pick the first firing order and repeat it. All 32 starting rows and all 16 tapes of four independent fair choices have equal weight. Scanning starts just after the last attempted mismatch. Matches cost nothing. If four mismatches have occurred, the only way to succeed is already to agree.

| Repeating seam order | Successful cases out of 512 | Probability |
|---|---:|---:|
| 1, 2, 4, 3 | 250 | $125/256$ |
| 3, 4, 2, 1 | 262 | $131/256$ |

Lean evaluates both trees by kernel reduction. The Python replay also enumerates a separate bit at each seam and checks every permutation. On a successful path a seam never needs a second bit. On failure the offending bit is immaterial. Averaging all 24 orders uniformly gives $773/1536$.

Only five cycles of the stated order are ever needed. Assign first firings at $1/5,2/5,3/5,4/5$ in that order and periods in $(1,1.01)$. The first five cycles keep their order even with sufficiently small perturbations of these offsets. The periods can be mutually incommensurable. This supplies a timing pattern without requiring an ongoing master signal.

For the five-cell population comparison use equal numbers of two kinds of lines. All five cells on the first are adjustable. On the second only the endpoint at site one is adjustable. The other four must already agree for the second line to succeed. This has probability $1/8$. The remaining site either already agrees or needs the coin to select it on the first attempt. Hence the mixed success probability is $r=3/32$, independent of order.

Each cell earns baseline $b$, pays $c$ if adjustable and gains $g>0$ if the route permanently transmits an end-to-end payload. Take $b>c>0$ and pool offspring in proportion to expected output with faithful copying of type. An adjustable cell loses $c$ against its rigid neighbours. Across lines, compare the six adjustable cells' expected output with six times the per-capita rigid output. Adjustment gains share precisely when

$$5g(p-r)>6c,$$

where $p$ is success on the all-adjustable line. At $c/g=65/192$ this reduces to $p>1/2$. The two firing orders above therefore give opposite changes in type frequency. We supply the encounters, payoff and assortment. There is no separate payment for synchrony.

## Can every triple of oscillators tell the same story?

Give each of four oscillators two possible first firing times. Place these eight options in the following order, one time per slot.

| Slot | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Seam | 3 | 4 | 2 | 3 | 4 | 1 | 2 | 1 |

One bit per oscillator selects its earlier or later option. Use times $j/9$ and periods in $(1,1.01)$, fixed across treatments. The first five cycles preserve the selected order since the maximum relative drift is less than $0.05$. Compare a uniform choice among the eight even parity bit strings with a uniform choice among the eight odd ones, independent of the cell settings and copying coins. In either ensemble every restriction to three bits occurs once because the missing bit is forced by parity. Thus even the joint **free rotor schedules** of any three seams have identical laws. This says nothing about the subsequent messages at those seams, which can carry information about the fourth.

| Ensemble | Success on the all-adjustable line | Effect on adjustment at $c/g=1415/4096$ |
|---|---:|---|
| Even | $2080/4096$ | Loses share |
| Odd | $2084/4096$ | Gains share |

Lean counts the two ensembles, including the map from the slot choices to encounter order. The success gap is **one part in 1,024**. Reversal of selection requires $c/g$ strictly between $(5/6)(2080-384)/4096$ and $(5/6)(2084-384)/4096$. The displayed value is the midpoint. Both success probabilities exceed half, so this example would not reverse selection at the earlier fee. Exact enumeration of all $8!/(2!)^4=2520$ assignments of two slots per seam found no larger absolute parity gap and no pair strictly straddling half for this cap and initial law. We imposed the parity ensembles. The example establishes sensitivity to a fourth-order timing relationship, leaving its origin open.

## A bound that holds for every encounter order

Return to $n\ge2$ adjustable sites. First ignore exhaustion and count only mismatches. Require that another mismatch is eventually attempted whenever the row is nonconstant, and that the choice of the next seam is made before its independent fair coin. Any positive finite rotor periods, with ties settled before the coins, meet these conditions. At every such visit the number $X$ of ones goes up or down by one with equal chances. This absorbed walk reaches $0$ or $n$ almost surely. Let $L_i$ count visits to seam $i$ by absorption. A run succeeds with cap $K$ exactly if $\max_i L_i\le K$. The unrestricted run can be coupled to the physical one up to its first overrun.

For independent fair initial bits, $\mathbb E (2X_0-n)^2=n$. Each mismatch increases that square by four in conditional expectation. Stop at absorption or after $(n-1)K$ mismatches, whichever comes first. Success requires absorption by then and contributes $n^2$ to the square on each successful path. It follows that

$$p\le \frac{n+4(n-1)K}{n^2}.$$

For any exactly balanced start replace the numerator's initial $n$ by zero. A linear number of affordable visits per seam is therefore necessary for half success. The total walk length alone does not say how those visits are distributed.

### Paying for a particular seam

For seam $i$ between cells $i$ and $i+1$, take the clipped interval $[i-r+1,i+r]\cap[1,n]$. Write $P_{i,r}=x(m-x)$ for the number of disagreeing pairs among its $m$ cells, of which $x$ are ones. Define
$$
 V_i=\sum_{r=1}^{n-1}\frac{P_{i,r}}{r(r+1)}+\frac{P_{i,n}}n.
$$
This lies between zero and $A=5n/4$, since $P_{i,r}\le r^2$ and $P_{i,n}\le n^2/4$. The weights from radius $r$ onward sum to $1/r$.

Suppose the active seam is $j$, at distance $h=|i-j|$. Every window of radius greater than $h$ contains both endpoints. Its pair count drops by one on average, since $x$ changes by a fair unit step. Smaller windows are unchanged. At radius $h>0$ one endpoint is inside, so the count can increase by at most $(2h-1)/2$ on average. Thus the conditional expected drop of $V_i$ is exactly one at $j=i$, and at least

$$\frac1{h+1}-\frac{2h-1}{2h(h+1)}=\frac1{2h(h+1)}$$

elsewhere. Sum over any bounded horizon and then take increasing horizons. The expected number of remaining visits to any specified seam is at most $A$, even conditional on any history before or during the walk. This is the first place where spatial organisation matters.

### A usable 64-cell certificate

Here $A=80$. Markov's inequality bounds the chance of 160 further visits to one seam by $1/2$. Apply the conditional bound after each block of 160 visits. The chance any of the 63 seams reaches 1,280 visits is at most $63/256$. With $B=72$, spreading can pay for 1,280 visits because $1/e_m^2\le 4m+1$ and $4(1280)+1\le72^2$. Refocusing can pay for six. The square estimate and the block estimate give

$$p_{\rm spread}\ge193/256,\qquad p_{\rm focus}\le197/512.$$

For this comparison use equal numbers of all-adjustable and half-adjustable lines, with the same independent initial settings. The mixed lines now have 32 rigid cells, in any fixed locations. They can succeed only if all 32 rigid settings agree, so $0\le r\le 2^{-31}$. Adjustment gains share if $2g(p-r)>3c$, by averaging the adjustable offspring over the two kinds of lines with weights $2/3$ and $1/3$. At $c=g/3$ the bounds give opposite signs for the two devices. This holds even if the mixed-line success probabilities differ between devices. The finite bounds are deliberately conservative.

## Why the busiest seam only needs a linear budget

Here is the written argument removing a possible logarithmic factor from using a separate tail bound at each seam. Stop at consensus or the first time a seam receives $k\ge1$ visits. Pad with zero increments to a fixed horizon $(n-1)k$. Let $M_i$ be the sum of actual changes of $V_i$ minus their successive conditional means, and let $N_i$ be the stopped visit counts. The drift bound gives $N_i\le A+M_i$. Each increment of $M_i$ is a predictable coefficient times a fair sign, since the two choices have equal probability. Signs are taken consistently across all windows at each visit.

**Noise across space.** At radius $r$ the coefficient for a given active seam $j$ has absolute value at most $2r$ and vanishes for $|i-j|>r$. For an interior edge it is $m-2x$ up to a common sign. If two centres are $s\ge1$ apart and $j$ is interior to both, the difference is at most $2s$ because the windows' symmetric difference contains at most $2s$ cells. These bounds hold for every possible state.

Over the possible active seams $j$, take the Euclidean norm of a deterministic envelope for each coefficient difference. At one radius it is at most $16r\sqrt{\min(s,r)}$.

* If $s\ge r$, at most $4r+2$ positions are in either support and the amplitude bound is $4r$.
* If $s<r$, at most $2s+4$ positions in the union are outside the common interior. Use $4r$ there and $2s$ on at most $2r+1$ remaining positions. Squaring and summing gives the stated estimate.

The triangle inequality with the weights in $V_i$ bounds the norm of the combined envelope by
$$
 R_s=16\sqrt{s}\,(3+\log(n/s)).
$$
Indeed $\sum_{r\le s}r^{-1/2}\le2\sqrt{s}$, the remaining harmonic sum costs at most $\log(n/s)$, and the last full-line weight contributes at most $16\sqrt{s}$. For one centre alone, $2r\sqrt{2r+1}\le4r\sqrt r$ similarly gives $R_0=12\sqrt n$.

**Fourth moments.** Each seam fires at most $k$ times in the stopped calculation, so squared coefficients along a path sum to at most $v=kR_s^2$ for $M_i-M_{i+s}$, and $kR_0^2$ for one centre. For a running sum $y$ and remaining variance allowance $v$, use $y^4+6y^2v+3v^2$. On taking a step $\pm a$ and spending $a^2$ of the allowance, its conditional expectation drops by $2a^4$. At the end it dominates the fourth power. Thus the fourth moment is at most three times the square of the initial allowance. Lean proves this for any finite binary tree with the pathwise allowance. External timing randomness can be fixed in advance independently of future copying bits.

**A simultaneous bound.** Let $N=2^J$ be the least power of two at least $n$. Write $i-1$ in $J$ bits. Start at seam 1 and reveal these bits from largest to smallest, adding the indicated powers of two. All intermediate seams lie between 1 and $i$. At level $\ell$ there are at most $2^\ell$ different nonzero jumps of length $s=N/2^\ell$. The expected maximum absolute jump in $M$ at that level is at most the fourth root of the sum of the fourth moments, hence at most

$$32\sqrt{2kn}\,(3+\ell)\,2^{-\ell/4}.$$

Here $N<2n$ and $\log(n/s)\le\ell$. Include the starting seam, whose expected absolute value is at most $24\sqrt{kn}$. Summing over levels gives $\mathbb E\max_i|M_i|\le C\sqrt{kn}$ for a universal finite $C$, because the series converges. No independence between seams is required.

The probability of reaching $k$ visits anywhere is at most $(A+C\sqrt{kn})/k$. Setting $k$ to a sufficiently large fixed multiple of $n$ makes this less than half. Together with the earlier necessary bound this proves that the median cap is of order $n$, uniformly over the permitted schedules for independent fair or exactly balanced starts. The inequalities $m+1\le1/e_m^2\le4m+1$ and the refocused stock $2^m$ now give the claimed energy orders. The constants from this last argument are large. Use the finite certificate above for the 64-cell comparison.

## Scope and replay

* Run `python3 -B kit_mosaic.py` with Python 3.11 or newer. This compares two independent finite enumerations, checks 2,520 assignments of timing slots and tests 26,106 window drifts and 26,640 coefficient differences. The adaptive search permits choosing an exhausted seam if it disagrees, which causes failure. In the four-cell row 0101 with cap one every order gives half success, including both extremes of the adaptive calculation. In 1101 the fixed orders 132 and 231 give $5/8$ and $3/4$.
* From Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with Lean 4.36.0, run `lake env lean -j1 -DwarningAsError=true /absolute/path/to/KitMosaic.lean`. The 20 declarations cover the two five-cell counts, the parity orders and counts, selection algebra, pair-count and weighted drift identities, the finite-tree fourth moment and finite arithmetic. The physical interpretation, identification of the code with the contact rules, probabilities for mixed lines, window geometry, simultaneous bound and asymptotic argument are written deductions. The 64-cell numbers are probability bounds.
* The clocks are assumed to have different possible phases. The timing distributions need no prior knowledge of the initial cell settings. The example does not derive which distribution evolves, how the path forms or why the outward record stream is prepared. No biological or cosmological inference is required for these results.
