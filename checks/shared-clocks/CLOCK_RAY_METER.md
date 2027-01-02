# Can motion supply the weights for a receiver test?

[Ranking theorem](CLOCK_RAY_RANKING.md) · [Control map](CLOCK_RAY_ISLAND.md) · [Lean](RayMeter.lean) · [Checks](check_ray_meter.py) · [Index](README.md)

A receiver that only adds squared phase readings can meet the same survival guarantee as the earlier two-coordinate ranking. **Six consecutive readings suffice.** The same proof covers every positive multiple of six and every integer window of at least 74 readings. We do not claim that six is minimal.

## Rule and assumptions

Use RayRanking's two independent pools of 400 uniform phase pairs. A candidate follows the reversible RayIsland map before handoff. Rank candidates by the lowest cumulative excursion over the last $N$ samples, including the pair at handoff,

$$S_N=\sum_{j=0}^{N-1} x_j^2,\qquad x_{j+2}=\operatorname{wrap}(7x_{j+1}/4-x_j).$$

Representatives are centred on zero in a circle of length 105. Use one common window within each pool, chosen before observing candidates. The phase pair is uniform at handoff because the map preserves area. The receiver can accumulate the score online without fitting any coefficients. It still needs a reference, sampling and a comparison. Squared excursion is a model cost. No derivation of mechanical dissipation is assumed.

For the paid six-sample example, allow six price units per sample plus four for comparison per candidate within the previous 40-unit fee. Longer windows carry the same survival conclusion only if they fit the inspection budget. We assume histories are available before the write and no extra delay changes the source phase. The proof requires no changes to the modular shear.

## Why wrapping cannot create spurious cheap candidates

Put $Q(x,y)=x^2+y^2-7xy/4$. The unwrapped recurrence preserves $Q$ in both directions. For $Q\le450$ each coordinate has magnitude at most $\sqrt{450\cdot64/15}<44$, by completing the square. Thus from such a pair the unwrapped orbit stays in the centred chart forever and agrees with the wrapped one, including backwards.

If $S_N\le100N$ and $N\ge6$, some adjacent pair has sum of squares at most $200N/(N-1)\le240$ by summing over pairs. Its $Q$ is at most 450. Consequently the entire history is unwrapped. It remains to check that every competitor relevant to the survival bound is this cheap.

## Six readings and long windows

For an unwrapped block of six with middle pair $x,y$, direct expansion gives

$$S_6=\frac{425(x+y)^2+5913(x-y)^2}{512}.$$

Since $16Q=(x+y)^2+15(x-y)^2$, this places $S_6$ between $(5913/480)Q$ and $(425/32)Q$. Their coefficient ratio is less than $27/25$. Every block has the same $Q$, so the bounds add.

For arbitrary long windows put $P(x,y)=(17x^2-28xy)/15$. Then

$$x^2-\frac{32}{15}Q=P(y,7y/4-x)-P(x,y),\qquad -4Q\le P\le2Q.$$

Summing cancels the interior terms. The coefficients bounding $S_N$ are $32N/15\pm6$, with ratio at most $27/25$ for $N\ge74$.

## What that buys

In either case write $LQ\le S_N\le UQ$. The transition density in RayRanking only needs displacements between two points in the stable ellipse $Q<10$. Such a displacement has $Q\le40$ and hence an unwrapped history. Its score is at most $40U<100N$. Every candidate beating that score must therefore also be unwrapped. Its quadratic value is at most $(U/L)Q$.

Consequently at transformed radius $r=\sqrt{Q/10}$ the fraction of candidates beating the given score is at most $(27/25)hr^2$, where $h$ is the uniform mass of $Q<10$. Ties have zero probability in this range. This is exactly the density hypothesis of the [ranking proof](CLOCK_RAY_RANKING.md). The same lower bound follows for indefinite certified propagation, **3%** from a uniform founder in one stable region, or **above 1 in 1,500** from the whole torus with installed controllers and starting reserves.

A single squared reading still fails by the one-coordinate obstruction. The motion between readings supplies the second coordinate's influence. Neither the score nor the stable record forces all candidates onto one microscopic trajectory.

## Verification

Lean checks the quadratic identities, local no-wrap bound, six-term expansion, coefficient bounds and telescoping sum by induction given the linear recurrence and conserved value. The history argument, area comparison and application of the previous survival proof are written. Python checks 11,025 phase pairs at each of four window lengths using exact backwards iteration and verifies positive branching subsolutions on a 63-state fixed-orientation control for each window. Those controls do not establish the continuum result.

~~~sh
python3 -B check_ray_meter.py
file="$PWD/RayMeter.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~
