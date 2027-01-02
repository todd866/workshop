# Can a slow beat replace a turn counter?

[Earlier counter](CLOCK_RAY_TICK.md) · [Finite receiver](CLOCK_RAY_DWELL.md) · [Lean](RayVernier.lean) · [Checks](check_ray_vernier.py) · [Index](README.md)

Equal beat periods can give either perfect access or permanent exclusion. Keeping the same rates and changing only the initial phases switches between those outcomes. The advantage of diverse periods in this example is **guaranteed access without arranging the phases first**.

| Beat speed magnitudes | Initial phases | Admitted out of 2,400 |
|---|---|---:|
| Equal | Aligned | 0 |
| Equal | Staggered | 2,400 |
| Varied | Aligned | 2,245 |
| Varied | Staggered | 2,215 |

These are exact schedules for 12 sites and the first 200 positive crossings per site. They measure access alone. A successful admission need not produce a write.

## A schedule made from relative phases

Keep the even ring and oscillator law of RayTick. Write $\psi_i$ for twice the sum of the four angles at site $i$, in **turns**. This circle variable survives the feedback and the half-turn preparation. Instead of counting millions of turns, form

$$\beta_i=\psi_{i+2}-\psi_i\pmod 1,\qquad
f_i=30(b_{i+2}-b_i)/(2\pi).$$

Here $f_i$ is the signed beat rate in turns per model time. A common phase offset cancels. Both sites are in the same speed class. Assume $0<|b_{i+2}-b_i|\le2\cdot10^{-6}$. The small detuning supplies a slow timescale.

Site $i$ proposes at a zero crossing of its beat in either direction. Admit it only if all four sites at distances one and two have beats strictly farther than $h=1/100$ turn from zero. This test uses the present phases. It needs no stored proposal history. It can be evaluated from the quadratures of the relative phasors. The rule gives the same admitted crossings under reversal of the phase trajectories. The writes that follow are directional.

### A finite window without counting turns

At an admitted crossing look back to the shortest time in which any of these five beats has travelled $h$ turn. Equivalently, use the largest absolute beat rate $F$ among them and take the preceding arc of length $h$ on that beat. The elapsed length for analysis is $D=h/F>940$ by the detuning bound. No neighbour in the set could have crossed zero in this interval. The target itself has taken less than one turn. Thus all inputs are unchanged throughout the window.

Reserve the first half of that arc for settling. On the second half use RayDwell's triangular weight with $T=D/4$. The linear phase travel gives precisely the same normalised integral in arc or time units. The wait exceeds one and $T>64$, so the label and probability bounds still apply. This uses access to recent waveforms, local phase comparisons and a weighted integrator. It removes full-turn counting. At startup ignore windows with insufficient history. The table counts geometric admissions with prehistory.

## A guarantee for every starting configuration

For every target $i$ and each of its four neighbours $j$ suppose $r=f_j/|f_i|$ is irrational or has reduced denominator at least five. The condition concerns only nearby beats. For independent continuous speed draws with densities inside narrow bands satisfying the detuning bound almost surely, the excluded ratios and zero differences have probability zero. Each equality is a proper linear constraint since distinct local differences are not proportional.

Choose a positive integer stride $k_j$ so that the fractional part of $k_j r$ lies in $[1/9,1/5]$. For denominator $q\ge5$, use the inverse of the reduced numerator modulo $q$ to reach residue $\lfloor q/5\rfloor$. For an irrational ratio, two of the first 21 fractional multiples lie in the same one of 20 equal intervals. Their positive index difference gives a step of magnitude less than $1/20$ in one direction. Repeat it until reaching $1/9$ in the positive direction, or travelling at least $4/5$ in the negative direction. In both cases the resulting fractional part lies in the required interval.

From any target crossing consider the offsets, in target periods,

$$n=\sum_{j=1}^4 x_j k_j,\qquad x_j\in\{0,1,2,3,4\}.$$

Holding the other three coordinates fixed, each neighbour can veto at most one of its five choices. The separation of any two choices in that neighbour's phase is greater than $2h$, by the stride bounds. Thus at most $4\cdot125$ of the 625 tuples are vetoed. At least one survives even if many tuples specify the same time. Every site therefore has a gap bound of $(1+4\sum_j k_j)/|f_i|$ in elapsed units. The strides are proof witnesses only. No site computes them. Very small beats or near coincidences can make the bound arbitrarily long across preparations.

RayTick's selection argument applies unchanged after warmup. It needs bounded access gaps on the fixed ring, a schedule independent of learned labels, valid finite readings and disjoint simultaneous write dependencies. Each holds here. For the same target-side rule and weights this yields the two weak elapsed-time selection signs. It does not say that selection favours the highest admission count.

## Equal periods and spontaneous spacing

For the equal-speed control the beat rates have both signs. Reverse the sign of each negative beat so all advance together. The distances between these oriented phases are constant. A close pair at distance one or two therefore vetoes each other forever. With all oriented phases separated locally by more than $h$, every proposal succeeds.

For independent uniform initial $\psi_i$ on the 12-site ring, each local pair of oriented beats is jointly uniform. Even when two differences share a site, conditioning on the shared phase leaves two independent uniform endpoints. Each pair is too close with probability $2h$. A union bound on 24 pairs gives **at least 52% probability of perfect access forever** at equal beat magnitudes. Conversely any one specified pair has a 2% chance of permanent mutual exclusion. Independence across all pairs is unnecessary. This is a probability over initial phases, with the speed pattern given.

To reproduce the table add offsets in billionths to alternating bases 1.05 and 2.15. The equal case repeats $(0,0,1000,1000)$ and the varied offsets are in the script. Aligned starts use zero site phases. The staggered site phases solve $\psi_{i+2}-\psi_i=-\operatorname{sign}(f_i)i/3$ modulo one for the equal case. Reuse exactly those site phases in the varied case.

## Verification and limits

~~~sh
python3 -B check_ray_vernier.py
file="$PWD/RayVernier.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

Six Lean lemmas cover cancellation, reversal, timing, separation and the finite grid argument. The grid proof encodes a hypothetically blocked tuple by its blocker and three remaining coordinates, contradicting injectivity into 500 states. Python checks the four schedules and 84 rational grid certificates. The dynamics, stride construction, probability and transfer of the previous selection result are written arguments.

The construction assumes a slow beat range, a spatial wiring rule, phase detectors, powered oscillators and continuous motion. It does not explain the origin of those rates, a universal clock or an arrow of time.
