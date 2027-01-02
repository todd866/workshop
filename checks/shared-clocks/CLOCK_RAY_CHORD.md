# Can a passing rhythm teach a population which relationship to restore?

[Fixed wiring](CLOCK_RAY_COPY.md) · [Noisy writes](CLOCK_RAY_MOSAIC.md) · [Lean](RayChord.lean) · [Checks](check_ray_chord.py) · [Index](README.md)

Four freely rotating phases can briefly hold a relationship that they later lose. A second population hears that passage, switches on a specific restoring force and keeps the relationship after separation. It can then teach a third population whose natural speeds differ again. The transferable instruction specifies **which oscillators pull together and which pull against them**, plus one sign.

The model supplies a common set of possible interactions, a latch, powered feedback and a contact interval. All feedback gains start at zero. A slowly changing combination in the first group can start the chain. If every combination drifts sufficiently quickly, the same rule starts nothing.

## A contact that writes the force

Use $q=2^m\ge4$ phases in radians. Let $V$ contain all nonconstant rows of the Walsh matrix $v_{ij}=(-1)^{i\cdot j}$ on binary strings of length $m$. Each row is balanced, has squared length $q$ and is orthogonal to every other row by pairing columns that differ in a bit where the rows differ. For four oscillators the bank is

$$ (+,-,+,-),\quad (+,+,-,-),\quad (+,-,-,+). $$

The receiver integrates each sender channel over a local contact of length $T$,

$$C_v=T^{-1}\int_0^T\cos(v\cdot\theta(t))\,dt.$$

One implementation at the level of ideal signals multiplies unit phasors, conjugating the negative ports. A balanced two-output mixer with unit inputs $1$ and $e^{i v\cdot\theta}$ has powers $1\pm\cos(v\cdot\theta)$, so their mean difference divided by two gives the score. The reference is internal since common phase shifts cancel. This assumes access to the signals and a powered mixer. Total output power is constant.

Allow additive error at most $1/8$ in each average. If exactly one measured magnitude exceeds $1/2$, latch that row $v$ and set $\sigma=0$ for positive sign or $\pi$ for negative. Otherwise leave the blank receiver alone. Only the sender waveform crosses the contact. Port labels and the candidate bank are shared beforehand.

## Why the copy can teach

Write $d_u=u\cdot\omega$ for the receiver's free rates. After separation its new law is

$$\dot\theta=\omega-(\kappa/q)v\sin(v\cdot\theta-\sigma).$$

A different winning row changes the restoring direction and the linearised coupling matrix. With $\delta=v\cdot\theta-\sigma$, orthogonality gives

$$\dot\delta=d_v-\kappa\sin\delta,\qquad
\frac{d}{dt}(u\cdot\theta)=d_u\quad(u\ne v).$$

Assume every ordinary recipient satisfies $8/T\le |d_u|\le\kappa/4$ for every row. The same recipient can learn any row. Before contact it cannot hold any of them. After contact the selected angle converges to $\arcsin(d_v/\kappa)$ modulo a turn except at the unstable equilibrium. Indeed the two zeros alternate stability and the scalar flow is monotone between them. On the boundaries of $[-\pi/6,\pi/6]$ it points inward with speed at least $\kappa/4$. Once inside, it stays there. There is no uniform settling deadline from arbitrarily close to the unstable point.

For any later contact beginning inside that interval the signed selected average is at least $\sqrt3/2>3/4$. Each other channel integrates to a sine difference divided by $Td_u$, hence has magnitude at most $1/4$. Even with the stated error the next latch recovers the same row and sign. Induction works through any finite chain of settled donors, excluding unstable starts. Settling between contacts is assumed. A displacement inside the basin relaxes without another visit. Erase the latch and the selected row resumes free drift.

The attracting torus has dimension $q-1$ since one angle is determined by the others. On it the rates are the orthogonal projection of $\omega$ onto $v^\perp$. For generic rates within the strict bounds the only integer relations are multiples of $v$. Every other integer vector gives a proper hyperplane of exceptional natural rates, and there are countably many. This stronger claim requires genericity. The rational test speeds check restoration only.

## Starting with no trained population

Take $T=4$ and a free quartet at rates $(1,2,4,5+1/32)$. The three row rates are $-2-1/32,-6-1/32,1/32$. The third angle moves just $1/8$ radian during contact. If it begins within $\pi/6-1/8$ of either sign centre, it stays inside that centre's acceptance interval. The other two averages are bounded by $1/4$. For uniform independent initial angles this gives seed probability at least

$$\frac{2(\pi/6-1/8)}{\pi}>0.25.$$

The founder eventually drifts through both signs. Its recipient can keep one indefinitely. Rates $(1,2,4,8)$ and $\kappa=40$ meet all recipient bounds. Permuting founder ports can seed any of the three rows. Strict margins allow small changes in rates and starting angles.

**Controls.** A population of blank ordinary recipients gives only quiet channels, so cannot seed itself. Four identical speeds with equal starting phases light all three channels and the one-slot latch rejects them. Some identical-speed preparations can still teach. Diversity here separates channels and allows continued independent motion. No universal advantage for diversity follows.

## Scope and reproduction

This extends the fixed-law example by learning the active coupling. The hardware for learning remains supplied. The receiver contracts phase volume near lock. No reversible substrate, spontaneous origin of the bank, net energy benefit, reproduction rate, or origin of elapsed time follows. The seed mechanism also means a brief signal can leave a durable false impression about its source.

~~~sh
python3 -B check_ray_chord.py
file="$PWD/RayChord.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

Seven Lean lemmas check the four-port projection identities up to permutation, the sine-difference bound, noise margins, inward signs and equilibrium algebra. The ODE, general Walsh argument, genericity, seeding probability and induction are written proofs. Python checks row algebra through size 64 and both founder signs. It follows each row and sign for sizes four and eight through twelve recipients with varying rates, 240 transfers total. It integrates the selected scalar equation by RK4, displaces it by 0.8 radians, checks recovery and uses exact sinusoid formulas evaluated numerically for the other channels. These simulations check the reduced equations.
