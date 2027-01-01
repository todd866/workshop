# Can oscillators find the connections that pay for a transfer?

[Previous fuel contest](CLOCK_RAY_FUEL.md) · [Phase model](CLOCK_RAY_COPY.md) · [Lean algebra](RaySeek.lean) · [Reproduce](check_ray_seek.py) · [Index](README.md)

A site with the wrong wiring rarely earned enough for a pulse in our earlier contest. Only **one in 757,120** independent, uniformly sampled pairs of signed masks matched the hidden coupling exactly. That number was a probability of structural compatibility, not a measured search time.

Here two controlled perturbations suffice to find a compatible pair. The site reads 16 power differences after each perturbation. It needs neither a table of connections nor the identity of the inherited pattern. The guarantee covers any permutation and sign reversal of the rows and columns of the Walsh coupling. The procedure uses its special algebra.

**The effect on selection depends on the receiver.** With one fixed output the previous 1,120 local traps survive. Allow the site to collect whichever output is brighter and every one of the 65,536 labels can finance a pulse under the bounds below. A change in the receiver removes the advantage of a particular inherited pattern. It leaves the internal patterns distinct.

This is active calibration with a supplied controller. It leaves open how the controller and the coupling arise. In particular, the controller uses equal local sampling intervals and deliberate kicks. There is no global start signal for the different sites.

## The two interventions

Write $x=p-q$ and $y=u-v$ for the two banks of 16 relative angles. The actual, unknown matrix $B$ is a signed row and column permutation of $H_{ij}=(-1)^{i\cdot j}$ on four-bit indices. Then $BB^T=16I$. Use the [earlier evolution](CLOCK_RAY_COPY.md) with $A=(-B,B,I,-I)$, $z=y-Bx$, $\kappa\ge1$ and $|\Delta_j|\le0.1\kappa$. This gives

$$\dot z=\Delta-\kappa\sin(2z),\quad
\dot x=w_x-B^T\dot z/17,\quad \dot y=w_y+\dot z/17,\quad w_y=B w_x.$$

Here $w_x,w_y$ are the constant tangent rates of the relative angles. Our controller knows the paired ports and which bank is which. The interactions inside a site use $B$. The controller never reads it.

For each trial take an angle from the opposite bank at equal intervals before, at and after the kick. Read the sine of the second difference $E=r_+-2r_0+r_-$. One implementation stores two successive unit phase increments and compares them on a quadrature splitter. Its two normalised powers are $(1\pm\sin E)/2$. This assumes coherent local storage and phase comparison. Constant angular drift cancels. All coefficients in the echo are integers so angle wraps do not matter.

1. Pick three distinct ports in $y$. Put $a_i=1$ there and zero elsewhere. At the middle sample advance $y$ by $a$ radians, splitting each increment equally and oppositely across its two oscillators. In the $x$ bank keep readings with magnitude above $1/9$ and use their signs to make $g$. Set other entries to zero.
2. Advance $x$ by $g/4$ in the same fashion. Read the $y$ bank, now keeping readings with magnitude above $3/100$ and using their signs to make $h$.

The first experiment yields exactly four marked ports. The second recovers the original three and a fourth, including its sign. The resulting two arms of the previous contest are $P=h\cdot y$ and $Q=4g\cdot x$. They satisfy $P-Q=h\cdot z$.

## Why completion works

For the first step one can also use arbitrary signs on the three starting ports. Write $U,V,W$ for those signed rows of $B$. At each column the ideal echo is $(U+V+W)/17$. The numerator takes values $\pm1,\pm3$. Keeping just the extreme responses gives

$$4g=U+V+W+UVW,$$

where the product is entrywise. The sum of squares of the three-row sum is 48 by orthogonality. Each of 16 entries contributes one plus eight if extreme. Thus exactly four are extreme.

Walsh rows multiply by adding their indices modulo two. The triple product is a signed fourth row, distinct from the three since the indices are distinct. A column sign occurs three times in the product and therefore survives once. Row signs only change the sign of the answer. Consequently $4g=B^Th$ for a signed four-entry mask $h$ extending the initial three, and $Bg/4=h$. The second echo is ideally $h/17$.

The second intervention resolves a real ambiguity. In the ideal first echo the other 13 rows can be permuted without affecting the readings. With a uniformly hidden permutation, guessing the missing row from those readings and the initial three indices alone succeeds with probability at most $1/13$. This bound concerns that particular observation, not all possible one-shot probes.

**A failure with the same orthogonality.** Let $R$ be the order-eight Walsh matrix and $S$ the same matrix with columns zero and one exchanged. Stack the block rows $(R,R)$ and $(S,-S)$. The rows remain orthogonal. For starting rows $0,1,8$ the first step picks columns $0,2,4,6$ with positive signs. Outside the three starting rows all entries of $Bg$ have magnitude at most two. There is no fourth row that completes this triple. In fact any completion must have four columns where all three starting signs agree, forcing just this $g$.

## Finite relaxation and readout errors

Let $\lambda_j=\tfrac12\arcsin(\Delta_j/\kappa)$, and use the lift $z_j=\pi b_j+\lambda_j+e_j$ inside the chosen basin. The inherited label $b$ is fixed during discovery. We now justify that assertion. At arrival $|z_j-\pi b_j|\le1.35$ by the [pulse estimate](CLOCK_RAY_COPY.md), and $|\lambda_j|<0.051$. Between kicks,

$$\dot e_j=-2\kappa\sin(e_j)\cos(e_j+2\lambda_j).$$

Throughout this interval $|e_j|,|e_j+2\lambda_j|\le1.401$. The sine ratio is greater than $0.66$ by its cubic bound and the cosine exceeds $0.15$. The vector field points inward, and $|e_j|$ contracts at least as fast as $e^{-0.19t}$ times its initial value. Wait $L=100$ time units initially and use the same spacing for the echoes. Every sample immediately before a kick or after a full wait has $|e_j|\le0.001$. The first kick changes $z$ by $a$. Once decoded, the second changes it by $-Bg/4=-h$. Both have maximum magnitude one and stay inside the stated interval.

With three sample errors $e_-,e_0,e_+$ the exact first echo is

$$E_x=B^T(a-e_++2e_0-e_-)/17.$$

The second is $E_y=(h+e_+-2e_0+e_-)/17$, with fresh sample errors. These formulas follow by integrating the drift equations on either side of the kick. The opposite bank has no instantaneous jump. The first echo differs from its ideal by at most $16(0.004)/17<0.004$ per coordinate, and the second by at most $0.004/17$. In both cases $|E|<0.2$. The error from replacing $E$ by $\sin E$ is below $0.002$. Even allowing an additional $0.01$ absolute error in each normalised power difference, the total error is below $0.02$. Both thresholds separate their required cases with this margin.

## Finding the delay and paying the bill

Choose positive initial triples. One sufficient open band is $2.75<(w_y)_i<3.25$ for each port. These choices are possible since $w_x=B^T w_y/16$. The fourth sign can be either sign, so $4\le\Omega=h\cdot w_y\le24$. There is no need to know the actual rate.

At local time 500 the two echoes have finished. Try delays $n/128$ for $1\le n\le128$ by comparing the current $P$ with its value at time 500. Keep the first trial whose normalised difference power $(1-\cos(\Delta P))/2$ reads at least $0.994$, allowing absolute error $0.001$. For a trial of length $\tau$,

$$|\Delta P-\Omega\tau|\le 4(0.002)/17<0.0005.$$

The nearest grid point to $\pi/\Omega$ misses the desired phase by at most $24/256+0.0005<0.1$, so a trial passes. For any passing trial the cosine of the error relative to an odd multiple of $\pi$ is at least $0.986$. Since $\cos(0.18)<0.986$, the actual carrier error including drift correction is below $0.2$ modulo $2\pi$. This is sufficient for the delayed-power bound. The delay grid and local sampling intervals remain engineering inputs.

A fixed receiver collects the sum of the two arms. A switchable receiver uses the sign of $\cos(P-Q)$, the normalised sum-minus-difference power, to choose between sum and difference. Even with $0.01$ readout error the sign is reliable because $|h\cdot(\lambda+e)|<0.4$. Selecting the difference is equivalent to adding $\pi$ to one arm. Thus both parities can use the bright branch of the [fuel argument](CLOCK_RAY_FUEL.md). On the fixed sum port only even parity passes.

Divert the first 1024 units of a unit-power, 81920-unit supply to startup. We assume this covers the two kicks, local storage, comparison and control. We have no microscopic estimate of those expenses. The main collector then receives at least

$$0.86(81920-1024-1)=69569.7>67584+1024.$$

Here one time unit covers filling the delay line. The original pulse and overhead cost 67584. Even an extra 1024 charge after startup leaves a surplus. On the dark branch at most $81920/25$ is available. This is a budget allowance under ideal conversion, not a measured device cost.

For continued inheritance, successive sites must share the underlying coupling in the coordinates linked by the pulse. Scrambling each site's coupling independently without also aligning the transmission ports can destroy the inherited relation. The numerical permutations below are separate trials.

## Which patterns survive selection?

With one fixed output and a uniform positive starting triple, each of the 140 planes occurs equally often because any three of its four points determine it. Row signs make no difference to parity. This recovers the [previous landscape](CLOCK_RAY_FUEL.md) without supplying the successful four-entry masks or a delay for each plane. With the output switch, all 140 routes pay for every label. Under a binary occupation criterion, there is then no selection among the labels. Under a criterion valuing surplus energy or hardware cost there can still be differences.

The model makes a distinction between maintaining the pattern, finding a usable connection and deciding which signal a load can accept. It does not show that energy competition creates Walsh couplings or discovers the calibration procedure.

## Reproduce

~~~sh
python3 -B check_ray_seek.py
file="$PWD/RaySeek.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

The Python 3.10+ test imports [the earlier helpers](check_ray_copy.py). It checks all 4480 signed starting triples, recovering all 1120 compatible mask pairs four times each, and checks the non-Walsh failure. In 128 seeded trials with hidden signed permutations, detuning and readout errors, 60 required the other output. The smallest estimated available work was 80051.211 using settled power after startup. The test uses the exact scalar solution in tangent coordinates in floating point. The conservative inequality above supplies the guarantee.

The 15 Lean lemmas check finite identities, threshold margins, the delay test and budget arithmetic. The Walsh closure, ODE argument, quadrature hardware, selection and transfer conclusions are written reasoning. Use the Workshop Mathlib environment with Lean 4.36.0.
