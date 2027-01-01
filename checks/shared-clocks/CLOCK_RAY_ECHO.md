# Can an energy exchange teach a group how to share a clock?

[Steady supply model](CLOCK_RAY_BLOOM.md) · [Lean steps](RayEcho.lean) · [Reproduction](clock_ray_echo.py) · [Index](README.md)

Imagine six stations on a common rotating shaft. Each can set its own internal rhythm at one of twelve settings. Two stations exchanging power sometimes send part of that power back where neither can use it. A station tries a new setting and keeps it if its share of usable energy improves.

**Every maximal sequence of strict individual improvements ends with the six stations using alternate settings around the circle.** They agree on one of two conventions and all use different channels within it. Neither convention is preferred. The same result holds for every population size $n\ge 2$ on $2n$ settings.

The first useful signal can be the loss itself. One ideal exchange tells a station whether its partner uses the same convention. Once everyone is compatible that signal goes quiet, yet the private rhythms remain separately readable.

This is a model of selection **after** a shared rotation exists. Its exchange circuit, limited access to return power, trial moves and allocation of power are assumptions. There is no claim that the circuit evolved or that early life worked this way.

## What the receiver gets

Use the active, fully connected, settled solution of the [steady supply model](CLOCK_RAY_BLOOM.md). In one shaft turn of length $T=2\pi/V$, site $i$ emits a complex waveform $f_i$ of energy $E=XT>0$ through its positive branch. Here $X$ is squared amplitude. Each subsequent packet has the form $u_i^k f_i$, where $u_i=\exp(2\pi\mathrm i\alpha_i)$ and $k$ counts turns starting at zero. The gear ratio $\alpha_i$ changes the phase advance without changing the steady power. Keep the output lines matched, with no incoming wave to alter the source.

For a pair of sites, save one preceding packet per site as a reference. Multiplication by its own $u_i$ advances that packet to $f_i$. Use the next $m\ge2$ turns for the exchange. Assume ideal delays, phase shifts and lossless mixing of packets in separate modes. The shaft supplies the turn length. There is no need to make the two private initial phases equal.

1. At each turn split the pair into $(u_i^k f_i+u_j^k f_j)/\sqrt{2}$ and $(u_j^k f_j-u_i^k f_i)/\sqrt{2}$.
2. On the first branch take the unit row of delay weights $\bar u_i^k/\sqrt m$ across the packets, then attenuate the selected amplitude by $\sqrt{2/m}$. Use $j$'s weights on the second branch. Both steps are passive. A unit row extends to a unitary matrix and the attenuation can use a splitter with an empty input.
3. The selected waves are $f_i+S_m(u_j/u_i) f_j$ and $f_j-S_m(u_i/u_j) f_i$, where
   $$S_m(z)=\frac1m\sum_{k=0}^{m-1}z^k,\qquad K_m(z)=|S_m(z)|^2.$$
   Compare each with its saved reference on a balanced splitter. Send only the difference port on each side to an inaccessible return line.

Each return carries $E K_m(u_j/u_i)/2$. Conjugating the ratio leaves the loss unchanged. This holds for the entire waveforms, including arbitrary initial phases. No random phase average is needed.

Collect all other outputs, including unused delay and attenuation branches. Split each separately and equally between the two loads. By conservation each partner receives

$$W_{ij}=(m+1)E-\frac E2 K_m(u_j/u_i).$$

Each supplied $(m+1)E$. The pair always has the same incident energy. If the returns are also available to both loads, or if partners can bypass the exchange and use all their power directly, the selection advantage disappears. The design presupposes a reason to use this path. It explains which settings fare better on it.

## Why regular spacing wins

For unit $z$, $0\le K_m(z)\le1$. The geometric sum vanishes exactly when $z^m=1$ and $z\ne1$. With every pair active, no power is lost precisely when the advances are distinct members of a rotated set of $m$th roots of unity. Fix one advance and divide every other one by it to see necessity. Thus $m<n$ cannot suffice, $m>n$ permits gaps and $m=n$ selects a regular polygon even for continuously adjustable gears. A common rotation remains free. Only relative phases have to repeat after $n$ turns.

The same geometry enables stable linear readout in the earlier model. For $m=n$, set $V_{ki}=u_i^k/\sqrt n$ for $0\le k<n$. Its column overlaps have squared magnitudes $K_n$. A linear decoder with $CV=I$ and $\|C\|\le1$ exists exactly at zero loss. Indeed $\|Vx\|\ge\|x\|$, so every eigenvalue of $V^*V$ is at least one. Their sum is $n$ since the columns have unit norm. Hence $V$ is unitary, and conversely $V^*$ then works. This is about exact recovery at unit gain for the specified amplitudes. Distinct nonregular advances still permit algebraic inversion. The pair circuit does not implement the decoder.

## A resource difference carries a bit

Now fix $m=n$. Give every station access to the same settings $u_s=\rho\exp(\pi\mathrm i s/n)$ for $s$ modulo $2n$ and any fixed unit $\rho$. For separation $d$ write $K(d)=K_n(\exp(\pi\mathrm i d/n))$. The normalised shortfall $2((n+1)E-W_{ij})/E$ equals

| Separation | Shortfall | Information available locally |
|---|---:|---|
| Zero | $1$ | Same setting |
| Even and nonzero | $0$ | Same parity, different settings |
| Odd, $d=2k+1$ | $w_k=1/[n^2\sin^2((2k+1)\pi/(2n))]$ | Opposite parity |

The odd formula follows by taking the squared modulus of the geometric sum. Each $w_k$ lies between $1/n^2$ and $1/2$. For the upper bound use the chord $\sin x\ge 2\sqrt2 x/\pi$ on $[0,\pi/4]$ at $x=\pi/(2n)$. Thus the receiver can classify relative parity even with absolute shortfall error strictly below $1/(2n^2)$ by taking the nearer class. It needs its energy baseline and an isolated pair exchange. This is a binary distinction, worth one Shannon bit for equally likely alternatives. It does not identify every partner setting or imply intentional signalling.

## How the group gets there

Assume equal exposure to all partners, fixed settings during evaluation and one station changing at a time. Each can try any setting. Its cost in units of $E/2$ over one round of encounters is $C_i=\sum_{j\ne i} K(s_i-s_j)$. The total pair cost $\Phi=\sum_{i<j}K(s_i-s_j)$ falls by exactly the mover's cost reduction, since every other edge is unchanged.

**Claim.** Outside the two alternating arrangements some station can improve by at least $\delta=1/n^2$.

* **Repeated setting.** A station sharing a setting pays at least one. Over all $2n$ candidate settings the mean cost against its $n-1$ rivals is $(n-1)/n$. Indeed $\sum_d K(d)=2$ by expanding the square and summing the roots of unity, since only equal packet indices survive. Moving to a minimiser saves at least $1/n$.
* **Distinct settings.** Half the circle is occupied. Without adjacent occupants the arrangement already alternates. Otherwise two adjacent vacancies also exist, since each block of occupants is followed by a block of vacancies and both totals are $n$.
* **Three consecutive occupants.** The middle one pays at least $2w_0$. Move it to one of two consecutive vacancies. At least one neighbouring slot stays empty, so the new cost is at most $1-w_0$ since the odd weights sum to one. The gain is at least $3w_0-1>1/5\ge\delta$ for $n\ge3$, using $\sin x\le x$ and $4/\pi^2>2/5$.
* **An isolated adjacent pair.** Rotate the numbering to put this pair at $0,1$. Both outward slots $-1,2$ are vacant. Write $a_k$ for occupancy of $2k+1$ minus occupancy of $2k$, $1\le k<n$. The two possible outward moves have gains
  $$A=w_0+\sum_{k=1}^{n-1}w_k a_k,\qquad
    B=w_0-\sum_{k=1}^{n-1}w_{k-1}a_k.$$
  For example, moving $0$ to $-1$ removes the cost of the odd sites and adds the cost of the even ones. Its old partner becomes two slots away. Both gains refer to the original state. The weights fall to a minimum $b$ and rise back to $w_{n-1}=w_0$. Since $|a_k|\le1$,
  $$A+B\ge2w_0-\sum_{k=1}^{n-1}|w_k-w_{k-1}|=2b\ge2\delta.$$
  At least one move suffices.

The finite state space and strict decrease of $\Phi$ exclude cycles. Every maximal improvement path ends at zero loss. There are two unlabelled arrangements and $2n!$ labelled ones. This proves selection under unilateral revision, with no preferred winner among permutations. Simultaneous updates need not work. For example two stations starting together and always moving together retain their collision, even if each move would be profitable alone.

**Precision and time.** Accepting only gains at least $\delta$ needs at most $n^3(n-1)/2$ accepted moves because initially $\Phi\le n(n-1)/2$. If every gain estimate has absolute error at most $\delta/4$, use an acceptance threshold $\delta/2$. Some move still qualifies whenever needed, and each accepted move saves at least $\delta/4$. The bound becomes $2n^3(n-1)$ accepted moves. This assumes continued exploration of available moves. It bounds neither elapsed time nor rejected trials. The sufficient error tolerance in the energy comparison is $E/(8n^2)$ summed over partners. In the preceding family $E$ scales as $n^{-2}$, so this tolerance shrinks as $n^{-4}$. Necessity is open.

## Scope and reproduction

The exchange uses an engineered reference and matched delays. The population size fixes the window and the grid. The selection rule assumes exploration, retention, a directed supply and useful loads. The passive mixing can be inverted if all ports are kept. Neither the choice rule nor the availability of steady power has been derived from a closed reversible system. No result here establishes attraction for continuous mutations, a spontaneous choice of window length, or the origin of a universal clock.

Run Python 3.10 or later without optimisation. Run Lean in a Mathlib project with Lean 4.36.0.

~~~sh
python3 -B clock_ray_echo.py
lake env lean -j1 -DwarningAsError=true /path/to/RayEcho.lean
~~~

* [Python](clock_ray_echo.py) uses integer enclosures of the explicit radical weights for $n=2,\ldots,6$. It checks all 14,774 multisets including repetitions, exactly two zero-loss multisets per size and a gain of at least $\delta/2$ elsewhere. Separately it numerically checks 360 ordered pairs of settings using two different complex waveforms. The numerical test checks the radical formulas against the circuit.
* [Lean](RayEcho.lean) checks 15 statements covering scalar splitter balance, complex projection and leakage, the geometric sum criterion, the averaging and triple inequalities, the weighted outward bound, potential accounting, error margins for moves, and classification given separated costs. The layout argument, trigonometric weights, signal processing assembly, decoder result and full population theorem are written proofs.
