# Can one rhythm time the transfer of another?

[Learning](CLOCK_RAY_CHORD.md) · [Power](CLOCK_RAY_DUES.md) · [Ancestry](CLOCK_RAY_KIN.md) · [Lean](RayDwell.lean) · [Checks](check_ray_dwell.py) · [Index](README.md)

A quartet can hold one collective phase and use another, still rotating, to time a finite listening interval. In the ring below no site needs the sender's label to decide what to adopt. The finite waveform replaces the settled payoff in the replacement probability. The two directions of selection proved in RayKin survive in expected occupancy averaged over attempts.

The bound is small. At selection rate $10^{-5}$, the long-run lower average exceeds one half by at least $2\cdot10^{-8}$ under frequent local copying. The upper average is below one half by at least $4\cdot10^{-8}$ under frequent arrival of strangers. This is a robustness result, with no estimate of the corresponding advantage per second.

## A local procedure

Keep the even ring of size at least ten, the seven states and the event choices of RayKin. At each attempt sample the events with relative weights $m,a,s$ for arrival, local copying and resource-dependent replacement, respectively. Choose the same uniform sites and neighbours as there. A local copy has a sender and a target. In a resource event the sender also draws a service partner. Finish one attempt before sampling the next. All phases keep evolving, including at sites outside the encounter.

Multiply the four free speeds $(1,2,4,8)$ and the feedback strength 40 at each site by its own fixed factor $b$. Alternate factors in $[1,1.1]$ and $[2.1,2.2]$. The three rows in RayChord then have free rates $b(-5,-9,3)$. An active row has angular error $\delta$ from its sign centre and obeys

$$\dot\delta=b(d-40\sin\delta),\qquad d\in\{-5,-9,3\}.$$

By orthogonality the other rows continue rotating freely. At setup and every active write, if $\cos\delta<0$ advance the first oscillator by $\pi$. Every row has first coefficient one. This preparation puts the new active phase in the correct half-circle without choosing its precise value. A retained flip bit undoes the shift. The overwritten label and the subsequent contraction would require separate accounting for full reversibility.

1. The sender times the encounter with any one of its unregulated rows, counting complete turns from contact. Wait four turns. Let $T$ be the duration of 220 more turns. Measure over $2T$ using the triangular weight below. The sender can mark both endpoints and the midpoint by turns. No common starting phase or common period is required.
2. For each sender row integrate its cosine against this weight. Use the unique magnitude above $1/2$ and its sign to select the new feedback row and sign. With no such row, adopt the free state. This decoding is used on every accepted copy.
3. For resource events simultaneously integrate the three cosines of the row differences with the service partner. Call their sum after averaging $B$. As in RayDues, the candidate probability is $(3/2+B/2-X_i/8)/2$, where $X_i$ indicates sender upkeep. Clip to $[0,1]$. A rejected attempt makes no write. Fresh arrivals still supply independent states.

## Finite-time bounds

The timing row speed is at most 20 and at least 3 in magnitude. The wait is at least one model time unit and $T\ge64$. Every active site has therefore had at least one unit since its last preparation before the measurement starts.

For $|\delta|\in[\pi/6,\pi/2]$ the inward speed is at least 11. Entry into $[-\pi/6,\pi/6]$ takes less than $1/10$. Inside, the derivative of the scalar velocity is at most $-20$, so distance to $\alpha=\arcsin(d/40)$ is bounded after the wait by $(\pi/3)e^{-18}<10^{-5}$. This estimate holds throughout the subsequent window. Without preparation, $\pi-\alpha$ is an unstable stationary error that reports the opposite sign indefinitely.

Average a function of elapsed time from the end of the wait by

$$L_T(f)=\frac{1}{T^2}\int_0^T\int_0^T f(u+v)\,du\,dv.$$

This is a single triangular window rising from zero to $1/T$ then falling to zero. Its response to a rotating phasor of rate $w$ is the square of the ordinary complex window average. For $|w|\ge3$ its magnitude is at most $(2/(|w|T))^2\le 1/96^2$. This is a model of weighted readout. The window and the conversion from mean power to opportunity are supplied.

A free sender row is therefore quiet. The active signed average is at least $\cos(\pi/6)>3/4$. Even additive errors up to $1/8$ per sender average leave the label correct. This tolerance applies to label decoding only.

For each mixer channel replace every active angle by its limiting value. This changes the cosine by at most $2\cdot10^{-5}$ by the Lipschitz bound. With one or two free arms the resulting beat has magnitude at least three since adjacent factors differ by at least one. With two regulated arms on that channel the equilibrium offsets cancel, leaving exactly the product of their signs. Thus the difference between actual and ideal replacement probabilities is at most

$$\eta=\tfrac34(1/96^2+2\cdot10^{-5})<10^{-4}.$$

Clipping cannot enlarge the error. The estimate is uniform over histories. It assumes ideal power integration.

## Carrying the error through selection

Couple the finite protocol to the stationary neutral ring of RayKin. Use identical arrivals and neighbour choices and give the neutral ring a hold on every resource event. Its ancestry probabilities are unchanged. Write $b_n$ for expected fraction of label disagreements before attempt $n$ and $p_n$ for expected payer fraction in the finite protocol. Here $b_n$ is unrelated to the speed factor. With $K=N(1+s)$,

$$K(b_{n+1}-b_n)\le -m b_n+s.$$

This follows because a shared copy transfers the disagreement indicator exactly, arrivals remove disagreements and a resource attempt can change at most one site. Hence the upper Cesàro average of $b_n$ is at most $s/m$ by telescoping.

Let $D_n$ be the mean signed change in payer count conditional on a resource attempt. The corresponding ideal integrand has magnitude at most one and uses at most three marginally uniform sites. The triangle inequality gives $|D_n-D_0^{\rm neutral}|\le6b_n+\eta$, where the neutral drift is the hypothetical resource event on the neutral law in RayKin. Also

$$K(p_{n+1}-p_n)=m(1/2-p_n)+sD_n.$$

Telescope again. Every limit point of the expected occupancy averages is within $(s/m)(6s/m+\eta)$ of $1/2+(s/m)D_0^{\rm neutral}$. Using $s=10^{-5}$ and the previous bounds $D_0^{\rm neutral}\ge1/960$ for $m=1/13$ and $D_0^{\rm neutral}\le-1/256$ for $m=8/13$ gives the claimed directions. No stationary distribution of continuous phases is assumed.

## Limits and checks

The procedure needs a serial encounter order, local counters, a phase preparation gate, ideal mixers, powered feedback and an external supply of arrivals. Different attempts may take different durations. A running count of attempts is distinct from elapsed physical time. The argument neither derives chronology nor finances the timing apparatus.

~~~sh
python3 -B check_ray_dwell.py
file="$PWD/RayDwell.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

Nine Lean lemmas check flip logic, timing, window and margin inequalities, the disagreement estimate's scalar consequence and final signs. The differential equations, integral estimates and stochastic arguments are written. Python checks 8,400 contacts using the closed scalar solution in the tangent half-angle variable and the analytic triangular response for the limiting waveforms. It bounds the transient by its remaining angular error. These are numerical checks on reduced channels.
