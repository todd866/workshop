# A finite seed can align a reversible population

[Lean proof](ClockRise.lean) · [Numerical checks](clock_rise.py) · Output · [Clock seeds](CLOCK_SEED.md)

Arrange N identical attractive rotors at equal angles around the circle, initially at rest. Reverse **one** of the directions, leaving every velocity at zero. The normalised length r of the average unit vector is now 2/N. In the subsequent autonomous motion,

* r reaches at least 1/3, for every N≥3.
* For N>8 the first time T at r=1/4 satisfies T ≤ √2 log(N/4) + 2 in the units below.
* The same equations can govern only the sum of the angles within each group of arbitrarily many microscopic rotors. All proper subsets of each group's angles can remain uniformly distributed at every snapshot.

No node has a slot labelled “ready”, and there is no gate schedule. This calculation puts the resource in cold collective velocities and an attractive interaction. It establishes a transient collective phase. The internally generated event is a first crossing, with no derivation of periodic ticking, permanence, local propagation or the origin of time.

## 1. Physical model and controls

Take equal unit inertias and scale the attractive coupling to one. For coupling J>0 and inertia I restore times by multiplying by √(I/J). Write ⟨·⟩ for a population average and use

    m = ⟨exp(iθ)⟩ = r exp(iφ),
    H = Σⱼ wⱼ²/2 − N r²/2,
    θ̇ⱼ = wⱼ,       ẇⱼ = ⟨sin(θₖ−θⱼ)⟩ₖ = −r sin(θⱼ−φ).

The dynamics are the ferromagnetic Hamiltonian mean-field model. [Ettoumi and Firpo](https://arxiv.org/abs/1011.2870) analyse cold instability, including linear growth in finite populations. [Barré and coauthors](https://arxiv.org/abs/cond-mat/0511070) discuss the kinetic limit and stability. The calculation here gives a finite nonlinear first-passage bound. It makes no claim of priority for collective instability or the linear rate.

The vector field in the original angles and velocities is smooth with bounded accelerations. Global solutions exist in both directions. At zero velocities conservation of H gives

    K = ⟨w²⟩ = r²−r₀²,   r₀ = r(0).

For r₀>0 the direction φ admits a smooth lift along the trajectory. All angular velocities can also have the same initial offset, removed by going to a uniformly rotating frame. The offset would supply the rotation frequency.

Two controls matter. A perfectly balanced population at rest remains balanced forever. A nonzero seed made entirely of collinear directions at rest also has zero force. The theorem needs transverse variation as well as a seed. The initially cold state is invariant under time reversal, so the excursion also occurs on the opposite side of the zero-velocity event.

## 2. A height bound for the full nonlinear motion

Let c=cos(θ−φ), s=sin(θ−φ), U=⟨s²⟩, C=⟨c w²⟩, v=ṙ. The initial transverse moment is u=U(0). Differentiating ⟨s⟩=0 and ⟨c⟩=r gives

    ⟨c w⟩ = r φ̇,      v = −⟨s w⟩,
    r̈ = r U − C + r φ̇²,     r̈(0) = r₀ u.

For r₀,u>0 the trajectory starts rising. On that ascent we have two bounds,

    v² ≤ U K,       v² ≤ (1+r)(K−C).

The second uses the factorisation s²=(1+c)(1−c). Equivalently average the nonnegative quadratic (1+c)z² + 2z s w + (1−c)w², which also works at an antipode. Combining both bounds gives

    D = (1+r)(r̈K − r v²) − K v² + (1+r)K² ≥ 0.

Define the scalar comparison function

    Q = v² / [K(1+r)²] − 2/(1+r).

On the first ascent, Q̇ = 2vD / [K²(1+r)³] ≥ 0. Its right limit at launch is u/(1+r₀)² − 2/(1+r₀), by differentiating v² and K in their ratio. Define B so that this limit equals −2/(1+B). This yields

    B = r₀ + (1+r₀)u / [2(1+r₀)−u],
    v² ≥ 2 K (1+r)(B−r)/(1+B)  while r≤B.

Since u≤1−r₀², we have r₀<B≤1. A first stop below B is impossible. Nor can the motion approach B from below forever. Once r has increased by d>0, the bound gives v≥d√(B−r) while below B, so √(B−r) decreases at least as fast as d/2. Thus r reaches B in finite time. Two equally weighted mirror-image groups have u=1−r₀² and the formula gives B=1.

For equally spaced initial positions with one direction flipped, the second harmonic ⟨exp(2iθ)⟩ remains zero **at preparation**. Thus u=1/2 and B=r₀+(1+r₀)/(3+4r₀)≥1/3. The reflection symmetry fixes the direction of the collective vector throughout this special motion. An offset of π at vertex j selects the direction opposite the original vertex j. No external field chooses that axis.

## 3. How long it takes

Let y=log((r+√K)/r₀)=arcosh(r/r₀) on the increasing branch. Then ẏ=v/√K and d√K/dt=r ẏ. When u=1/2 and r≤1/4 the height estimate implies

    ẏ² ≥ (1+r)(1−3r)/2 ≥ 1/8,
    ẏ ≥ 1/√2 − 2r.

Consequently √2 y + 8√K − t has nonnegative derivative. At r=1/4 it follows that T≤√2 log(1/(2r₀))+2. Lean proves the deadline directly for every solution in the stated frame with r₀<1/4 and u=1/2.

A complementary analytical estimate uses the zero initial second harmonic. This is stronger than u=1/2 alone. The derivative of that complex harmonic has magnitude at most 2√K. With A=∫₀ᵗ r ds we get U≤1/2+A and A≤√8√K from the lower bound on ẏ. Since ẏ²≤U we have ẏ≤1/√2+2r. Hence for the flipped polygon

    |T − √2 arcosh(N/8)| ≤ 8√K(T) ≤ 2.

The factor √2 in this timing law agrees with the growing linear mode. The estimate controls passage through a fixed nonlinear amplitude. In particular T diverges as N grows. At any fixed finite time a single reversed vertex in larger and larger populations has a vanishing effect because |ṙ|≤r implies r(t)≤(2/N)exp(|t|). Taking an infinite population before waiting is consequential.

| N | r₀ | First passage to 1/4, numerical | T − √2 arcosh(N/8) |
|---:|---:|---:|---:|
| 16 | 0.125 | 1.8680 | 0.0056 |
| 128 | 0.015625 | 4.9333 | 0.0334 |
| 1024 | 0.001953 | 7.8815 | 0.0395 |
| 8192 | 0.000244 | 10.8230 | 0.0402 |

These are interpolated crossings under velocity Verlet. The observed small time offsets are not asserted to converge. The script halves the step, reverses velocities and checks recovery, checks 40 additional cold configurations and tests the microscopic lift below. The analytic results do not rely on these runs.

## 4. Where the energy comes from

Relative to the perfectly balanced polygon the flip lowers H by 2/N in total. After the flip the system is closed. When r reaches at least 1/3, kinetic energy has increased by at least

    N/18 − 2/N,

with an exactly matching decrease in interaction energy. A perturbation whose energy difference tends to zero selects the release of energy extensive in N. The energy was already available in the initial configuration. The extra motion is coherent Hamiltonian evolution. Calling it heat would require an additional physical argument about which degrees of freedom thermalise.

The preparation restriction is real. A population with all velocities equal occupies a set of zero volume in a continuous ensemble. A conservative stability estimate gives a finite neighbourhood for each N. Write ε for the initial root mean square distance in angles and velocities combined, using lifts of the angles. The force Jacobian is symmetric. Its quadratic form on perturbations d is

    −(1/2N) Σᵢⱼ cos(θᵢ−θⱼ)(dᵢ−dⱼ)².

Its absolute value is bounded by Σᵢ dᵢ², so the full first-order vector field is 1-Lipschitz in this norm. Grönwall gives an error ≤ε exp(t), which also bounds the difference of the two complex order parameters. Therefore for the flipped polygon

    ε ≤ exp(−2)(4/N)^√2 / 20

suffices to guarantee a component ≥1/5 along the selected axis by the cold deadline. The sufficient tolerance shrinks with N. The separate finite runs at rms speed 0.05 only report peak magnitude. They provide no uniform warm theorem or guarantee of preserving the direction selected by the seed.

## 5. High-dimensional internal change without a prepared phase record

Replace rotor j by d microscopic angles θⱼₖ. Let ψⱼ=Σₖ θⱼₖ mod 2π, m=⟨exp(iψ)⟩. With unit microscopic inertias choose

    H = (1/2) Σⱼₖ wⱼₖ² − N |m|²/(2d).

Each angle in a group receives the same acceleration, −r sin(ψⱼ−φ)/d. The sum follows the exact rotor equation above. The d−1 orthogonal velocity modes in each group are conserved and may be large. Only the initial velocity **sums** have to vanish in the common rest frame. The collective energy changes in this normalisation are divided by d.

Initially draw the angles in a group uniformly on the torus at fixed sum, independently across groups, and choose the velocities independently of those angle masks subject to the sum constraint. Translation by any group of zero-sum angle shifts commutes with the dynamics. At every fixed time any proper subset of the angles in a group is jointly uniform and independent of the collective phases. This even allows a random choice of the flipped vertex, invisible to those subsets. A time series can expose forces and the conclusion does not cover continuous tracking.

This construction supplies a particular many-body interaction depending on sums. It allows arbitrarily many independent internal motions but those transverse motions are spectators. The theorem does not show that increasing dimensionality makes a clock form. Unlike the [recruitment tree](CLOCK_SEED.md), the amplifier needs no fresh ready flag per generation. It also has no finite propagation distance and does not leave independent permanent copies of a founder bit.

## Verification boundary

[ClockRise.lean](ClockRise.lean) defines a finite weighted rotor flow in the rotating frame. It derives the radial equations, conserved energy difference, both Cauchy estimates, monotonicity, finite first passage and a time upper bound. The input is a global differentiable solution satisfying the moving-frame equations and initial conditions. Passage from the angular Hamiltonian to that frame, the polygon construction, the complementary time lower bound, the warm stability estimate and the microscopic lift are analytical arguments. [The script](clock_rise.py) requires Python 3 and NumPy.

[Local propagation](CLOCK_FRONT.md) asks a different field model to do what mean-field coupling cannot test. A finite disturbance can recruit an expanding region into a common internal clock under a local wave equation. The price is a prepared unstable background with an unbounded phase coordinate.
