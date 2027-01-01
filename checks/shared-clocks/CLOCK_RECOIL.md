# Quantum recoil of two collective material clocks

In the [clock balance schedule](CLOCK_BALANCE.md), each integrated force has zero impulse and first moment. That closes a freely moving quantum clock for every initial state. The motion during the cycle leaves a phase. A separate construction below cancels integrated self-force shifts under a stated extension of the model.

## What moves

Project the material clock onto one uniform offset q per body with inertia M=∫κ d³x, Q=Mq. Keep the two branch labels a,b in {0,1} fixed. Take the force histories evaluated on the unperturbed sources as prescribed functions. Quantize each collective mode with [q,p]=i and H=p²/(2M)−F(t)q. This keeps recoil during the entire schedule. It omits its feedback on the sources, field and local elastic modes.

Set I(t)=∫₀ᵗ F. Writing the wavefunction as exp(iIq) times a new wavefunction leaves the generator (p+I)²/(2M). All such generators commute. If I(T)=0, the extra evolution relative to the free clock is

    exp[−ip ∫I dt / M] exp[−i ∫I² dt / (2M)].

The first factor translates by minus the force's first moment divided by M. The second survives a closed cycle and is independent of the initial clock state, even for clocks initially entangled with each other. Free spreading is common to the branches.

## A checked example

First retain only the mixed force abF. Since (ab)²=ab, the recoil phase is conditional. A ±1 control would square to one and the same term would be common. For unit inertias and mixed field phase −1 the [exact spline integration](clock_recoil.py) gives

| Clock | Final I | Final ∫I | ∫I² |
|---|---:|---:|---:|
| A | 0 | 0 | 2137.26205 |
| B | 0 | 0 | 586.20423 |

These are model units. The large coefficient reflects the drive history and the chosen inertia. During the two gaps between corrections the running impulses have magnitudes |x| and |z|, making the quadratic integral strictly positive. With the source product scaled by s the total phase is −s−1361.73314 s². Choosing s≈0.047666 gives −π in this reduced model. The example supplies no estimate of attainable inertia or of the validity of the truncation at those amplitudes.

## Restoring self contributions

Suppose the same integrated force law extends to the body's own compact TT field h, with source J=□h=∂ₜ²h−Δh. Absorb a fixed coupling in the normalization. The self force is ∫∂ₜJ:h over space. Its total impulse vanishes by integration by parts since ∫J:∂ₜh is the change of free field energy. Write K=∫|∂ₜh|², V=∫|∇h|² over spacetime. Then

    ∫J:h = V−K,      ∫t J:∂ₜh = −(K+V)/2,
    ∫t ∂ₜJ:h = (3K−V)/2.

Either sign is available without another mixed interaction. In a source-free time slot choose a nonzero compact TT test field using the local operator D on a smooth bump inside that body's active band. Supply J=□h there. Its retarded solution is exactly h by zero past data. The source is spatially transverse and traceless. Stretching the test field in time by τ replaces K,V by K/τ,τV. Durations on opposite sides of √(3K/V) give opposite signs. Choose the required sign and multiply the amplitude by √(−m/r) for unwanted moment m and test moment r. Zero m needs no pulse. Reserve disjoint slots for the two bodies after all fields have returned. This assumes independently programmable stresses and sufficient common density. Each pulse changes a single-register phase.

For each clock now write the running impulse as aA+bB+abC. The coefficient entering the joint phase after removing single-register phases is

    E = Σ_clocks ∫[(A+B+C)²−A²−B²] dt / (2M).

It can differ from the mixed-only coefficient. Even A=−C/2, B=0 makes this integrand vanish algebraically. Realizability of that particular history is unspecified. With time and length dilation L as in the tensor model, F scales as L⁻², preserving its first moment. At fixed inertia E scales as 1/L. Scale both source amplitudes by √s. For target −θ with θ positive choose L large enough for 1+4θE/L ≥ 0 and set

    s = 2θ / (1+√(1+4θE/L)).

Then s+(E/L)s²=θ. This retains the mixed phase while closing the two projected clocks under the prescribed force law. The term quadratic in the forces is higher order in the original coupling. Other corrections at that order are uncontrolled in gravity. The result is exact only for the reduced Hamiltonian.

[ClockRecoil.lean](ClockRecoil.lean) and [SelfReturn.lean](SelfReturn.lean) check algebraic steps. Output records the mixed-only calculation. Gemini independently checked the free-clock phase and dilation. The quantum propagator, TT self-force extension and continuum constructions are analytical.
