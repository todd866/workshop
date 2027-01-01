# When local oscillations fail to give a causal clock

Resonant interaction tests whether the two populations can select a shared harmonic.

The slow sector has a spatial extension where the
metric and the local density profiles are identical in two preparations.
A phase offset alone decides whether the proposed clock works all the
way back towards zero volume. This tests a clock on a supplied spacetime.

## A covariant realisation with two dust fluids

Use signature −+++ and for each m=1,β choose a phase χ and multiplier
n with action density −√(−g)n[(∂χ)²+m²]/(2m). This is a rescaling of
[irrotational dust time](https://arxiv.org/abs/1306.4995). Varying n
imposes (∂χ)²=−m². With U=−dχ/m future directed after raising the
index, the phase equation conserves nU and the stress is mn U⊗U.

On flat FLRW take θ=t and ψ=βt+δ₀ in proper time, with constant δ₀.
Set n₁=I(x)/a³ and n₂=J(x)/a³. Their comoving canonical phase
momenta are I,J. For constant M>0 and any smooth 0<r(x)<1 choose

    I=Mβ/(β+r²),      J=Mr²/[β(β+r²)].

Then I+βJ=M and β²J/I=r². The total stress is exactly homogeneous
pressureless matter despite spatially varying composition. This ideal
version of [compensated density perturbations](https://arxiv.org/abs/1107.5047)
has identical velocities and no species interactions. It complements
the rotating-field test, where internal pressure
usually breaks compensation. These dust actions assume zero pressure
from the outset and do not realise smooth canonical scalar oscillators.

## Test the direction of the collective wave

Use T=arg(√I exp(iθ)+β√J exp(iψ)), the phase of the tangent to the
sum of **comoving** amplitudes after removing i. Equivalently take the
phase of the same weighted sum with n₁,n₂ replacing I,J. Differentiating
the unadjusted physical amplitudes first would introduce dilution terms.
Here T unwraps globally as θ+arg(1+r exp(iδ)) because the bracket stays
in the right half-plane. Let δ=ψ−θ, c=cos δ, s=sin δ and define

    D=1+2rc+r²,    A=1+βr²,    B=(1+β)r,    g=|∇r|/a.
    D ∂ₜT=A+Bc,    D ∇T=s ∇r.

Since A−B=(1−r)(1−βr)>0 every comoving reading advances. But T
increases strictly along every future null direction at the event
only when g|s|<A+Bc. For **every possible phase at a given event**
the sharp criterion is

    g² < (1−r²)(1−β²r²).

Indeed (A+Bc)²−(A²−B²)s²=(Ac+B)², with equality in the lower
bound at c=−B/A. A particular history can satisfy the clock criterion
even when this worst-case test fails.

## A condition on the initial relative phase

If a tends to zero at t=0 and |∇r| is positive somewhere, even the
weak inequality |∇r| |sin δ| ≤ a(A+Bc) forces sin δ₀=0 by continuity.
Thus alignment or opposition is necessary for this clock to work down
to arbitrarily early positive times. The equations do not select either.

For Λ=0, M=4/3 and 8πG=1 choose a=t^(2/3). In these units a≥min(t,1).
With either allowed offset, |sin δ|≤min(t,1). Consequently
|∇r|<(1−r)(1−βr) everywhere suffices for every t>0.
This supplies a nonconstant example. Take β=10⁻⁶ and
r=.002+.001 sin(100x). At x=0 the slow sector holds 80% of the mass.
At t=.001 the ratio |∇T|/(a ∂ₜT) is about .010 for aligned phases
and 10 for a quarter-turn offset. Above one, some future null
directions have decreasing T. The spacetime itself stays causal.

## Limits

The dust equations are invariant under independent phase shifts.
A physically calibrated phase comparison needs a coupling or readout
that fixes the relative phase reference. With gravity alone the two
offsets are indistinguishable. A constant β can be absorbed in the
definition of the second potential and density. This is weak participation
in a stipulated clock, with full gravitational response per unit energy.
It neither explains the origin of the metric nor predicts a dark mass.

[Lean](ClockTexture.lean) checks compensation, phase algebra, the sharp
threshold, the aligned estimate and the limiting necessity. The action
and metric reduction are analytical. [Numerics](clock_texture.py)
differentiate the complex wave directly and minimise the threshold at
four amplitude ratios (results).
