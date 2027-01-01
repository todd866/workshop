# Optimising the wave as well as the metric

A two-ray record retains the sign of an excursion during continuous propagation without compulsory intermediate rest.

The previous envelope fixed a particular pulse.
Keep its areal geometry, constant unit entrance lapse, periodic spatial
coordinate, classical dominant energy condition and effective Einstein
stress. Now allow the entire C² shape history to vary between two fixed
smooth profiles p₀(z), p₁(z), at rest in rescaled time u at both ends.
Write d(z)=|p₁(z)−p₀(z)|. Define

    K(d) = 4 acosh(exp(d/2))².

As log-area width ε tends to zero, the infimum of the largest
ε log T(z) tends to max K(d(z)). The infimum of the spatial mean
of ε log T tends to ⟨K(d)⟩. T is fixed-coordinate proper duration.
These bounds allow width-dependent spatial structure and impose no
particular microscopic law on the effective matter. They are leading
coefficients in log duration, not durations or energy in joules.

For the change from √2 cos z to zero the two coefficients are about
7.10798 and 4.31837. The original pulse gave 20.12679 and 11.82152.
The original finite-width pulse has endpoint errors tending to zero
in shape and rescaled velocity. Its limiting comparison is with the same
rest-to-rest problem. The new upper construction prescribes the shape,
without holding the external control Hamiltonian or its strength fixed.

## Scalar speed limit

On a unit interval suppose x starts and ends at rest and
x′²+|x″|≤k². Orient x so the total change is positive.
The function y=exp(x−x(0)) satisfies y″≤k²y. The comparison

    y(b) ≤ y(0) cosh(kb) + y′(0) sinh(kb)/k

follows by differentiating y(t) cosh(k(b−t)) + y′(t) sinh(k(b−t))/k.
Apply it to the first half and to x(1)−x(1−t) on the second half.
This gives d≤2 log cosh(k/2), or k²≥K(d), with zero handled by
continuity. The proof also permits endpoint speeds tending to zero by
using any strictly larger positive k in the limit.

The sharp increasing path has velocity k tanh(k min(u,1−u)).
It saturates the bound almost everywhere and integrates to d.
Its acceleration jumps at the midpoint. The value is an infimum
over smooth histories. For a fixed number n of equal displacement
legs with rest at each join, even allowing free placement of the joins,
the optimum becomes

    n² K(d/n) = 4nd + O(d²) for fixed d and large n.

Some leg lasts at most 1/n, and equal durations attain the limiting
bound. This applies also to a round trip with d the total distance
and opposite signed legs. For √2 total displacement and one midway stop
the peak coefficient rises to 12.70810. This is a cost of specified
rest conditions. A measurement need not bring a mode to rest.

## Lower bound for arbitrary sequences of geometries

Use H=ε²Cτ and the spatial test estimate of the previous note. It uses
only the energy inequalities and therefore still applies when the shape
changes with ε. Bounded mean ε log T implies bounded mean entry H and
uniformly bounded ⟨H(u)⟩. In particular

    H ≥ ψ_u² + |ψ_uu−ε²η²ψzz|.

For any fixed nonnegative smooth spatial weight φ with mean one,
x(u)=⟨φψ⟩ obeys

    x′²+|x″| ≤ ⟨φH(0)⟩ + Oφ(ε).

Indeed use Jensen on the first term and integrate the spatial second
derivative twice onto φ. The spatial L² norm of ψ is uniformly bounded
by its entry norm plus the integral of the L² norm of ψ_u, so that error
is Oφ(ε²). The rest follows from the transport estimate. This avoids
assuming that small-scale spatial derivatives stay bounded.

The scalar limit now gives liminf ⟨φH(0)⟩ ≥ K(|⟨φ(p₁−p₀)⟩|).
Use weights concentrating near a maximiser for the peak. For the mean,
sum normalised local tests with weights given by the masses of a smooth
partition of unity, then shrink its mesh. Continuity of the signed
displacement and K gives ⟨K(d)⟩. Transfer these tests to durations
using the previous terminal-interval bound and let the tested fraction
increase to one. The same argument on the shortest leg applies if
the intermediate cuts and rest conditions are imposed globally for
equal profile increments.

## Matching smooth histories

At each z take the signed scalar path with k²=K(d(z)). For d=0 keep
the profile constant. The family is continuous in z, including at zeros,
and has bounded velocity and weak second time derivative. Compress it
into [h,1−h], extending constantly to both sides. The local cost is
bounded almost everywhere by K(d)/(1−2h)². Smooth by nonnegative
normalised convolution in time and periodic space with radii less than
h/2. Convexity of (v,a) ↦ v²+|a| preserves the bound up to the spatial
modulus of continuity of K(d). The smoothed endpoints differ only by
spatial smoothing of p₀ and p₁. Add their endpoint errors back with
fixed smooth interpolation weights constant near each end. This costs
o(1) uniformly in the time derivatives as h decreases to zero.

For each fixed smooth approximation use the matching C construction
of the previous note. Its proof only needs a fixed smooth ψ(u,z)
and its spatial derivatives. Take ε to zero first, then remove the
smooth excess in the metric and send h to zero. For the cosine peak
alone one may instead multiply the scalar path at the antinode by
cos z. This preserves a single spatial mode and the optimal peak.
Its limiting mean coefficient is 2K(√2)/π, since the scaled local
cost peaks at zero velocity. Allowing spatially varying timing gives
the smaller mean above.

[Lean](ClockOptimum.lean) verifies the hyperbolic comparison for globally
differentiable inputs satisfying its hypotheses and the extremal speed
identity. The same differentiation uses only interval hypotheses here.
[Python](clock_optimum.py) integrates the velocity equation independently,
inverts the distance numerically and checks the coefficients.
The spatial limit, smoothing and geometry arguments are analytical.
No material equation of state, quantum detector or universal registration
law has been derived.
