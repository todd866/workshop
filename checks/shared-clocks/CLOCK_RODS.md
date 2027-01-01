# Identical expansion histories with different readings of a material clock

**Propagation update.** A [full check of coupled disturbances](CLOCK_CONE.md) finds a superluminal characteristic in the original finite-probe example for positive drift. A derivative coupling restores propagation inside the metric light cone throughout the checked interval and preserves both exact histories. The transverse calculation distinguishes the corrected theories on the zero-probe branch.

Two exact classical solutions of one Einstein–matter model can have the same expanding metric throughout a common interval while an interacting scalar clock develops different readings. The initial difference is the relative orientation of two oscillatory fields. In the example below the fields start from rest. Their energies, clock reading, first two clock derivatives, gravitational data and initial stress tensors agree. The first clock difference is cubic in elapsed proper time.

The time read by this material system is distinct from metric proper time. The example uses deliberately chosen derivative couplings and a highly symmetric population. It does not show that ideal clocks disagree, that the Einstein equations are indeterminate or that spacetime emerges. Its relevance to the smooth shift calculation is that a common gravitational constraint algebra can coexist with different propagation rules and dynamical reference fields.

## 1. A single covariant action

Use signature −+++, a flat spatial torus of period 2π, Einstein gravity with zero cosmological constant, a real scalar T, and three angular scalars Rᵃ of unit winding. Write X=−∂T·∂T, where the dot contracts with the inverse spacetime metric. The Lagrangian below is multiplied by √(−g) in the action. Take α, κ positive.

    L = α X² − (κ/2) Σₐ ∂Rᵃ·∂Rᵃ + Σ_{a,s} L_{a,s}
    L_{a,s} = ½ Σᵢ [ |∂T·∂φᵢ + s vᵢ(T) ∂Rᵃ·∂φᵢ|²
                   − cᵢ² ( X ∂φᵢ·∂φᵢ + |∂T·∂φᵢ|² ) ]
              − ½ X² Σᵢⱼ Bᵢⱼ φᵢ·φⱼ.

Each (a,s) uses its own two real doublets φ₁,φ₂, one copy per axis a and sign s=±1, giving m=6 copies. The doublets have ordinary internal Euclidean products. B is a positive symmetric mass matrix with B₁₂=g. The constants cᵢ>0 and functions vᵢ(T) are couplings in the action. No coordinate-time schedule enters it.

Spatial scalar gradients preserving a homogeneous geometry have precedent in [Koh et al.](https://arxiv.org/abs/1304.7924). A kinetic scalar can act as a [barotropic fluid](https://arxiv.org/abs/1002.1376), and derivative couplings may introduce [characteristic cones distinct from the metric cone](https://arxiv.org/abs/0708.0561). [Conformal stealth solutions](https://arxiv.org/abs/1307.6534) furnish a related background degeneracy. The clock and probes here carry nonzero total stress.

### Why the constraint comparison changes

For a covariant matter scalar L depending on scalar fields and their gradient Gram matrix, let uᴬ be the normal velocities and xᵢᴬ the spatial derivatives. Its Gram entries are −uᴬuᴮ+qⁱʲxᵢᴬxⱼᴮ. Define M as −2 times the symmetric Gram derivative. Then p=√det(q) M u, and the Hamiltonian gradient derivative at fixed momentum is √det(q) qⁱʲ M xⱼ wherever the Legendre map is regular. In the smeared normal bracket the field-space contraction is

    √det(q) uᵀ M xⱼ = pᵀ xⱼ.

The equality is just symmetry of M. Antisymmetrising the smearings leaves the usual spatial momentum density with shift qⁱʲ(N∂ⱼM−M∂ⱼN). The gravitational cross terms cancel since there are no metric derivatives in the matter action. The identity includes T and the rods. The earlier closure classification restricted the kinetic and gradient matrices to depend on field values. Here the kinetic response depends on gradients. Freezing the reference fields before taking the bracket would lose terms.

### Linear waves on a backreacting solution

Use ds²=a(η)²(−dη²+dx²) and Rᵃ=xᵃ modulo periods. With zero probes, T=η solves the clock equation. The clock and rods have densities 3α/a⁴ and 3κ/(2a²) and equation-of-state parameters 1/3 and −1/3. The Friedmann equation is (a′)²=8πG(α+κa²/2).

At quadratic order in the probes a⁴ cancels all metric factors in their action, giving exactly

    ½ Σᵢ [ |φᵢ′ − s vᵢ(T) ∂ₐφᵢ|² − cᵢ²|∇φᵢ|² ] − ½ Σᵢⱼ Bᵢⱼ φᵢ·φⱼ.

The momentum is φᵢ′−s vᵢ ∂ₐφᵢ. Legendre transformation recovers the positive drift Hamiltonian of the pulse calculation if |vᵢ|<cᵢ. One can also choose |vᵢ|+cᵢ<1. The probe stress and reference response enter at second order. The probe Hamiltonian alone is insufficient as a source in the Einstein equations.

## 2. Exact finite-amplitude solutions

Allow T to evolve, write τ=T′, let J(x,y)=(−y,x), and identify a doublet with a complex number. Use an integer k>0 and two common amplitudes qᵢ(η). In the two copies on axis a take

    φᵢ⁺ = exp(ikxᵃ) qᵢ,        φᵢ⁻ = exp(ikxᵃ) conjugate(qᵢ).

There is no averaging over space or over realisations. The internal rotation removes all x-dependence in scalar contractions. In the probe equation ∂ₐ acts by kJ and conjugation reverses J. Thus both signs obey the same reduced equation after conjugating back. Each pair cancels momentum flux and the time component of the extra rod current. Spatial rod currents have constant spatial coefficients, so their divergence vanishes. The bare winding rods already solve their own equations. The clock current has homogeneous components. A copy contributes spatial anisotropy only along its own axis, and permutation of the three identical pairs makes the sum isotropic.

The clock and probe terms each have two inverse-metric factors. Their combined classical stress is therefore traceless by metric scaling with the fields fixed. It is separately conserved on this ansatz since the bare rod stress is conserved. Spatial isotropy and conservation imply ρ′+4(a′/a)ρ=0 for this part. Consequently C=a⁴ρ is constant. The Einstein equations reduce to

    3(a′)²=8πG [C + (3κ/2)a²],       a″=4πGκa.

The second equation follows by differentiation on the expanding branch. Equal C and equal initial a on that branch give identical geometry. The cancellation uses all copies and can fail for a generic perturbation.

### Matter equations

Put K=diag(k²cᵢ²), U=qᵀKq and V=qᵀBq, including the internal dot products. Let b=q′ and eᵢ=τ bᵢ−vᵢ kJqᵢ. The conformal Lagrangian of the clock and probes per coordinate volume is

    L_c = α τ⁴ + (m/2) [ |e|² − τ² U − τ⁴ V ].

For each plus copy pᵢ=τ eᵢ. The factor m cancels out of its equation. Define lᵢ=k pᵢ·Jqᵢ. The homogeneous equations are

    pᵢ′ = vᵢ k J eᵢ − τ² (Kq)ᵢ − τ⁴ (Bq)ᵢ,
    P = 4α τ³ + m [Σᵢ eᵢ·bᵢ − τ U − 2τ³ V],
    P′ = −m Σᵢ (dvᵢ/dT) lᵢ/τ.

These are the reduced probe equations and the full homogeneous clock equation. In particular the clock responds to an orientation-dependent current. The conserved conformal energy C=τP+m Σᵢ pᵢ·bᵢ−L_c is the Hamiltonian including the clock. This is the stress density above since the rods have zero time derivative. Holding τ fixed by hand would generally violate the clock equation.

## 3. The first separation of the clock readings

Choose vᵢ(T)=dᵢT near the initial slice. Set a(0)=1, T(0)=0, τ(0)=1, b(0)=0 and

    q₁(0)=A(1,0),        q₂(0)=σ A(0,1),        σ=±1.

Both orientations have the same U and V and the same momenta. Their common radiation energy and initial clock Hessian are

    C = 3α − m(U+3V)/2,       D = 12α − m(U+6V).

Choose α,κ>0 and A small enough to make both positive. At this slice vᵢ=bᵢ=0, so the clock, rod and probe time Hessian is block diagonal with positive entries. The reduced equations are smooth ODEs locally by inversion of the velocity Hessian. The ansatz solves the full equations as checked above, hence gives exact solutions on a common open interval. No global existence claim is needed.

For the derivative calculation let f=Kq, h=Bq, jᵢ=kdᵢJqᵢ. The velocity form of the clock equation, before eliminating b′, is

    [12ατ² + m(|b|²−U−6τ²V)] τ′ =
       m [ T|j|² + (2τ f+4τ³ h)·b − (2τ b−T j)·b′ ].

At zero it gives τ′=0 and the probe equation gives b′=j−f−h. Differentiate the clock equation once. The derivative of the bracket multiplying τ′ drops out. Each real component on the right contributes

    j² + (2f+4h)(j−f−h) − [2(j−f−h)−j](j−f−h)
      = j(5f+7h) − (4f+6h)(f+h).

The sum j·f vanishes and j·h=σ k g A²(d₁−d₂). All remaining terms are even in σ. Thus

    T₊‴(0) − T₋‴(0) = 14 m k g A² (d₁−d₂) / D.

The plus and minus subscripts here compare two complete solutions, each containing both copy signs. At any common initial scale factor a₀ the difference of third derivatives in comoving proper time gains the factor a₀⁻³ since the lower derivatives agree. Equivalently one can compare T at equal spatial volume (2πa)³. A common reparametrisation does not remove the split. The physical material reference is sensitive to its couplings, as a nonideal clock can be in ordinary GR. The relative orientation, the off-diagonal coupling and unequal clock response slopes all matter.

## 4. A local stability check and numerical controls

Take 8πG=1, α=κ=k=1, A=1/8, c=(1/2,3/4), d=(1/8,−1/8), B with diagonal 2 and g=−1. Then C=2.3994140625, D=4953/512 and the signed third-derivative difference is **−56/1651**.

At the initial data the rods have their canonical metric speed. Terms proportional to v vanish in the principal part, since v(0)=0 and variations of v(T) carry no derivatives. The term involving the metric can be treated in a wave gauge, since matter uses only first derivatives and introduces no principal metric–matter mixing. For the clock and probes, freezing the gradients and expanding the action to second order in derivatives of perturbations gives the following test in any unit spatial direction n. Write sᵢ=cᵢ², Pᵢ the background gradient in that direction, with copy labels suppressed. Each species has Σ_copies |Pᵢ|²=2k²A². The clock has time coefficient D and spatial coefficient

    W=4α−2mV−mU−2k²A² Σᵢ(1−sᵢ) = 803/256.

The mixed term in the frozen Lagrangian, up to derivatives of products, is −Σᵢ(1+sᵢ) δT′ Pᵢ·∂ₙδφᵢ. Indeed the squared contraction gives −(1−sᵢ) and variation of X in the gradient term supplies −2sᵢ. The time and spatial quadratic forms are positive. For a fixed n the real symmetric characteristic pencil has real roots, since contracting a null eigenvector against the pencil gives a scalar quadratic with positive time and negative constant terms. For squared speed y≥1 the probe factors y−sᵢ are positive. Eliminating them leaves the Schur complement

    D y − W − 2k²A² Σᵢ (1+sᵢ)² y/(y−sᵢ) ≥ 529/84 > 0.

Thus the clock and probe sector starts strictly inside the metric cone. This check does not ensure stability or subluminality at later times. In particular the rods can mix with probes once v is nonzero.

[The numerical check](clock_rods.py) integrates the velocity equations with the clock Hessian solved at every stage. It independently differentiates the original unreduced matter Lagrangian with respect to all ten inverse metric entries and the temporal rod derivatives by complex steps. In units of a² times covariant stress, the expected entries are C+3κa²/2 and C/3−κa²/2 on the time and three spatial diagonals, with zero off-diagonals.

| Orientation | Scale factor at η=0.5 | T at η=0.5 |
|---|---:|---:|
| +1 | 1.6451490273 | 0.4865641457 |
| −1 | 1.6451490273 | 0.4870462971 |

The same analytic Friedmann solution is used in both rows. The independent stress and rod-current checks across two positions, four times and both orientations had maximum absolute residual below 3.7×10⁻¹². At η=0.0125 the finite estimate 6(T₊−T₋)/η³ was −0.0339104 against the exact limit −0.0339188. Removing g or equating the slopes eliminated the measured split. Reversing g reversed its sign. Run `python3 clock_rods.py` with the standard library.

[Lean](ClockRods.lean) checks the symmetric contraction, mirror cancellations, radiation derivative, linear action cancellation, differentiation of the clock source, assembly along a solution, handedness difference, initial cone inequality and example coefficient. The field variation, symmetry reduction, continuum existence argument and identification of the measured clock are analytical. This supplies a classical covariant setting for the earlier quadratic quantum calculation. Quantising the interacting clock, rods and metric together, and renormalising their stress, remain open.
