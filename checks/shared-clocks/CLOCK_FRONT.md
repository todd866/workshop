# A shared clock from a local disturbance

[Lean proof](ClockFront.lean) · [Numerical checks](clock_front.py) · Output · [Finite rotors](CLOCK_RISE.md) · [Rare seeds](CLOCK_SEED.md)

Can one small disturbance give arbitrarily distant regions a common phase when the interaction is local and reversible? In this one-dimensional field model the answer is yes, provided the disturbance points in one direction and the surrounding field stores energy.

Every fixed location crosses infinitely many phase levels. On any bounded region, the difference in **unwrapped** phase goes to zero. Rates go to zero too, but their **ratio tends to one**. Arbitrarily far away, an undisturbed region still exists at every finite time. A disturbance with opposite signs can leave a stationary boundary forever.

This is a different dynamical system from the finite mean-field rotors. The model takes the causal cone and the evolution parameter as inputs. What forms is a common internal clock on part of that geometry. The argument gives no primordial probability, preferred arrow, quantum theory or explanation of spatial dimension.

## A local field with an energy supply

In units with wave speed one take a real field with displacement zero and initial velocity g,

    u_tt − u_xx = f(u),         f(s) = s max(0,1−|s|)²,
    u(0,x) = 0,                u_t(0,x) = g(x).

Take g twice continuously differentiable, nonnegative and compactly supported with extreme support points −1 and 1. It can be asymmetric, have gaps and be arbitrarily small. Rescaling its amplitude changes the waiting time. There is no positive lower bound on the size of the kick.

Write F(s) = ∫₀ˢ f(y)dy. Then F=1/12 for |s|≥1. For |s|≤1 it equals s²/2−2|s|³/3+s⁴/4. The potential V=1/12−F has a maximum at zero, with negative second derivative there. Once the field reaches either flat part, the force vanishes. This is a deliberately chosen potential. Fields in a confining well need not keep turning.

    ∂t [(u_t²+u_x²)/2 + V(u)] = ∂x (u_t u_x).

The evolution is Hamiltonian and time reversible. The initial kick has finite kinetic energy. The prepared background has energy 1/12 per unit length and infinite total energy. At every finite time the exact finite balance relative to that background is

    ∫ (u_t²+u_x²)/2 dx = ∫ g²/2 dx + ∫ F(u) dx.

A real coordinate is crucial. One could display (cos u, sin u) and count crossings of 2πk. The force law is not periodic in u. There is no autonomous periodic rotor potential, permanent tick register, erasure cost or entropy increase in this argument.

## From a Cauchy problem to the two strips in Lean

Put p=t+x, q=t−x and use U(p,q)=u(t,x). The [one-dimensional wave formula](https://web.stanford.edu/class/math220a/handouts/waveequation1.pdf) gives

    U(p,q) = ½ ∫_{−q}^p g(y)dy + ¼ ∫_{−q}^p dr ∫_{−r}^q f(U(r,z))dz.

The force is continuously differentiable with bounded derivative. Picard iteration on finite cones converges by the iterated wave integral bound (the nth term is bounded by a constant times Lⁿt²ⁿ/(2n)! for Lipschitz constant L). Starting at zero, every iterate is nonnegative. The same formula gives zero outside |x|≤t+1. Differentiating gives

    U_p = g(p)/2  + ¼ ∫_{−p}^q f(U(p,z)) dz,
    U_q = g(−q)/2 + ¼ ∫_{−q}^p f(U(r,q)) dr.

Both are nonnegative. On the right strip p≥1, q≥−1, we have U(p,−1)=U_p(p,−1)=0 and U(1,q)>0 for every q>−1 by the endpoint of the support. Since U(r,q)=0 for r≤−1, we have U_q(1,q)≤‖g‖∞/2+2/16. This gives the initial bound in `Edge` with C=1+8‖g‖∞. The left strip follows by interchanging p and q. They belong to the same field. The formal argument starts with these derivative and boundary conditions.

## Why the clock keeps advancing

The argument works for any primitive F satisfying the bounds in `Law`, with the Lipschitz condition added for relative rates. On the right strip,

    0 ≤ U_q ≤ (p+C)/16,    0 ≤ U_p ≤ (q+1)/16,
    ∂q [(p+C)U_p − 4F(U)] = f(U)[(p+C)/4 − 4U_q] ≥ 0.

The bracket vanishes on q=−1. Hence U_p≥4F(U)/(p+C). For any fixed q>−1 the numerator is positive from p=1 onwards and cannot decrease. Integration along p gives

    U(b,q)−U(a,q) ≥ 4F(U(a,q)) log((b+C)/(a+C)),     b≥a≥1.

Every fixed level is reached, even on rays an arbitrarily small distance inside the moving edge. By reflection and monotonicity this includes every fixed spatial point. Once both null coordinates exceed a fixed threshold P with U(P,P)≥1, the field is on the plateau throughout that quadrant. In particular the released energy ∫F(u)dx lies between (t−P)/6 and (t+1)/6 for t≥P. The leading energy release grows linearly with the length recruited. It comes from the original unstable field.

Inside p,q≥1 both null derivatives are strictly positive. Thus u_t>|u_x|. Any given later level is crossed exactly once at each fixed point, and two different positions x,y reaching the same level inside this cone satisfy |Δt|<|x−y|. This compares equal readings of a clock already present at both locations. The initiating disturbance itself stays inside the original wave cone.

## Why distant clocks agree

For any d>0 the line q=−1+d eventually reaches the plateau. From then on U_p is independent of q above that line and is at most d/16 everywhere on the strip. Since d is arbitrary, U_p→0 uniformly in q as p→∞. Reflecting gives the other derivative. Integrating across any fixed rectangle in late null coordinates proves vanishing phase spread, including the count of complete turns. It also implies that elapsed background time between successive full turns diverges.

There is a stronger check against apparent agreement caused by slowing. For the example force, |f(b)−f(a)|≤|b−a|. Take Y=−1+d and outgoing slope A(p)=U_p(p,Y). For b≥a≥1,

    |A(b)−A(a)| ≤ d [U(b,Y)−U(a,Y)]/4.

Indeed the phase difference inside the strip is nonnegative and largest at Y because U_pq≥0. Integrate the force difference across its width d. If b−a≤D, the right side is at most dD A(ξ)/4 at an intermediate ξ by the mean value theorem. Applying the same bound from ξ to either endpoint controls A(ξ) by either endpoint divided by 1−dD/4. Taking d small and then waiting until the strip edge has crossed proves relative agreement for any bounded shift in p. Reflect and add the positive slopes to get

    u_t(t,y) / u_t(t,x) → 1.

For the stated asymmetric test, the measured phase range over [−2,2] falls from 0.03972 at t=16 to 0.00090 at t=128. The spread in rates divided by the central rate falls from 1.69% to 0.032%. These checks use centred finite differences at two spacings. They illustrate the limits and do not set an asymptotic power law.

## Geometry and failure cases

In the plateau quadrant U=A₀(p)+B₀(q) by the free wave equation. Define the spatial coordinate Z=A₀(p)−B₀(q). Both functions have strictly positive derivatives and are unbounded above by the strip estimate. The coordinates are invertible on their image and

    dU²−dZ² = 4 A₀′(p) B₀′(q) (dt²−dx²).

The clock therefore recovers the **given** causal cone up to scale in the wake. The conformal factor is positive at every finite interior event but tends to zero at each fixed position. A coordinate change in this model produces no gravitational field equation.

With g=0 uniqueness leaves the field at zero indefinitely. With odd g, oddness of f and uniqueness force u(t,−x)=−u(t,x). The centre stays at zero even if both sides move. The control run uses this symmetry. Time reversal is equally important. For the positive initial pulse, u(−t,x)=−u(t,x) by uniqueness. The preparation can sit between two oppositely signed branches. The result does not select a thermodynamic arrow.

## Relation to prior work and proof boundary

[Instability during symmetry breaking](https://arxiv.org/abs/hep-ph/0012142) and [using a scalar as an internal clock](https://arxiv.org/abs/gr-qc/0604013) have precedents in different systems. The question here is whether a compact seed recruits a common reading and rate in a reversible, spatially inhomogeneous classical field. No priority claim is made.

`ClockFront.lean` verifies the example force and its integrated release, null comparisons, passage, derivative decay, patch synchronisation, relative rates, strict ordering, unique later crossings given continuity, the spacelike level test, the conformal identity and the odd-centre implication. The Cauchy construction, conservation integral, decomposition on the plateau, and symmetry of the PDE solution are analytical arguments. The supplied sign of the seed, prepared unstable background and flat potential matter. The result neither derives the kick nor addresses competition between many random seeds or expansion in three dimensions.

[The spherical calculation](CLOCK_RADIAL.md) finds a returning signal in three spatial dimensions and a limit to the causal reach of a single founder in an expanding gravitating exterior. The one-dimensional monotonicity result does not yet extend to the radial model.
