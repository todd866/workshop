# A spherical clock pulse and a limit on its reach

[Lean](ClockRadial.lean) · [Numerical checks](clock_radial.py) · Output · [One-dimensional proof](CLOCK_FRONT.md)

How far does one clock seed spread? The energy of the untriggered region changes the answer.

* **Flat background.** In three spatial dimensions, the same local scalar law as on the line can carry the phase past every fixed level. Spherical spreading competes with a shell that keeps releasing energy and sending a signal inwards. For a class of finite-order pulse edges, absolute phase differences on a bounded region tend to zero. Monotone ticking in this case remains open.
* **Gravitating background.** On expanding, spatially flat spherical initial slices, a positive energy density in the undisturbed exterior bounds how far even light can carry the sign of a compact kick. This holds for arbitrarily long exterior evolution. Equal and opposite kicks have identical initial geometry.
* **Scope.** These are separate calculations. The second uses the exact exterior of the gravitating initial data. The [coupled core calculation](CLOCK_CORE.md) solves the homogeneous central region up to possible shell contact. The inhomogeneous transition remains open. In particular the first calculation cannot be imported inside the second as a theorem.

## 1. A three-dimensional field

Use c=1 and normalise the instability scale to one. Fix

    f(u) = u max(0,1−|u|)²,     F(u) = ∫₀ᵘ f(s)ds,     V(u) = V₀−F(u).

First hold the metric flat. The equation u_tt−Δu=f(u) is independent of V₀. Set u(0,r)=0, u_t(0,r)=g(r), with a smooth enough nonnegative radial kick of outer support radius 1 (C² suffices). The seed can be arbitrarily small but must be nonzero. Both signs are possible by reflection. The real phase is unwrapped, and the force is zero on the plateaux |u|≥1. This is a field with an available energy drop of 1/12 per unit volume, not a finite-energy universe.

Use p=t+r, q=t−r, W=r u. Write U(p,q)=u(t,r). For r>0,

    4 W_pq = W max(0,1−U)²,    W(p,p)=0,    U(p,p)=2 W_p(p,p).

Positivity follows from the three-dimensional retarded solution formula. In the radial integral, the source contribution at time s has radial limits |r−(t−s)| and r+t−s, positive weight ρ/(2r), and integrand f(u(s,ρ)). The free velocity term uses the same positive kernel at s=0. Picard iteration from zero stays nonnegative and converges on every bounded time interval by the Lipschitz bound on f and the iterated wave kernel. The centre follows by continuity. Outside r≤1+t nothing has changed. See [Stanford's wave equation notes](https://web.stanford.edu/class/math220a/handouts/waveequation3.pdf) for the spherical mean method.

## 2. The width of the leading transition

On p≥1 and −1≤q≤0 put y=1+q, w(p,y)=W(p,y−1) and h(y)=w(1,y). Here U=2w/(p+1−y). We have

    w(p,0)=0,   4 w_py=w(1−U)₊²,   w_p≥0,   w_y≥0.

The initial characteristic derivatives are nonnegative because the Cauchy values of W_p and W_q at t=0 are both r g(r)/2 and W_pq≥0. Also h(0)=0 and h(y)≥½∫_{1−y}¹ r g(r)dr>0 for y>0.

The key step is to bound how sharply w can turn on. A very thin transition could otherwise make the returning signal negligible. Put a=1/64. Fix a large p and any Y with w(p,Y)≤ap. Define the linear comparison

    L(s,Y)=∫[0,Y] I₀(√(s(Y−z))) dh(z),
    k(b)=(1−2w(b,Y)/b)₊²,    T=∫₁ᵖ k(b)db,    Δ=p−1−T.

I₀ is a modified Bessel function. In the rectangle ending at (p,Y), the coefficient of w in 4w_by lies between k(b) and 1. Iterating the positive double integral, or changing the integration variable to the accumulated k, gives

    L(T,Y) ≤ w(p,Y) ≤ L(p−1,Y).

The upper comparison also holds at every earlier b with linear argument b−1. This comparison is for a given solution's nonnegative coefficient. It needs no monotonicity of f as a function of u. The kernel follows by summing the iterates (s(Y−z)/4)ⁿ/(n!)² against dh.

Write I=∫₁ᵖ w(b,Y)/b db. Then Δ≤4I. Also Δ≤p/2 for p≥4, by bounding the loss by 1 up to p/4 and by 16a thereafter. On [1+T,p] one therefore has w(b,Y)/b≤2a. Thus

    I ≤ B + Δ/32,     B = ∫₀ᵀ L(s,Y)/(1+s) ds.

For clarity, a bound uniform in Y follows directly from the [Bessel series](https://dlmf.nist.gov/10.25) and [integral representations](https://dlmf.nist.gov/10.32). Put H=max h and λ=√(T(Y−z)). For λ≤½ log p use I₀(λ)≤exp(λ)≤√p and integrate the weight. For larger λ the constant term contributes at most log p. Every n≥1 term picks up at most 1/n≤2/(n+1) upon integration, so their sum is at most 4 I₁(λ)/λ≤8 I₀(λ)/log p. Hence

    B ≤ H(√p+1) log p + 8 L(T,Y)/log p ≤ 9 a p/log p

for sufficiently large p, with the onset depending on g. Combining the bounds yields I≤11 a p/log p. For 0≤y≤Y we have

    w_y(p,y) ≤ max h′ + p I/4 ≤ 3 a p²/log p = M.

Here w_y is controlled by integrating w_py≤w/4, and max h′ is fixed. The last inequality uses max h′≤a p²/(4 log p) eventually.

## 3. What returns to the centre

There must be a transition w(p,Y)=ap for all sufficiently large p. Otherwise the comparison at Y=1 gives

    ap ≥ L(T,1) ≥ h(1/2) I₀(√(p/6)),

which eventually fails since T≥p/3 and I₀(z)≥exp(z/2)/3 for z≥0. Choose the first transition. Up to it U≤2a, so w_py≥w/8. The quantity 16 M w_p−w² starts at zero and has nonnegative y derivative. Since w_p is nondecreasing in y,

    A(p) := W_p(p,0) = w_p(p,1) ≥ (ap)²/(16 M) = log p / 3072.

This conservative coefficient is independent of the kick. The time needed before it applies is not uniform as the kick shrinks. The zero seed remains at zero.

For 0≤q≤p the source is positive or zero, hence W_p(p,q)≥A(p). Integrating along the last half of [q,p], using W≥0 at the midpoint, gives U(p,q)≥log(p/2)/3072 for sufficiently large p. The axis follows from U(p,p)=2W_p(p,p). Thus every fixed location eventually exceeds every fixed phase level.

In particular the whole inner region 0≤q≤p is eventually above 1. For those p, W_p(p,q)=A(p) throughout that interval. With both endpoints late enough,

    u(t,0)=2 A(t),    u(t,r)=(1/r) ∫_{t−r}^{t+r} A(s) ds.

The shell is essential. A free three-dimensional wave from compact Cauchy data would pass the centre and leave it quiet.

## 4. When the phase differences vanish

Assume additionally that h(y)≥c yⁿ near 0 for some c,n>0. For example, g(r)=ε(1−r²)₊ᵏ with k≥3 gives this bound with n=k+1. The transition occurs by Y=K log²(p)/p for any fixed K>24(n+1)² and large p. Indeed the same contradiction now uses

    ap ≥ h(Y/2) I₀(√(p Y/6)) ≥ c (Y/2)ⁿ exp(√(p Y/6)/2)/3.

For all s between p/2 and p, that transition lies below y₀=2K log²(p)/p. At y≥y₀ we therefore have w_p(s,y)≥log(s)/3072. Integrating over s gives w(p,y)≥p log(p/2)/6144, eventually exceeding (p+1)/2. Thus the force is confined to 0≤y≤y₀ on the outer strip.

Since w_py=(p+1−y)f(U)/8, we get A(p)=O(p y₀). Differentiating within the active layer gives

    4 ∂p w_py = w_p(1−U)(1−3U) + U²(1−U).

On the plateau this derivative is zero. Using 0≤w_p≤A(p) on the strip gives |A′(p)|≤y₀(A(p)+1)/4=O(log⁴(p)/p)→0. The free-wave average in section 3 now gives, uniformly for r in any bounded interval,

    u(t,r)−u(t,0) → 0,              u_t(t,r) → 0.

A diverging phase can still run backwards on short intervals. The term 1−3U changes sign. We have neither a proof of eventual monotonicity nor the rate-ratio result of the one-dimensional problem. The radial result is restricted to spherical data.

## 5. A gravitational obstruction

Now let the scalar gravitate in general relativity. A constant shift of V changes nothing in the flat field equation, but it changes the stress tensor. With no bare cosmological constant and V₀≥0, the undisturbed state has H²=8πG V₀/3. In particular zero energy on the final plateau corresponds to V₀=1/12, so the undisturbed exterior has H>0.

Choose spatially flat initial slices and the expanding sign of the extrinsic curvature. Prescribe constant field u=0 and **normal** derivative g(r), supported inside radius R. There is no momentum density. The energy density is V₀+g²/2. Put

    M(r) = 4π ∫[0,r] s² g(s)²/2 ds,
    v(r)² = H²r² + 2GM(r)/r,    K^r_r = −v′,    K^θ_θ = K^φ_φ = −v/r.

In an orthonormal spherical frame the two angular eigenvalues are both −v/r. The flat Hamiltonian constraint follows from K²−KⁱⱼKʲᵢ=2(r v²)′/r²=16πG(V₀+g²/2), where K alone denotes the trace. The radial momentum constraint is (−v/r)′=(−v′+v/r)/r. With H>0 the origin is regular for smooth radial data. This accounts for the extra energy of the kick rather than matching that extra mass to a pure de Sitter exterior.

Beyond R let m=GM(R). Until disturbed, the exterior is the expanding [Painlevé–Gullstrand patch of the Kottler solution, equation 6.15](https://arxiv.org/pdf/2207.08375#page=23),

    ds² = −dt² + (dr−v(r)dt)² + r²dΩ²,    v(r)=√(H²r²+2m/r).

This is the vacuum solution with cosmological term 3H². The field is constant there and f(0)=0. Local uniqueness in the domain of dependence identifies this portion of the development with the reference exterior. For the even potential, changing g to −g preserves the initial metric, extrinsic curvature and energy. More strongly, u→−u leaves the entire canonical stress tensor invariant, so gravity alone cannot carry the sign for this model. The exterior already includes the common extra mass m.

Consider the earliest outgoing radial light ray from R and a freely falling normal observer initially at r₀>R. In the comparison exterior their velocities are v+1 and v, respectively. Only their trajectories up to a first meeting are used. Write d(t) for the observer's radius minus the light radius and b(r)=v(r)−Hr. The excess b is nonnegative and nonincreasing, so until contact

    H d − (1+b(R)) ≤ d′ ≤ H d − 1.

This yields a bracket for initial separation d₀=r₀−R.

| Condition | Consequence |
|---|---|
| H d₀ < 1 | The bounding light ray catches the observer in finite time. |
| H d₀ ≥ 1+b(R), H>0 | The observer is outside the seed's causal future forever. |
| m=0, H>0 | The boundary is exactly d₀=1/H. |
| H=0 | Every finite separation is caught by the light ray. |

The first and last rows are causal permission. They do not guarantee phase formation. The exclusion follows from the lower differential inequality, which also holds without assuming the ordering. For H=0 the potential on the final plateau would be negative with the prescribed force. We make no claim about stability or late evolution of that interior.

One can also compute the exact causal threshold for H>0. Write x=HR, μ=2mH, X=Hr₀ and V(s)=√(s²+μ/s) in this paragraph. Comparing the two travel times to a common radius gives a meeting at finite radius precisely when

    ∫[x,X] ds/V(s) < ∫[x,∞] ds/[V(s)(1+V(s))].

The right side is the maximum advance light can gain. The code evaluates it with z=1/s, then inverts the left integral, whose primitive for μ>0 is (2/3) asinh(s^(3/2)/√μ). For x=1 and μ=0.1 the boundary is X≈2.00703157, inside the proved bracket [2,2.04880885]. These are model parameters, not measured cosmological values. The infinite-time obstruction uses this expanding exterior and this observer family. It is not a general no-go theorem for all cosmologies.

## 6. Numerical checks and verification boundary

[The calculation](clock_radial.py) integrates the exterior characteristic strip, starting from the radial Cauchy velocity. It separates the exact free part in the initial triangle and uses a graded transverse grid and fourth-order Runge–Kutta steps in log p for p≥1. At large p even the transition width can be below 10⁻⁴. The output reports resolution checks, a zero control and nine independent horizon quadratures.

For two amplitudes of the same k=3 shape, the phase **on q=0** reverses ordering.

| p | ε=10⁻⁴ | ε=10⁻⁸ |
|---:|---:|---:|
| 1,000 | 1.99787 | 0.01276 |
| 10,000 | 5.71254 | 6.89245 |

The comparison is between the same events in two flat-background solutions. These samples concern the expanding ray r=t=p/2. The separate output 2A(p) is a lower bound at the centre, equal to the central phase only after interior saturation. The reversal survived three grid resolutions at these two points. It is a numerical observation. Smaller seeds have no universal advantage established here.

[ClockRadial.lean](ClockRadial.lean) checks the scalar loss and width estimates, the strip derivative inequality and return bound, divergence given the stated layer hypotheses, the interior lower bound, saturation, the mean-value reduction and phase agreement given the derivative limit. It also checks the radial constraint algebra, stress-component sign identity, exterior flow bounds and the catch and exclusion results for the two specified trajectories. The Cauchy reduction, Bessel comparison and large-p layer hypotheses, derivative limit, spacetime identification, domain-of-dependence argument and exact horizon integral are analytical. Neither a full Einstein–scalar solver nor an origin of time is claimed.
