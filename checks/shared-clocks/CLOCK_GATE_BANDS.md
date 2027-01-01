# Can local start and stop events reveal earlier curvature?

[Lean](ClockGateBands.lean) · [Exact checks](clock_gate_bands.py) · Output · [Field response](CLOCK_RADIATION.md) · [Shared signals](CLOCK_OVERLAP.md) · [Common past](CLOCK_COMMON_PAST.md)

A homogeneous trigger opens each receiver. A light pulse from its neighbour closes it. Each incoming signal toggles one bit. In a specified expanding geometry, the mean bit and correlations at four ratios of separation suffice in principle to distinguish strictly positive, zero and strictly negative Ricci scalar when it has a fixed strict sign or vanishes throughout the relevant interval. The diagnostic uses the population law. A single row of bits cannot determine a curvature sign.

## 1. Gates without emission scheduling

Use spatially flat FLRW in three spatial dimensions, conformal time t, positive scale factor a, and c = 1. Place comoving receivers equally spaced on a line, with coordinate spacing d. A common local scalar, for example a monotone homogeneous temperature, crosses a threshold once. All receivers then open together by homogeneity, send distinguishable start flashes and close on the first nearest-neighbour flash. This gives a window [o−d,o] in conformal coordinates. The protocol needs neither a calibrated d nor an elapsed-time counter. It still supplies a homogeneous trigger, a geometry, comoving locations, a ratio of baselines and a prepared bit per receiver. The flashes are excluded from the count.

Let independent Poisson sources fire at rate Γ(t) per unit proper four-volume and send null signals regardless of whether any receiver is open. Each hit in the window toggles the local bit. Denote its sign by Y = (−1)^N. Write V for the mean count at one site, K(b) for the mean number of common events at separation bd and assume V finite. Independent disjoint counts and the Poisson generating function yield

    m = E Y = exp(−2V),       C_b = E(Y_i Y_j) = exp(−4(V−K(b))),
    Z_b = 4b K(b)/π = b [log C_b − 2 log m]/π.

No event labels are stored by this protocol. Estimating m and C_b requires repetitions or justified spatial averaging. In particular, the common one-site term must be included before multiplying by b. Exponentially small parity means can make estimation unusable.

## 2. Where the old events go

Set x = 2(o−t)/d and W(x) = d⁴ Γ(o−dx/2) a(o−dx/2)⁴. Use zero weight outside the source history. In units d the emission locations seen by one gate form a shell of outer radius x/2 and inner radius max(0,x/2−1). Denote by J_b its intersection volume with the second shell multiplied by 2b/π. The volume element gives

    V = (π/12) ∫₀^∞ [x³−(x−2)₊³] W(x) dx,
    Z_b = ∫₀^∞ J_b(x) W(x) dx.

For b ≥ 2, inclusion and exclusion of the two inner balls gives

    6 J_b(x) = b(2x+b)(x−b)₊²
               − 2[b²+2b(x−1)−3](x−b−1)₊²
               + b[2(x−2)+b](x−b−2)₊².

An independent derivation uses the distances r,s from each centre. Cylindrical coordinates give volume element 2πrs dr ds/b after integrating around the axis. Integrate 4rs over the square of allowed distances subject to r+s ≥ b. The other triangle inequality is automatic. This gives the same polynomial and a separate exact check.

J_b vanishes for x ≤ b. For x ≥ b+2 the whole square contributes and J_b = (x−1)² regardless of b. Thus taking differences of the four Z values eliminates all history older than six gate widths. Introduce

    A = J₂−J₄,      B = J₄−J₈,      C = J₈−J₁₀.
    A[W] = Z₂−Z₄,   B[W] = Z₄−Z₈,   C[W] = Z₈−Z₁₀,

where A[W] means ∫ A(x)W(x) dx. The three kernels are strictly positive respectively on (2,6), (4,10), (8,12) and zero outside. Every surviving signal was emitted **before the receivers opened**, between one and six window widths before closing. Earlier emission rates can vary arbitrarily subject to homogeneity and integrability. Differences cancel their population contributions, including those of events that reach the receivers at distinct instants.

For instance on successive intervals [r,2r), r = 16·2ⁿ, set W = r⁻⁴. The mass of a receiver's full past in units π/12 on each interval is 15/4. The new window contributes only 14/r−18/r²+8/r³ in those units. The latter series converges while the former diverges. This discrete example and the smooth case in [Common Past](CLOCK_COMMON_PAST.md) permit infinitely many previous arrivals and a finite new count. If V itself is infinite, starting a bit in the window no longer defines a finite parity count. Formal cancellation of infinite intensities is invalid.

## 3. An exact test with no fitted curvature scale

On [2,12] assume W is continuous and strictly positive. Write F = W^(1/4). Find an affine Q such that P(x) = max(Q(x),0)⁴ matches the two outer readings A[W] and C[W]. The positive part is solely a fitting device. Define

    Δ = B[W] − B[P].

**Strictly convex F gives Δ < 0. Affine F gives Δ = 0. Strictly concave F gives Δ > 0.**

### Why the fit exists and is unique

Divide the outer readings by their respective unit readings. If the right mean exceeds the left, try Q = c(x−z), c > 0, z < 6. The ratio of right to left means is continuous, tends to one as z goes to −∞ and diverges as z approaches 6. For a smaller right mean use Q = c(z−x), z > 8, with ratio going from zero to one. Equal means admit a constant. In each case c fixes the left reading. Distinct fits with the same positive reading on an outer band require their affine functions to agree somewhere inside it. Indeed a strict one-sided ordering on the positive portions changes the integral, and a change in ordering with both signs represented forces a crossing. For two oppositely sloped candidates whose positive portions are disjoint this last crossing could be below zero, but still inside the band. Either way, equality requires an affine crossing in each of two disjoint bands. Two distinct lines cannot do this.

### Why overlap does not spoil the test

Set g = W−P. Its sign including zeros is exactly that of f = F−Q since F > 0. Matching the outer integrals supplies roots r in (2,6) and s in (8,12). If f is strictly convex its signs are +,−,+ on the intervals split by r,s. Form

    D(x) = B(x) − [B(r)/A(r)] A(x) − [B(s)/C(s)] C(x).

For x ≤ y ≤ 7, B(x) A(y) ≤ B(y) A(x). For 7 ≤ x ≤ y, C(x) B(y) ≤ C(y) B(x). To see this, factor J_b = (x−1)² S_b, where S_b rises monotonically from zero at b to one at b+2. In the first overlap B/A is S₄/(1−S₄). In the second C/B is S₈/(1−S₈). The cross-product inequalities include zero endpoints. Lean checks the two monotone polynomial fractions in S_b and both inequalities.

Consequently D has weak signs −,+,− and D(7) > 0. Thus Dg is everywhere nonpositive and strictly negative in a neighbourhood of 7. Its integral is Δ by the two matching conditions. Reverse the signs for concavity. In the affine case the true line fits. The same reasoning distinguishes two positive profiles directly whenever their fourth roots have a strictly convex or strictly concave difference.

## 4. Physical scope

Assume Γ is constant and positive only over the lookback interval (2,12). Then F = Γ^(1/4) d a(o−dx/2) there, and for the metric convention of [Clock Radiation](CLOCK_RADIATION.md),

    Ricci scalar = 6 a″(t)/a(t)³ = 24 √Γ F″(x)/F(x)³.

Positive scalar curvature throughout therefore gives a negative residual, negative curvature a positive one. A radiation scale factor linear in conformal time gives zero. Vanishing Ricci scalar does not imply vanishing spacetime curvature. If curvature changes sign the test alone cannot classify the history. A variable source rate can reproduce any positive W on a different scale factor by choosing Γ = W/(d a)⁴ in the corresponding coordinates. This is an exact ambiguity.

[The earlier field calculation](CLOCK_RADIATION.md) predicts a strictly negative first variation of the Ricci scalar sufficiently late. For a family actually realising that expansion in C² on a fixed compact late interval and small positive perturbation, the residual would be positive. For two histories with equal unperturbed affine tails and a strictly signed difference between the second time derivatives of their first-order scale responses, the direct comparison above also separates them. Small constant first-order changes in trigger date, spacing or constant source intensity add only affine terms to the first-order difference of F on the common affine background. This argument needs the stated control of remainders. The earlier linear calculation gives no nonlinear existence theorem or signal-to-noise guarantee.

## Verification boundary

[ClockGateBands.lean](ClockGateBands.lean) proves the piecewise kernel and tail identities, band support, order and integrated sign arguments, clipping and affine sign reductions, and the two octave series statements. It assumes the kernel definition, continuity (extend the profile continuously outside the compact interval), chord inequality and outer matching. Construction of the fit, spherical geometry, source model, statistical inversion and cosmological interpretation are analytical. [Rational checks](clock_gate_bands.py) compare 2,052 kernel evaluations with independent radial integration, isolate the affine fit by rational bracketing for nine profiles, including clipped lines, and test exact tail cancellation. Parity inversion alone uses floating point. No claim is made about deriving spacetime or a universal clock from the recording rule.
