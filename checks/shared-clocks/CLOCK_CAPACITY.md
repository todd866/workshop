# How many readings can share one shell mass?

The three-branch ladder left open whether occupying many more branches could make a uniform clock readable at fixed total energy. In this two-shell model the answer depends on spectral geometry. Two uniform ladders of fixed positive bandwidth lose their fraction of distinguishable readings. Curving one spectrum to match the binding law restores perfect discrimination. Shrinking both bandwidths gives a different route to approximate stationarity.

## Fixed-bandwidth bound

Use the ordinary static branch of Static Pair. Each shell has N levels, with inner and outer spacings d and w both between fixed positive multiples of 1/N. Work in compact ranges away from the horizon, with fixed radii, 0<E<r and exterior root a(E)−F/R uniformly positive. Fix an admissible target exterior mass with root z bounded away from zero. Define

    f(E)=R[a(E)−z],    y(i)=[f(E₀+i d)−F₀]/w.

The exact mass condition for indices i,j is j=y(i). Since f′ is bounded and f″=(1−r/R)/(r a³)>0, there are constants L,μ independent of N with |y′|≤L and y″≥μ/N. The argument below uses these two properties alone.

Let K count grid points with |j−y(i)|≤η<1/2. There is at most one per column. Sort by increasing i and examine consecutive displacements (h,k). For any integer H≥1 there are at most N/H displacements with h>H. For a fixed h≤H, there are at most C h possible k since |k|≤Lh+1. The function y(i+h)−y(i) increases with derivative at least μh/N. Two occurrences of the same displacement therefore start at most 4ηN/(μh) columns apart. Summing gives

    K ≤ 1 + N/H + C H(H+1)/2 + 4C η N H/μ.

Choosing H near min(N^(1/3),η^(−1/2)), omitting the second term for η=0, yields K/N = O(N^(−1/3)+√η). The exponent here is an upper bound. No optimality is asserted.

## From a narrow mass distribution to an information bound

Suppose the outer system is measured in its N-point Fourier basis, and the inner system alone is used to guess the outcome. For a normalized pure state supported on K pairs in the strip, each outer outcome has probability 1/N because the occupied inner indices are distinct. Its conditional inner vector lies in a subspace of dimension at most K. Summing the traces of the guessing effects on this subspace bounds success by K/N. This holds for arbitrary amplitudes, hence also for mixtures. In the examples with equal amplitudes and distinct outer indices the bound is attained by the scaled conditional projectors.

For arbitrary input let σ be the RMS deviation of exterior mass from the target. The exact mass difference is (F−f(E))(a(E)−F/R+z)/2. Hence outside the strip the squared norm fraction is at most σ²/(cηw)² for a uniform c>0. For any fixed guessing measurement its joint success effect lies between zero and identity. Apply its square root to the in-strip and out-of-strip components and use the triangle inequality. Thus

    P_success ≤ 2K/N + 2[σ/(cηw)]².

The same bound holds by mixing. In particular σ/w→0 forces success to vanish, with bound O(N^(−1/3)+(σ/w)^(2/5)) by taking η=(σ/w)^(4/5) for small nonzero ratios. For σ=0 use the exact strip directly. This is a single-copy, inner-only decoding bound. It says nothing against a joint measurement or a clock with fewer labels.

## Two controls

**Alter one spectrum.** Choose a fixed small interval of outer loads equally spaced in the range of f. Set each inner energy to its exact inverse under f. The equal superposition of paired levels has exactly one exterior mass and all N conditional Fourier states are orthogonal. The inner energy spacing now varies. These vectors need not be rigid time translations under the bare inner energy. Perfect conditional discrimination is also distinct from implementing the requisite measurements under a local energy constraint.

**Shrink the bandwidth.** Take N=2m+1, inner offsets i d and opposite outer offsets −i k d for |i|≤m, k=−f′(E)>0. Their equal superposition gives perfect Fourier discrimination at preparation. It need not be an eigenstate. Put δ=f(E+i d)−f(E)+k i d. Strict curvature gives δ comparable to (i d)² on a fixed compact neighbourhood. The exact mass shift is −zδ−δ²/(2R). Over a full outer period 2π/(kd) the maximum unwrapped phase drift relative to the centre is therefore comparable to m²d. It vanishes precisely for d=o(m⁻²) in this construction. At d proportional to m⁻³ the nominal cycle grows cubically, and even the interval between Fourier labels grows quadratically. Uniformly small phase drift implies norm closeness to the prepared state up to a common phase throughout the period. For known external evolution the conditional vectors remain orthogonal even with larger drift, since they share one diagonal unitary. The stability statement concerns a fixed decoding basis.

## Checks and scope

[Lean](ClockCapacity.lean) checks six scalar steps for repeated displacements, counting, leakage and phase scaling. The full counting and measurement proofs are handwritten. [Code](clock_capacity.py) uses r=1, R=2, E=F=0.4, d=0.1/m for the strip and η=0.1/√m, with direct grid and Fourier checks at small sizes. Results include 27 pairs out of 2,049 possible inner indices at the largest size. The tolerance shrinks along this sequence. The last three columns use d=0.1/m^p for p=1,2,3, and report maximum unwrapped phase in radians. The model assumes the shell binding law, calibrated ladders and a prepared state. No physical selection mechanism for the curved spectrum is established.
