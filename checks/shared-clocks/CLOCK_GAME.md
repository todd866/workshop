# Local agreement selects a curved spectrum

The [capacity comparison](CLOCK_CAPACITY.md) prescribed a curved spectrum to obtain perfect discrimination at one total mass. Here each participant can adjust just one inner level. Pairwise interference rewards select the curve without a target mass or a target spectrum in the update. The rule is adaptive and dissipative. The phase calculation it scores is reversible.

## What pays

Use N distinct basis labels on each shell, inner loads E_i and fixed outer loads F_i in descending uniform steps. Use the static exterior energy

    M_i = R[1−(a(E_i)−F_i/R)²]/2,
    a(E) = √(1−(2E−E²/r)/R).

All loads are on the strict ordinary branch. Prepare equal paired amplitudes as in Static Pair. Test the ability to guess an outer Fourier outcome using the inner system, with a common unknown signed offset from calibration. Assume the offset has density λ exp(−λ|t|)/2. This models uncertainty in a reference, with no need for backwards physical operation. Averaging the relative phase gives K((M_i−M_j)/λ), K(x)=1/(1+x²), by elementary integration.

The optimal success is

    P = Σ_ij K((M_i−M_j)/λ) / N².

Indeed the outer outcomes are uniform. The conditional inner density entries for outcome l are K_ij times the Fourier phase for i−j divided by N. For any guessing effects A_l, positivity and Cauchy–Schwarz give Σ_l |(A_l)_ij| ≤ Σ_l √[(A_l)_ii (A_l)_jj] ≤ 1. This gives the displayed upper bound, attained by the matching Fourier measurement because all K_ij are positive. It assumes full measurement access and a fresh equal preparation. With only two labels the success is (1+K)/2. This gives a local reward that can be evaluated without knowing the global optimum.

## How the levels adapt

Give each participant the sum of its pair successes with symmetric positive edge weights w on a connected graph. Let each follow the gradient of its own payoff in E_i, scaling adaptation by λ². With s_i=∂M_i/∂E_i=(1−E_i/r)(a(E_i)−F_i/R)/a(E_i),

    dE_i/dτ = s_i Σ_j w_ij (M_j−M_i) K_ij².

τ counts adaptation, independently of the test offset. This law assumes adjustable labelled levels, even if two temporarily coincide, symmetric interactions, and no cost for changing energy. A calibration change is a new trial. This is not closed Hamiltonian evolution of the shell matter.

Assume every level can realise the entire initial mass interval strictly inside its accessible branch. Then all s_i are positive and bounded away from zero there. Since dM_i/dτ is the displayed sum times s_i², the maximum mass cannot rise and the minimum cannot fall. This compact interval traps the solution.

The limit is selected by the initial conditions. For any common accessible mass m write E_i(m) for its inverse on branch i. Choose m* solving

    Σ_i ∫ from E_i(0) to E_i(m*) of du/s_i(u) = 0,

where E_i(0) in the lower limit denotes the initial load. The sum is strictly increasing in m*, with opposite weak signs at the initial mass extrema. Replacing the lower limits by the current loads preserves its value by edge antisymmetry.

To see convergence, sum the integrals of (M_i(u)−m*)/s_i(u) from E_i(m*) to the current E_i. This nonnegative quantity has derivative

    −Σ_{i<j} w_ij (M_i−M_j)² K_ij².

Its derivative vanishes only at consensus. On the compact trapped set every limit point must have zero derivative, since otherwise repeated visits to a neighbourhood with uniformly negative derivative and bounded speed would exhaust the integral. The conserved sum then forces every limit point to have mass m*. A nonconstant configuration also cannot be a Nash equilibrium. A maximal mass with a lower neighbour profits from decreasing its load.

At consensus F_i=R[a(E_i)−√(1−2m*/R)]. This strictly decreasing, strictly convex curve has a strictly convex inverse. Thus a uniform outer ladder selects a nonuniform inner spectrum. What is selected is equality of exterior energies. The specific curve comes from the assumed binding law. For additive energy M=E+F the same rule would produce a uniform inner ladder. With both spectra adjustable there is no reason for this rule alone to single out which one bends.

## Who pays for a connection?

Cut the graph into two internally connected groups of fractions p and 1−p. Their separate mass limits may differ. Write x for this difference divided by λ. Connecting them before adaptation yields an eventual success gain

    G = 2p(1−p)[1−K(x)].

This depends on taking the long-run limit with a positive bridge weight. It gives no uniform convergence time for weak links. There is no gain if the two separate limits already agree.

Add a second game. Each member receives P from using the common decoder, separate from its local calibration incentive. One member can sponsor a link at cost c. Let the linked and split designs compete for population share y of the linked design, with per-capita net return as fitness. Under replicator dynamics,

    dy/dτ = y(1−y)(G−c/N).

For G<c<NG sponsoring alone loses, while a cost-sharing linked design invades from any positive share. Equal cost sharing also makes every member better off. This assumes inherited link arrangements and shared use of the decoder. Neither institutions nor their persistence under free riding have been derived. If both groups already reach equal masses, any positive cost selects the split design.

## Verification

[Code](clock_game.py) starts with both spectra uniform on paths of 4 to 64 participants. It integrates the local gradient and independently solves the conserved integral for each component. It checks final masses, curvature and the exact split gain. Results use r=1, R=2, λ=0.025 and illustrative cost 0.5. For N=64, the split success is 0.729839 and the connected limit is one. The private net gain is −0.229839 and the summed gain is 16.790305 in payoff units. Neither is a measured energy or a universal cost.

[Six Lean lemmas](ClockGame.lean) check scalar score, edge, split and incentive relations. Optimal decoding, convergence and the physical model are written arguments. The adaptive law and group selection are hypotheses, not consequences of general relativity.
