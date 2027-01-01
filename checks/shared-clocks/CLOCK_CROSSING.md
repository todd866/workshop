# Reading a hidden correlation with a static three-path device

The energy phase test called for three separately timed evolutions. Here the same binary response follows from one static scattering law. The apparatus encodes the phase interval in its geometry. The result is conditional on a designed coupling to the full energy operator.

## Crossing and return

Use units c = ℏ = 1. Let H ≥ 0 be the internal Hamiltonian. Give each arm j = 0,1,2 a line coordinate s, momentum P = −i∂s and common free generator K₀ = |P| + H/γ with γ > 0. Choose a nonnegative compact profile f with integral γT. Define

    F(s) = ∫_{−∞}^s f(u) du / γ
    Uⱼ(s) = exp(i j F(s) H)
    Kⱼ = Uⱼ K₀ Uⱼ†.

Unitary conjugation on the transported domain gives a positive self-adjoint generator. H is conserved. On the dressed positive-momentum branch the differential expression is P + (1−j f)H/γ. This expression alone would be unbounded below on the full line.

For an incoming positive-momentum packet ψ, the exact solution is Uⱼ(s) exp(−itH/γ) ψ(s−t). Its norm difference from the free incoming packet tends to zero as t tends to −∞. In the translated coordinate y = s−t the multiplier tends pointwise to the identity and the squared error is bounded by 4‖ψ(y)‖². At +∞ the same argument gives outgoing multiplier exp(i j T H). No monochromatic clock or compactly localized positive-momentum packet is needed.

With a common coherent input and projection onto the same uniform arm state at exit, the amplitude is (1 + exp(iTH) + exp(2iTH))/3 relative to free flight. Its squared modulus is the previous effect. A common phase drops out. The endpoint bases matter because a single arm's dressing can be removed by a change of basis. The path count has no interpretation as spatial dimension.

## Which geometry works?

Prescribe static guides with line element −N²dt² + dℓ² and fixed local speed 0 < v < 1, γ = (1−v²)^(−1/2). Along a traversal ds = dt = dℓ/(Nv), so

    dτ = (N/γ) ds = dℓ/(vγ).

At equal proper lengths and equal local speeds, varying lapse alone creates no internal proper-duration difference. For a constructive alternative take L = 6γT, f(s) = sin²(πs/L)/3 on [0,L], zero elsewhere. Set Nⱼ = 1−j f and dℓⱼ = v Nⱼ ds. Each lapse stays at least 1/3. All three arrival intervals are L, while proper durations are 6T, 5T and 4T. The relative phase survives equal arrival. The profile and the differing lengths are supplied together.

This is a kinematic match to the transport equation. We supply the guides, common reference, parameter t and splitter phases. The absolute momentum extension is spatially nonlocal. We have no local implementation coupling an entire free field to a moving device, no backreaction calculation and no derivation of time or of a three-dimensional memory.

## Calibration

After removing a common delay, let the two remaining delay errors have magnitude ≤ ε. At energy h the response is

    B(a,b) = (3 + 2(cos a + cos b + cos(b−a)))/9.

Changing a,b by u,v changes B by at most 2(|u|+|v|+|v−u|)/9 ≤ 8hε/9 for u,v equal to h times the delay errors. Averaging needs only the first energy moment. Both specified preparations have mean 7.5Ω. At εΩ ≤ 0.01 each probability shifts by at most 1/15. With one-percent packet spread the hit gap remains greater than 0.364. This comparison uses the two preparations or the same mean-energy cap for a separable competitor. Arbitrary flag populations need their own calibration bound.

[Lean](ClockCrossing.lean) checks cancellation, integrated delay algebra, response stability and the final margin. [Symbolic checks](clock_crossing.py) cover the profile integrals, stationary transport and three residues (output). Scattering and the interpretation of the guides are analytical arguments.
