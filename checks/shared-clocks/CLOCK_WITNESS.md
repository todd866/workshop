# Two clocks can entangle without knowing the matter state

Use the operator clock constraint with two independent qubits at s < r ≤ R. In units ℏ=1, assume coherent control of each scalar load by the corresponding excitation projector. Write x=exp(−2ε/s), y=exp(−2δ/r) for positive gaps and L=(1−x)(1−y). The Hamiltonian is block diagonal with the four exterior masses H_ab, for bits a,b. This is a physical assumption about coherent branches. An apparatus that reads the bits before applying the loads need not preserve entanglement.

## A test independent of the initial matter state

Prepare |++〉 and any independent matter density operator ρ. Trace matter out after exterior evolution for time t. Test the two qubits against

    |ψ〉 = (i|00〉 + |01〉 + |10〉 + i|11〉)/2.

The rows of its coefficient matrix are orthogonal with squared norm 1/2. Thus every product state has fidelity at most 1/2 by Cauchy, and convexity gives the same bound for every separable state. The initial fidelity saturates it.

With U_ab=exp(−itH_ab), the fidelity is Tr(ρ D†D), where D=[−i(U_00+U_11)+U_01+U_10]/4. The mixed mass difference gives

    G = H_01+H_10−H_00−H_11 = s L V(s)/2.
    F′(0) = Tr(ρ G)/4.

Indeed, each even-odd interference term contributes the odd minus even energy expectation divided by eight. No simultaneous diagonalization is needed. For finite loads in finite dimension the smallest eigenvalue g of G is positive because the propagators are invertible. Since 0 ≤ H ≤ R/2, subtracting RI/4 gives norm at most R/4. The double commutator with the witness projector has norm at most 4(R/4)². Taylor's inequality gives

    F(t) ≥ 1/2 + tg/4 − t²R²/8 > 1/2    for 0 < t < 2g/R².

## Removing the oscillator cutoff in one family

Place the number shell of the previous example at s and no other matter. Put q=2⁻ⁿ. The exact branch energies are

    H_ab(n) = s(1−q xᵃ yᵇ)/2 + (r−s)(1−yᵇ)/2.

Undo the last term with a known local rotation of the outer clock. This operation preserves separability and is independent of n. In sector n the remaining spectral width is at most sq/2. The same bound with R replaced by sq and g by sqL/2 gives

    F_n(t) − 1/2 ≥ tsq(L−tsq)/8 > 0    for 0 < ts < L.

Tracing out the oscillator leaves a convex mixture weighted by its number probabilities, even for coherent initial superpositions. Every normal state therefore gives entanglement throughout the same open interval. The excess has no uniform positive floor. At fixed t the corrected branch unitaries tend to a common phase as n grows, leaving a product state in the limit. In particular the linear signal is proportional to the mean inner clock response, even while the outer response stays bounded away from zero.

The coherent mass rule already contains an effective two-clock interaction. This result cannot establish that an independent gravitational mediator must be quantum. Exterior time is supplied. A local dynamical derivation of the coherent rule remains open.

## Verification

[Lean](ClockWitness.lean) checks the complex product bound, slope arithmetic and the two scalar windows. The constraint, unitary derivatives and trace argument are analytic. [Numerics](clock_witness.py) diagonalise the fidelity effect for 90 noncommuting examples and check a one-probe control. At high n direct subtraction loses precision, so a second calculation uses sine differences for the excess. Results.
