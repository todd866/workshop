# A fixed mean hides slow phase information in a joint clock reading

The reference filter computed the **first moment** of a joint measurement. Its spectral projections need not be the effective measurement. For the same narrow reference we obtain both a sharp-record counting theorem and a signal invisible in the mean.

Keep the free construction and a reference supported in [0,B] with 0<B<π/4. The lower endpoint matters for final states, even though only the width mattered for the first moment. Write Jψ=ψ⊗g and L for the direct integral of the compressed clock matrices. The probability effect of a set U is J†1_U(L)J. On the finite occupation core,

    J†LJ=D,   J†L²J−D² = J†L(1−JJ†)LJ ≥ 0

as forms. Here D is the diagonal cost from [Clock Window](CLOCK_WINDOW.md). The first moment commutes with the chosen H and cannot by itself track its evolution.

## What can be recorded without noise?

Count the maximum number of orthogonal finite-core inputs each having a deterministic outcome at most W. Its logarithm is Θ(W^(6/7)).

* Upper bound. A deterministic outcome λ implies LJψ=λJψ, hence Dψ=λψ. Apply the previous D count.
* Lower bound. Take zero or one quantum in the **first radial mode only** of each real angular channel. Every off-diagonal clock transition either annihilates the state or raises energy by more than B. Two quanta cannot be removed in a single channel, and transitions between angular channels vanish in the sphere integral. Thus every occupied fibre sends that basis state exactly to its diagonal multiple. Among angular degrees through J there are Θ(J²) binary choices of site, each with cost O(J^(1/3)). All subsets fit W when J is a sufficiently small multiple of W^(3/7).

This counts orthogonal preparations, not distinct numerical readings. Degenerate records need not distinguish the preparations. The argument does not determine the rank of a general acceptance effect.

## A phase that the second moment detects

Use two different real angular channels. In each keep a lower and upper radial mode. Write 0 for the configuration with one quantum in each lower mode, A for raising only the first, B' for raising only the second. Denote the positive energy increments by a,b. Set the phases of A,B' so the matrix elements from 0 are x,y≥0. Take the reference wavefunction constant on [0,B] and normalised. In the input (A+exp(iφ) B')/√2 the mean is (d_A+d_B')/2 for all φ.

A single application of L changes only one channel. The only common intermediates for A,B' are the two lower modes together or the two upper modes together. The upper intermediate is forbidden because min(a,b)>B. The lower one is accessible throughout the overlap, of normalised length r=max(0,1−|a−b|/B). Therefore

    Var(φ) = [Var(A)+Var(B')]/2 + (d_A−d_B')²/4 + r x y cos φ.

The individual variances include any other allowed downward transitions. No sequential measurement is needed. This is the second moment of the original outcome distribution. Evolution of the system relative to the reference changes φ at signed frequency ±(a−b). A common translation of system and reference leaves the joint statistics unchanged.

For first and second radial modes only, when no other state of the same channel parities fits the total energy, the common matrix in order 0,A,B' is

    [d₀  x   y ]
    [x   d_A 0 ]
    [y   0   d_B'].

In two identical copies of the same angular degree x=y and d_A=d_B'. The minus state is an exact eigenvector. If x≠0 the plus state has zero projection onto that eigenspace and the two ideal distributions are disjoint. This special case stores a relative sign with zero beat frequency. For different degrees there can be a genuine beat. The [numerical check](clock_beat.py) includes both the three-dimensional block and the smaller block where only the lower-energy branch fits. At degrees 2 and 3 and width 0.5 the total variation distance between opposite phases is about 0.759, with identical means. At width 0.01 there is no overlap for that pair. The check bounds the next state by comparing the third roots, double raise, and cheapest additional pair. It assumes ideal spectral resolution.

## No positive minimum beat in the model

Use two distinct real quadrupole channels. Choose radial indices n,n+1 in the first and n+1,n+2 in the second. Then

    |a−b| = |k_{n+2}−2k_{n+1}+k_n|/4 ~ 3/(2π n³).

Indeed with z=(n+1)π, the root equation tan k=3k/(3−k²) gives k=z−3/z−9/z³+O(z⁻⁵) by the analytic implicit function theorem in 1/z (the shift is odd). Thus for every fixed B>0 eventually the overlap approaches one and the beat remains nonzero.

The adjacent couplings also survive. With k,l adjacent, the number coefficient is ∫v(1−v) conjugate(D_k)D_l dv/8 using the derivative profiles. On [1/k,1] the explicit quadrupole expansion gives

    D_k = √(2k)[−exp(2ikv)/v + O(1/(k v²))].

The integrated error from both factors is O(k). The omitted interval contributes O(k) by scaling and boundedness of d near zero. Since l−k stays bounded, the integral of (1−v)exp(2i(l−k)v)/v on the retained interval is log k + O(1). The coefficient is therefore k log k /4 + O(k). Rephasing the two inputs makes their interference positive at φ=0. In particular the second moment distinguishes some phases for arbitrarily narrow positive B, at increasing excitation energy. No uniform signal-to-noise or finite-sample advantage follows.

## Checks and scope

[Lean](ClockBeat.lean) checks five finite-block identities including the dark eigenvector and bright orthogonality. The fibre reduction, counting and large-index estimates are handwritten. Output includes the phase distributions' summary statistics and tests through radial index 128. The scaled adjacent coupling converges only logarithmically and is still about 0.58 of its leading term there. This is a model of relational readout with a supplied Hamiltonian, without a derived direction of time.
