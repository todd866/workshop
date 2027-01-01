# Why the entanglement boundary is a circle

In Shell Write, two distinct coherences meet at a common entry after the partial transpose. After a permutation of basis states the relevant matrix, up to positive normalization, is

    1  x  y
    x  1  0
    y  0  1

The central state couples to the combination (x,y). The perpendicular combination (−y,x) drops out. The two remaining eigenvalues are 1±√(x²+y²). The circle appears because the magnitude of that coupling is a Euclidean length. The test uses coherence magnitudes, so its physical domain is the unit square. Both (0.6,0.8) and (0.8,0.6) sit exactly on the boundary. They can represent different relationships.

## Arbitrarily many surviving relationships

Take two systems each with levels 0,…,n. Begin with unit diagonal and allow only the entries |j,0⟩⟨0,j| and their conjugates for j>0. Normalize the whole matrix by (n+1)². Local phase choices make these entries wⱼ in [0,1]. Positivity before partial transpose follows from disjoint two-by-two blocks. The old two-edge example is this family after relabelling the central level of each clock as 0 and matching the outer levels.

After transposing the second system all links meet at |0,0⟩. For real test amplitudes t there and zⱼ on |j,j⟩ the quadratic form becomes

    (1−Σ wⱼ²)t² + Σ (zⱼ+t wⱼ)².

When Σ wⱼ²>1 choose t=1, zⱼ=−wⱼ. This certifies entanglement by the [partial-transpose test](https://arxiv.org/abs/quant-ph/9604005). Conversely for each j average the unnormalized product projector of

    (wⱼ z |0⟩ + |j⟩) ⊗ (z |0⟩ + |j⟩)

over the four fourth roots of unity z. The average contributes the required link, with diagonal weights wⱼ², wⱼ², 1, 1 at 00, 0j, j0, jj. Summing leaves a nonnegative diagonal remainder precisely when Σ wⱼ²≤1. Thus the full family has an exact separability criterion. The negativity is max(0,√(Σ wⱼ²)−1)/(n+1)².

For equal strength w the threshold is 1/√n. More independent links let each be weaker, while the total negativity at fixed w can decrease because normalization changes with n. Repeating the same link does not provide new orthogonal directions. Closing a triangle also changes the criterion because a phase around the loop survives. This geometry is in the space of correlations. It does not count spatial dimensions or imply a physical rotation.

## Preparing this family

Use the energy-conserving switches of Shell Write. Start with two independent uniform superpositions. Shift a blank register of size 2n+1 forward by i then by j so it retains s=i+j. Choose free energies i² and j³. During activation at label s choose i s and j s². Use sharp input stores sufficiently high to cover all shifts, with fresh stores for the return. The two entry work records are

    D_A=−ij,     D_B=−ij(i+2j).

If ij≠0, the three labels s,D_A,D_B recover i and j, since D_B/D_A−s=j. If ij=0 and s>0 the surviving pair is exactly (s,0),(0,s). Thus the partial trace gives unit-strength links in local free frames. Independent random local phases on the first clock's excited levels with means wⱼ realize the whole family. No energy probabilities change in that final dephasing step. These spectra are an engineered example.

## Does gravity perform this comparison?

A transparent shell crossing at fixed radius r can write a sum into one output mass. Choose q>1, 0<F<1, B>0, with (B/F)q²ⁿ<r/2. Prepare outgoing energy aᵢ=r(1−Fq⁻ⁱ)/2 and ingoing energy bⱼ=Bqʲ. Then

    u = bⱼ/(1−2aᵢ/r) = (B/F) qⁱ⁺ʲ,
    v = aᵢ+bⱼ−u = aᵢ(1−2u/r).

At fixed u the other output v is strictly increasing in aᵢ. In particular it distinguishes (j,0) from (0,j). A quantum model that leaves perfectly distinguishable complementary records of these energies loses every desired link when the records are ignored. Classical GR supplies the map but does not specify quantum packet overlaps. Changing the crossing radius can hide the difference from both energies while leaving a timing difference.

[Lean](ClockCircle.lean) checks the quadratic form, equal-strength scaling, work identities, tag separation and companion-energy formula and ordering. The product decomposition and circuit interpretation are written arguments. [Checks](shell_crossing.py) enumerate all tags and compare the separate shell model for n=1,…,32.

[Comparing populations](CLOCK_GEOMETRY.md) gives a conditional optimum of three links for independent two-state markers. Other preparations select two or four. The same three-link score permits different spatial responses.
