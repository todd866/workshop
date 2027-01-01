# When a redshifted clock becomes a poor partner for sharing information

[Direct exchange](CLOCK_PAIRING.md) · Gravitational setting · [Lean](ClockRelay.lean) · [Independent checks](clock_relay.py) · Results

The direct-exchange model held the interaction fixed as one clock slowed. Here each clock couples to a common relay through its own proper time. We can now separate three questions.

1. **Which connections lower the free energy?** The relay energy alone can reverse the answer at the same frequency ratio.
2. **How much information do the connected clocks actually share?** For slow/fast lapse ratio p tending to zero, their mutual information is of order p² in both examples.
3. **Which correlations can a network use without an external phase reference?** The relevant quantity is the number of ordered pairs of links that can be compared within the same group. At fixed discrimination error this number must grow as p⁻⁴, even when the groups have different sizes.

The third result gives a role to collective organisation. Pooling n independent weak links allows n(n−1) ordered comparisons. Restricting them to separate groups of two links allows only n. The first architecture needs order p⁻² links, the second order p⁻⁴. Neither requires knowing the absolute phase. This counts prepared links, with no assumption that implementing the collective measurement is cheap.

## A finite model with local couplings

Use dimensionless energies in one reference frame, inverse temperature one, and natural logarithms. Let the faster station have lapse 1 and the slower lapse p in (0,1). Two stations with lapse factors r,s connect through their own two-level relay. Each station has the same proper gap Ω. For site i put nᵢ=|1⟩⟨1| and let Xᵢⱼ exchange one excitation between i and j, with matrix element one in either direction. Order the sites left, relay, right. The grand Hamiltonian is

    H(r,s) = (Ωr−μ)n₁ + D n₂ + (Ωs−μ)n₃ − g(r X₁₂ + s X₂₃).

Here D is the relay excitation energy relative to μ in the reference frame. We take μ=Ω, g>0, D≥0. The reservoir exchanges excitation number. H preserves the total number. The ensemble over all number sectors is an explicit preparation assumption. We include the relay in the partition sum W(r,s)=Tr exp(−H(r,s)).

The local proper-time element multiplies the local free and interaction terms when writing the action in a common time coordinate. An example of that change of parameter appears in [Martín-Martínez and Menicucci, Eq. 45](https://arxiv.org/pdf/1408.3420#page=16). We choose constant local matrix elements to one shared relay. A field's mode functions, travel times, line losses, counter-rotating terms and support costs could change this model. The spins can represent the logical levels in [Clock pairing](CLOCK_PAIRING.md). Here the proposed direct exchange between them has been replaced by two nearest-neighbour exchanges. No elimination of the relay or compensating energy shifts are used.

## Pairing can remain favourable as the connection vanishes

For two clocks of each type compare the ratio

    R(p) = W(1,p)² / [W(1,1) W(p,p)].

This compares two specified wirings, each with exactly two relays. It is also the local replacement ratio inside any larger matching at fixed reservoir settings. For four labelled clocks the two mixed wirings together have probability 2R/(1+2R) under equal baseline prices. Uniform random pairing gives 2/3. A preference below the random baseline need not reduce that probability below 1/2.

Use p=0 only as a limit of the algebra. A slow endpoint then factors out with weight U=1+exp μ. Put d=D/2, C=2 exp(−d), F(d,y)=cosh d+cosh √(d²+y²).

    W(1,0) = U C F(d,g)
    W(1,1) = 2 C F(d,√2 g)
    W(0,0) = U² C cosh d.

For a single fast endpoint the one-excitation block has eigenvalues d±√(d²+g²), and the empty and full energies are 0,D. For two fast endpoints the symmetric combination couples with strength √2 g, while the antisymmetric combination decouples. The two-excitation sector gives the same two coupled levels and a decoupled level at D. Adding the empty and fully occupied states gives the factor 2 above. Thus

    R(0) = F(d,g)² / [2 cosh d F(d,√2 g)].

The limiting ratio can differ from one even though **the slow endpoints are completely disconnected**. In the mixed wiring, each fast clock has a relay to itself. In the other wiring two fast clocks share a relay, leaving the other unused. This difference survives cancellation of the slow-clock partition factors.

### Control at strictly positive lapse

For a Gibbs state ρ with a link present and σ with that link cut at unchanged gaps, write V=H−H_cut and b=‖V‖. The cut state has zero mean V by excitation symmetry. Use quantum relative entropy in nats and let d₁=D(ρ‖σ), e=D(σ‖ρ), t=‖ρ−σ‖₁. Direct substitution of the Gibbs logarithms gives

    e = log(W/W_cut),
    d₁+e = Tr[(σ−ρ)V] ≤ bt.

[Quantum Pinsker's inequality](https://arxiv.org/pdf/1010.1750#page=2) bounds both divergences below by t²/2 in nats. Consequently each lies between 0 and bt−t²/2 ≤ b²/2. This bound is independent of the size of the other system.

Cut only the slow endpoint on each mixed edge, at cost b=gp. On a slow-slow edge cut both interactions, with b=√2 gp from the two three-site excitation blocks. The uncoupled slow factors cancel for every p. The two mixed log corrections and the one slow-slow correction have opposite signs in the log ratio, so

    |log R(p) − log R(0)| ≤ g²p².

At g=4 the two limiting ratios satisfy R(0)>2 for D=0 and R(0)<0.93 for D=16. The difference in sign relative to one survives **every** 0<p≤1/20. The Lean file verifies these inequalities from the closed form and correction bounds. The table comes from independent exponentiation of the full eight-state matrices with Ω=μ=10.

| Slow/fast ratio p | R(p), D=0 | R(p), D=16 | I(fast : slow), D=0, nats |
|---:|---:|---:|---:|
| 0.05 | 2.776806 | 0.905880 | 9.56 × 10⁻⁴ |
| 0.01 | 2.779949 | 0.905996 | 3.98 × 10⁻⁵ |
| 0.001 | 2.780069 | 0.906000 | 3.98 × 10⁻⁷ |

The earlier 36.19% threshold depended on a different Hamiltonian. Pairing weights alone cannot identify a shared clock.

## What reaches the endpoints?

Consider a mixed edge. Trace out the relay. By number conservation, the only possible off-diagonal entries of the endpoint state ρ_FS connect 01 and 10. Write u,v for the two populations, z for the real coherence, and w=z². The marginals are diagonal. The observable X_FS has norm one, expectation 2z and zero expectation in the product of the endpoint marginals.

Cutting the slow link separates S from the remaining fast clock and relay. Thus d₁ above is at least I(S : fast, relay), by the relative entropy decomposition against a product. Discarding the relay can only reduce this mutual information. Applying Pinsker at the endpoints gives

    2z² ≤ I(F:S) ≤ (gp)²/2.

There is a strictly positive lower coefficient. In the occupation basis D I−H is entrywise nonnegative. In the one-excitation sector, two successive exchanges take 100 to 001 with product g²p. The quadratic term alone in the exponential series gives

    2z ≥ exp(−D) g²p / W(1,p) ≥ c p,
    c = g² exp(−D−Ω−2g)/8 > 0.

The second inequality uses H≥−(Ω+2g)I for Ω≥0. Every other contribution to this entry, including the other relay occupation in the partial trace, is nonnegative. Also u,v≥exp(−D−Ω−2g)/8 by the identity term. These conservative constants establish scaling. They can be very loose.

For independent mixed edges with known wiring, the mutual information between the fast and slow populations is additive. Retaining a fixed positive amount therefore takes order p⁻² mixed edges. This statement concerns the prepared state. Access to its phase under restrictions on joint measurements is the next question.

## The size of a collective comparison

Release the endpoints by removing the interaction suddenly and retaining the state. We compare two hypotheses on independent, identically prepared copies of the endpoint pair.

* The alternative is ρ_FS with the same coherence phase across copies in a group.
* The null is σ_FS, its diagonal in the occupation basis. This retains the full joint distribution of occupations, including classical correlations.

Allow arbitrary effects commuting with the sum of the free endpoint energies **within each group independently**. There is no absolute phase reference. This use of an invariant observable algebra is related to the [reference-frame and superselection literature](https://arxiv.org/abs/quant-ph/0610030). It models unknown independent group phases, or a constraint on available operations. The theory supplies the partition into groups. It also supplies equal, nonzero fast-slow gap differences within a group. We do not assume physical erasure when restricting the algebra.

For group sizes mᵢ define the count of ordered comparisons

    P = Σᵢ mᵢ(mᵢ−1).

With equal priors and target error at most 1/3 the following bounds hold.

    Necessary      P w² ≥ 2uv/9.
    Sufficient     P w² ≥ 256.

Since u,v are uniformly bounded below, c p ≤ 2z ≤ gp and w=z², these give matching powers of p. In particular P ≥ 32uv/(9g⁴p⁴) is necessary and P ≥ 4096/(c⁴p⁴) suffices. The constants describe different bounds, with a large gap between them.

| Allowed comparisons on n copies | P | Number n required as p tends to zero |
|---|---:|---:|
| Separate single copies | 0 | Impossible |
| Separate groups of two copies | n for even n | Θ(p⁻⁴) |
| Groups of size m≥2 dividing n | n(m−1) | n(m−1) of order p⁻⁴ at threshold |
| All copies together | n(n−1) | Θ(p⁻²) |

The comparison counts concern a joint measurement on the copies, without treating the overlapping pairs as independent samples.

### Why fewer comparisons cannot suffice

In a group of size m restrict to the invariant algebra by keeping only the entries of ρ_FS to the tensor power m between equal total energies. Call the resulting state τ. The only off-diagonal moves available exchange 10 with 01. Since each move changes the energy by the same nonzero magnitude, surviving entries have k moves in each direction. The two configurations at the ends of such an entry have identical null probability. Thus τ commutes with σ=σ_FS to the tensor power m. Both have full rank at finite temperature.

The following second moment is exact, including k=0.

    Tr(τ² σ⁻¹) = Σ_{k=0}^{⌊m/2⌋} m! / [(m−2k)! (k!)²] · (w²/(uv))ᵏ.

To see this, sum |τᵢⱼ|²/σᵢᵢ over ordered entries. Choose the sites of the two kinds of move. Each balanced pair contributes z⁴/(uv). Unchanged sites sum to one. The falling factorial is bounded by [m(m−1)]ᵏ and 1/(k!)² ≤ 1/k!. Hence the sum is at most exp[m(m−1)w²/(uv)]. In the common eigenbasis Jensen's inequality gives D(τ‖σ) ≤ log Tr(τ² σ⁻¹). The divergences add across groups, giving a total at most P w²/(uv).

An equal-prior test of error at most 1/3 needs a difference of at least 1/3 in the event probabilities. Its two input states must have trace norm distance at least 2/3, and so relative entropy at least 2/9. This proves the necessary condition. Even without any measurement restriction, dephasing increases the entropy by D(ρ_FS‖σ_FS) ≤ I(F:S) because it preserves both marginals. The unrestricted test therefore requires at least 4/(9g²p²) copies.

### A comparison that attains the power

Let Xᵢ=|10⟩⟨01| on copy i here, a directed exchange. Within a group set Aₘ=Σ_{i≠j} Xᵢ Xⱼ†. This sum is Hermitian. The two energy changes cancel on every term. Sum Aₘ across the groups to obtain one observable A. Its mean is P w under the alternative and zero under the null.

For a single group the second moment under the alternative is

    E[Aₘ²] = m(m−1) [(m−2)(m−3)w² + (m−2)(u+v)w + uv].

For each ordered first edge, a reversed edge gives uv. A shared site with opposite moves contributes uw or vw. Disjoint edges contribute w². Repeating the same directed move at a site gives zero. This count includes all correlations between overlapping comparisons.

After subtracting the squared mean, use uv≤1/4, u+v≤1 and m−2≤√P for every nonsingleton group. The variances add by independence and are bounded by P(√P w+1/4) under either hypothesis. The spectral measurement of A with a decision threshold P w/2 has each tail probability at most

    4(√P w+1/4)/(P w²).

This is below 1/3 when √P w≥16. No joint measurement of noncommuting individual terms is presumed. The ability to measure the sum, including its needed calibration, is an explicit resource.

## Conditional gravitational interpretation

For a stationary source on the [Kerr rotation axis](https://relativity.wordpress.ncsu.edu/files/2022/09/KerrBlackHole.pdf) outside the outer horizon, use G=c_light=1 and a reference clock at infinity. With spin length a_K and roots r±=M±√(M²−a_K²), the stationary norm gives

    p² = (r−r₊)(r−r₋)/(r²+a_K²).

Putting this relation into the information bound gives a necessary number of independent mixed links for one nat,

    n ≥ 2(r²+a_K²) / [g²(r−r₊)(r−r₋)].

For the discrimination problem with a single comparison group the required n scales as the inverse first power of r−r₊ at fixed subextremal spin and the inverse second power at extremality. Separate groups of two give inverse second and fourth powers, respectively. These are Boyer–Lindquist coordinate statements. The lapse is the comparison of clock rates. The exponents in coordinate radius are not invariant distance laws.

This substitution assumes stationary support, the specified gap and coupling conversion, a reference-temperature convention and a relay whose modal weight stays fixed. It does not place a static clock on a horizon, impose a global thermal state on Kerr, model infall or propagating signals, or assign a rest frame to light. Changing how the interaction scales can change the powers. For instance a port that maintains a fixed reference-frame strength while p shrinks violates the local bounded-coupling assumption. We have no derivation of the spacetime metric, chronology or an astrophysical detector from the network.

## What has been verified

[ClockRelay.lean](ClockRelay.lean) contains 33 theorems. These cover the limiting ratio algebra and sign certificates, scalar consequences of the entropy bounds, positive-lapse preferences, two-step path and interaction polynomial, variance and decision estimates, factorial and exponential bounds on the balanced-flip sum, and Kerr substitutions. The full Gibbs construction, the entropy identities and Pinsker input, identification of the matrix entries with the counting formula and the observable measurement model are analytical arguments. The file does not formalize quantum statistical mechanics or Kerr geometry.

[clock_relay.py](clock_relay.py) exponentiates the full eight-dimensional matrices with 52-digit decimal working precision and directly traces out the relay. It checks 32 positive-lapse cases and four limiting controls. Exact rational enumeration of product-state entries and operator paths checks both moments and the balanced-flip sum for 20 small blocks. It then checks means and variance bounds for 3,120 block assemblies. Sixteen numerical substitutions check the axial formula. The numerical cases provide independent checks of the formulas without certifying the continuum. Output.

Run `lake env lean ClockRelay.lean` in a Mathlib environment and `python3 -B clock_relay.py` with the standard library.

[Unequal clocks on a loop](CLOCK_LOOPS.md) replaces identical copies by separate ports at stations with different rates. It also studies a thermal Hamiltonian in which the individual link signs can fluctuate and only their product is biased.
