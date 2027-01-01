# Opposite volume currents hidden in a collective phase

[Lean](ClockTag.lean) · [Exact example](clock_tag.py) · Output · [Quadratic constraint](CLOCK_SHEETS.md)

[At small volume](CLOCK_DILATION.md), a different, phase-sensitive readout gives many copies of a common branch sign without an exact resonance.

A real standing solution can carry zero total current through every volume surface while two outcomes of a joint phase measurement carry opposite signed currents. For any finite population of at least three species we can arrange that **every proper subset gives zero current for every readout invariant under the initial free evolution**. A collective readout with that same invariance separates the two signs.

The restriction on the readout matters. A local reference for the absolute oscillator phase removes the obstruction. The sign also depends on which phase label is called positive. This is a way for a direction to be relative to a collective configuration. It supplies no preferred arrow for the whole.

## 1. What is split?

Use the [two-direction constraint](CLOCK_SHEETS.md#1-a-second-order-constraint), including its finite torus, field labels, reference volume, operator ordering and fixed reference oscillator basis. Keep the real solution F with F(0)=Ω the product ground state and F′(0)=0. Let x denote log volume relative to the reference, and A the initial squared-frequency operator. For a bounded positive effect Q with Q≤I define its signed current at a volume by

    j_Q(x) = −2 Im ⟨F(x), Q F′(x)⟩.

Orthogonal projections give the current carried by the projected amplitudes. The expression is linear in the effect. The total j_I is zero identically. Unlike that total, an individual term can change by exchange with the other terms. With M=A+h(x)B the field equation gives

    j_Q′ = 2 Im ⟨F,Q M F⟩.

An effect commuting with every M and preserving the relevant domain would have constant zero current. Here we require only that Q commute with the free rotations exp(−itA) for all real t. This means that a common shift of the **initial** phase convention has no effect on the label. It imposes no invariance under subsequent evolution.

A signed flux is not a probability. In particular we never divide by j_I. An interpretation as decohered histories, or as durable clocks with memories of their own, needs additional physics.

## 2. A resonance that nobody can see alone

Choose m≥2 positive, integer-linearly independent frequencies ν₁,…,νₘ. Add one species with ν★=Σνᵢ. The elementary example is 1, √2, 1+√2. Another family uses νᵢ=log pᵢ for distinct primes. Exponentiating an integer relation and using unique factorisation proves independence, while the last frequency is the logarithm of their product. The proof needs independence and one deliberate relation. It requires no special law selecting primes.

For two occupation configurations write zᵢ and k for their integer differences on the base species and on ★. Equality of initial energies gives

    Σ zᵢ νᵢ + k ν★ = Σ (zᵢ+k) νᵢ = 0.

Thus zᵢ=−k for every i. If a single species is left unchanged, every difference is zero. Each proper subsystem has simple number spectrum. A readout supported there and commuting with the full free rotations is diagonal in that subsystem’s number basis. Self-adjointness makes those diagonal entries real. Both F and F′ have real coordinates, so every such current vanishes. This remains true with arbitrary spectator excitations, or after tracing spectators out of the current operator.

By contrast, the following reference states have equal A eigenvalues.

* U has two quanta on ★ and zero on all the base fields.
* V has two quanta on each base field and zero on ★.

Project on (U+iV)/√2 and (U−iV)/√2. Both projectors commute with the reference energy. For f=⟨U,F⟩ and g=⟨V,F⟩ the two currents are

    j₊ = f g′ − g f′,       j₋ = −j₊.

The remaining projector gives zero. Complex conjugation interchanges the two effects and fixes F. They are deliberately sensitive to phase orientation inside a degenerate energy space. If the effect must also be invariant under complex conjugation then this distinction disappears. These are joint effects. A protocol built from relative-phase references, feedback or multiple interventions would need to satisfy the same effect restrictions for the impossibility result to apply.

## 3. Where the current comes from

Put dᵢ=√2 α²νᵢ as in the [coefficient calculation](CLOCK_SHEETS.md#3-a-test-on-any-pair). The lowest-order amplitude for a set of k distinct pair excitations, each on one species, is

    (−1)ᵏ cₖ (∏ dᵢ) x^(3k),          c₀=1,      cₖ=cₖ₋₁/[3(3k−1)].

Each of the k last raises is possible. Its coefficient enters with a minus sign and a factor x before two integrations. This gives 3k(3k−1)cₖ=k cₖ₋₁. No lower order can reach that occupation. The convergent series justifies differentiation.

Here f=a x³+O(x⁴), g=b x^(3m)+O(x^(3m+1)), with a=−d★/6 and b=(−1)ᵐ cₘ ∏ᵢ dᵢ. Thus

    j₊(x) = 3(m−1) a b x^(3m+2) + O(x^(3m+3)).

The leading coefficient is nonzero for m≥2. At higher orders in the population the effect becomes increasingly suppressed near the reference surface. For even m the leading signal survives symmetric volume averaging. For odd m its leading term cancels under that average. This last qualification concerns averaging, not the nonzero flux on nearby individual surfaces.

In the three-field example α=1 and the leading term is

    −d₁ d₂ d★ x⁸/180 = −(1+√2)x⁸/45.

## 4. A finite check in the infinite number basis

[The script](clock_tag.py) evaluates the mean of j₊ over −0.01≤x≤0.01 in the three-field example. The degree-24 state polynomial gives approximately −5.961 × 10⁻¹⁹. The integrated polynomial lies strictly between −7 × 10⁻¹⁹ and −5 × 10⁻¹⁹ by arithmetic in the rationals extended by √2. The mean of the full current is strictly negative.

To control the error, use the same Taylor recursion as [the finite-window calculation](CLOCK_SHEETS.md#5-a-finite-interval-without-a-level-cutoff). On total occupation ≤2k we have ‖A‖≤10(k+1) because Σνᵢ<5 and max νᵢ<2.5. The ladder estimate gives ‖S‖≤20(k+1) and ‖B‖≤30(k+1). Since h(1/5)<1 and 40≤2×5², induction gives coefficient norm ≤5ᵏ. Write z=1/20. For the degree-24 truncation the state and derivative errors are bounded respectively by

    z²⁵/(1−z) < 10⁻³¹,       5×25 z²⁴/(1−z)² < 10⁻²⁷.

The polynomial state has norm ≤2, and the full derivative norm is ≤5/(1−z)²<6. Consequently the pointwise current error is below 10⁻²⁶ and so is its average. This controls magnitude in the chosen normalisation. It makes no assertion about instrument sensitivity.

## 5. What selects the sign?

The reference frequencies were tuned. When ν★ is detuned, the displayed projectors cease to commute with the reference energy. If the new list is integer-linearly independent, every invariant effect on the whole system is diagonal and the splitting is inaccessible under this restriction. It is the symmetry requirement that has changed discontinuously. The underlying amplitudes vary continuously with the frequencies locally, by the series bound uniform on compact positive parameter ranges.

The example distinguishes zero total current, correlations with a phase orientation and an actual global arrow. A single operator law creates the second from product vacuum data with the first preserved. To explain a lasting arrow one must still account for the complementary current and show how a record can be stabilised.

[ClockTag.lean](ClockTag.lean) checks 19 scalar and finite-family results, including uniqueness of the integer relation conditional on independence, the diagonal-entry obstruction, the projection identity, recurrence arithmetic, nonvanishing of the leading coefficient, and truncation inequalities. The operator interpretation, analytic series and choice of collective effects are supplied in this note. The exact script tests 9,261 bounded shifts as a separate check. The proof of simplicity itself has no occupation bound.
