# Entanglement from a common gravitational constraint after discarding the endpoint

[Earlier expanding model](CLOCK_ROOT.md) · [Both clock directions](CLOCK_SHEETS.md) · [Direct coupling control](CLOCK_CHARGE.md) · [Lean](ClockRotor.lean) · [Numerical tests](clock_rotor.py) · Output

**Result.** In a reduced expanding flat cosmology with $N\ge2$ distinguishable free massless rotor fields, an initially independent product becomes genuinely $N$-partite entangled after averaging uniformly over log expansion from preparation to any finite positive upper endpoint. In the infinite-window limit the state is fully separable. No direct wedge interaction, prepared collective cat or extra material reference field is required. The averaging prescription and the expanding branch are supplied.

## The common root

Use the homogeneous flat torus, $8\pi G=\hbar=1$, zero cosmological constant, and log scale factor $\alpha$. For compact scalar angles of period $2\pi$ the lapse constraint at physical volume $V$ is
$$
 -p_\alpha^2/(12V)+\sum_i p_i^2/(2V)=0.
$$
Taking the expanding branch before quantising gives $i\partial_\alpha\psi=\sqrt{6\sum_i p_i^2}\,\psi$. The integer momenta commute and are conserved. No truncation approximation is needed because the chosen levels form an invariant subspace. The matter Hamiltonian at fixed geometry is additive. The common square root is generally nonadditive.

Prepare each field independently in the equal positive superposition of momenta 1 and 2, labelling them by bits 0 and 1. A word $x$ of Hamming weight $k$ has generator eigenvalue $E_k=\sqrt{6(N+3k)}$. A second useful version uses momenta 0 and 1 plus one spectator at fixed unit momentum, giving $E_k=\sqrt{6(1+k)}$. The spectator remains in a product. Neither version hits the zero-momentum turning point. Local coherent control of the two levels is assumed. A superselection rule restricting observations to momentum populations would hide the result.

For any common endpoint law $\mu$, the retained density has entries
$$
 \rho_{xy}=2^{-N}K_{|x|,|y|},\qquad
 K_{kl}=\int e^{i(E_l-E_k)\alpha}\,d\mu(\alpha).
$$
This is classical uncertainty in the endpoint, with no further averaging over an initial phase. Uniform log expansion differs from uniform proper time.

## Exact classification for every endpoint law

The state is fully separable if $K$ is Toeplitz (constant along each diagonal), and genuinely multipartite entangled otherwise. Here biseparable means a mixture of products across arbitrary nontrivial bipartitions.

* The support is permutation symmetric. In a biseparable decomposition every pure product component must lie in this support by positivity. Across its cut, any opposite-side pair has product marginals and swap expectation one. Hence their one-site density matrices have trace product one, forcing both to be the same pure state. Varying the pair shows that the whole component is an identical tensor power. Its one-site probability $p$ of level 1 has mixture moments $\mathbb E p=1/2$ and $\mathbb E p^2=1/4$ by the flat diagonal. Thus every component has $p=1/2$ almost surely. Averaging these equatorial products gives Toeplitz $K$.
* Conversely realise the positive matrix as $K_{kl}=\langle v_k,v_l\rangle$ with unit vectors. Toeplitz equality makes $v_i\mapsto v_{i+1}$ for $0\le i<N$ a well-defined isometry between the spans, even with linear dependencies. Extend it to a unitary on the finite joint span. Its spectral weights in $v_0$ express $K_{kl}$ as a convex combination of $e^{i(l-k)\theta}$. Each component is the stated product with local amplitudes $(1,e^{-i\theta})/\sqrt2$.

In particular any affine replacement $E_k=A+Bk$ gives a separable state for every endpoint distribution, even with perfectly shared uncertainty.

## Why no finite uniform window erases everything

For $\alpha$ uniform on $[0,L]$, $L>0$, the first two upper-diagonal entries are $F(x),F(y)$, where $x=L(E_1-E_0)>y=L(E_2-E_1)>0$ and
$$
 F(x)=\sin(x)/x+i(1-\cos x)/x.
$$
If $F(x)=a+ib$, then $x(a^2+b^2)=2b$. Therefore two distinct arguments can agree only at zero output, requiring both arguments to be positive multiples of $2\pi$.

For the free model a rational gap ratio would give
$(p+q)\sqrt{N+3}=q\sqrt N+p\sqrt{N+6}$ for positive integers $p,q$. Squaring forces $\sqrt{N(N+6)}$ rational and therefore integral. Its square differs from $(N+3)^2$ by 9. The positive factor pairs of 9 are $(1,9)$ and $(3,3)$, leaving only $N=2$ for $N\ge2$. That case would make $\sqrt{5/2}=(q+2p)/(p+q)$ rational, impossible. For the spectator version, squaring $(p+q)\sqrt2=q+p\sqrt3$ would make $\sqrt3$ rational. Thus $K_{01}\ne K_{12}$ in both versions for every finite $L>0$.

As $L\to\infty$ every off-diagonal of $K$ vanishes. The resulting $K=I$ is realised by equally mixing $N+1$ equatorial product phases spaced by $2\pi/(N+1)$. The exact finite-window conclusion has no uniform positive margin.

## A small witness and a symmetry tolerance

Keep the unnormalised two-site block obtained by projecting all other bits onto zero. Partially transpose the second bit and restrict to $(|00\rangle-|11\rangle)/\sqrt2$ and $|01\rangle$. The diagonal entries are $0,2^{-N}$ and the off-diagonal has magnitude $2^{-N}|K_{01}-K_{12}|/\sqrt2$. Its determinant is strictly negative. This excludes fully separable states by positivity of partial transpose on product mixtures. The symmetry argument above upgrades this to genuine $N$-partite entanglement. Testing a single pair without a symmetry check would not justify that upgrade.

For a general noisy input in the bit space let $\eta=1-\operatorname{Tr}(\Pi_{\rm sym}\rho)$, and let $-\delta<0$ be the measured smaller eigenvalue of that unnormalised restriction. Every biseparable input satisfies
$$
 \delta\le4\sqrt{\eta}.
$$
Indeed, for each unit product component across a cut choose a permutation moving an opposite-side pair into the tested positions. The projected pair of the permuted component is a product or zero. The permutation changes the vector by at most twice the norm outside the symmetric subspace. For the fixed negative test vector of the original block, the lifted witness has operator norm at most one since partial transpose preserves its unit Hilbert–Schmidt norm and the other factors are rank-one projectors. Its expectation changes by at most twice the vector change. Average the component bounds and apply Cauchy–Schwarz. This sufficient test is conservative and requires a separate estimate of symmetry leakage.

## Scope

Lean verifies the spectator gap obstruction through the no-common-mean theorem, plus scalar minor and error algebra. The free-model irrationality argument, quantum reduction, separability classification and witness proof are analytical. The script checks both spectra, the separable long-window limit for the spectator version, and random products across different cuts. No claim of experimental detection, clock-choice invariance, or spatially local exchange of quantum gravitational degrees of freedom follows. The model removes direct matter interactions while retaining a common dynamical geometry and a choice of relational time.

Switching the gravitational clock shows which entanglement claim depends on conditioning at a common volume.
