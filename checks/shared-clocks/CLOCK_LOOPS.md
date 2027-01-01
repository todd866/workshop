# Thermal loop order with four different clock rates

[Clock relay](CLOCK_RELAY.md) · [Lean](ClockLoops.lean) · [Interval calculation and checks](clock_loops.py) · Output

[Closed evolution of the same square](CLOCK_QUENCH.md) tests whether the 99.76% equilibrium outcome can form from initially random switches. It also bounds the effect of changing the clock rates during the run.

A shared frequency is sufficient for some stationary comparisons. A closed route provides a different way to obtain one. Four stations with four unequal rates can cancel every local phase offset around a square. In an explicit Hamiltonian, local transfers around the square also bias the product of four fluctuating link signs, even though every three signs are jointly uniform.

There are two results here, with different states and resources.

* In **thermal equilibrium** a particle can take a closed route through the network. Every sign is a quantum variable. A joint bias arises in the absence of an explicit four-sign interaction. The square bias is of order p⁶ at fixed finite inverse temperature, when p sets the slow stations' lapse scale.
* In a **comparison of prepared links**, each edge starts with its own known coherence, of order p. Each station can use its ports jointly without knowing the phase of another station. A square carries a contrast of order p⁴. We derive the optimal scaling of the number of edges with a limit on ports per station.

The second calculation does not assume the first prepares the independent links. This distinction matters because biasing a product of quantum signs and reading a supplied set of coherent links are different tasks.

## 1. A loop can cancel an arbitrary local clock offset

Use a bipartite graph of fast and slow stations. Each edge has a separate endpoint spin at each station and its own relay. All ports at one station have the same local transition energy. The four directed differences between sites with frequencies a,b on the fast side and c,d on the slow side satisfy

    (a−c) − (a−d) − (b−c) + (b−d) = 0.

Take lapse factors 1, 3/4, p and p/2 with 0<p≤1/4. For identical proper gaps all four differences are nonzero and distinct. Changing the local frequency of a station changes two terms that cancel. The same identity applies to arbitrary local offsets of the phase origins. One needs stable relations among ports at a station. A mismatch specific to one port can break the cancellation.

Use the [stationary redshift convention](CLOCK_RELAY.md) for the lapse factors. On the Kerr rotation axis each is the prescribed stationary norm relative to infinity. The graph, the available common proper gaps and the effective couplings are inputs. Replacing a field propagator by finite relays omits transport, support costs and back reaction. The result does not derive a metric or place a stationary observer on a horizon.

## 2. Local dynamics can favour a global parity

Let Tᵢⱼ exchange a single excitation between matter spins i and j with matrix element one. At every edge e add a quantum two-level system with Pauli operators Zₑ and Xₑ. Write fₑ, mₑ, sₑ for the fast port, relay and slow port of e, respectively, and αᵥ for the lapse at v. Use positive g,h and Γ, and take

    H = H_diag − Γ Σₑ Xₑ
        − g Σₑ [ α_fast(e) Zₑ T(fₑ,mₑ) + α_slow(e) T(mₑ,sₑ) ]
        − h Σᵥ αᵥ Σ_{i<j at v} T(i,j).

H_diag acts on matter occupations. Use bounded site energies Ωαᵥ−μ on ports and D on relays, in one common energy unit. Lapses on the fast side stay between fixed positive constants and lapses on the slow side are bounded above and below by positive multiples of p. We supply the graph and allow local transfer between every pair of its ports at a station. The signs can change because Xₑ and Zₑ do not commute. The Hamiltonian generates reversible unitary evolution. The equilibrium state exp(−βH)/Tr exp(−βH) at inverse temperature β is a separate assumption. No relaxation time or preparation scheme follows merely from specifying H.

There is direct precedent for matter inducing loop interactions in a lattice gauge model. [Kebrič et al.](https://arxiv.org/abs/2602.13192) study a two-dimensional Z₂ gauge theory with hard-core bosons and no explicit plaquette coupling. [Barbiero et al.](https://arxiv.org/abs/1810.02777) discuss physical implementations of dynamical gauge links. Our question here concerns a relay at each edge, port conservation, heterogeneous redshifts and the powers of p. We do not claim priority for the underlying mechanism or impose a separate Gauss-law projection.

### Parity and the exponent

For a set F of edges let W_F be the product of their Z signs. At fixed finite graph, fixed 0<β<∞ and fixed positive couplings, in the full matter ensemble,

    ⟨W_F⟩ = 0                         if any vertex has odd degree in F,
    ⟨W_F⟩ = Θ(p^(3|F|/2))             if every vertex has even degree in F.

The second statement includes a strictly positive coefficient bound for a nonempty even subgraph. Here is a trace argument.

1. Use the matter occupation basis and the X basis of the sign spins. In this basis Z flips a bit. Shift by a constant b large enough that B=bI−H has nonnegative entries for all the p under consideration. Its row sums have a common finite bound L. The factor exp(−βb) cancels.
2. In Tr(W_F Bˡ), a contributing path returns to the same matter state. Each sign bit flips an odd number of times exactly on F. Hence the fast relay hop on e has parity 1[e∈F]. Return of the relay occupation forces the same parity on the slow relay hop. At each port return of its occupation forces the same parity on its total number of local transfer incidences.
3. Every local station transfer contributes two incidences. Thus the selected degree is even at every vertex. At least |F| slow relay hops and |F|/2 slow station transfers are required. Each carries one factor p. For p≤1 the weight of any path is bounded by p^(3|F|/2) times the product of its coefficients with the explicit factors p removed. Choose L to bound the resulting row sums too. The exponential series bounds the numerator by p^(3|F|/2) times the dimension times exp(βL).
4. Decompose an even subgraph into edge-disjoint simple cycles. Put one particle on each cycle and traverse them successively. Their matter sites are disjoint even when a station is shared. Each traversal uses two relay hops and one local transfer per edge. This gives a positive term at length 3|F| with exactly the required number of slow factors. The trace denominator is between the Hilbert-space dimension and that dimension times exp(βL).

The lower bound uses access to the necessary occupation sectors. For a single simple cycle it works in the one-excitation sector alone. There is no lower bound of this form in a completely empty or full matter sector.

On a simple square, every nonempty proper subset has an odd-degree vertex. The entire joint distribution for simultaneous Z measurements therefore has the form

    Pr(s₁,s₂,s₃,s₄) = [1 + r s₁s₂s₃s₄]/16,       r = ⟨Z₁Z₂Z₃Z₄⟩.

Every triple has all eight outcomes with probability 1/8. The probability of even parity is (1+r)/2. These are statistics of the sign observables. They do not certify multipartite entanglement or a permanent memory.

## 3. How large is the effect?

The concrete square alternates the four lapse factors in the order 1, p, 3/4, p/2. It has twelve matter sites, four sign spins and one matter excitation. We take Ω=μ=2, D=1, g=h=1. The dimension is 192. We vary Γ and β in the same reference energy units.

| p | Γ | β | Product expectation r | Even parity probability |
|---:|---:|---:|---:|---:|
| 1/4 | 1/4 | 1 | 2.62 × 10⁻¹⁴ | ≈50% |
| 1/4 | 1/4 | 2²⁰ | 2.15 × 10⁻⁷ | 50.000011% |
| 1/4 | 2⁻²⁰ | 1 | 2.84 × 10⁻¹⁴ | ≈50% |
| 1/4 | 2⁻²⁰ | 2¹⁵ | 0.589377 | 79.47% |
| 1/4 | 2⁻²⁰ | 2²⁰ | 0.995213 | **99.76%** |
| 1/8 | 2⁻²⁰ | 2²⁰ | 0.534991 | 76.75% |

The strong result is deliberately a cold, weak-switching example. For the same tiny Γ the switch is still dynamical. Its intrinsic energy is only one millionth of the reference hopping scale. At fixed Γ=1/4, cooling alone leaves almost no bias. There is no claim of an accessible operating temperature, efficient mixing or monotonically increasing order on cooling.

### Why a cold limit can be different

In the one-excitation square, the basis splits into eight connected 24-site rings. Starting at a fixed port with one of sixteen transverse bit strings, a complete matter tour flips all four bits. A second tour returns to the initial string. The full sign product exchanges opposite sites on each doubled ring. No different nonempty proper set of sign flips maps a ring to itself.

For Γ=0 and fixed p>0, the two halves of each ring are identical. The shifted nonnegative hopping matrix is irreducible. Its top eigenvector is unique and positive by Perron–Frobenius and is invariant under exchange of the two halves. Thus the low-temperature product expectation tends to one, including for the mixture over rings. At any finite β the expectation is continuous in Γ. More quantitatively the difference from Γ=0 is at most 4βΓ by the symmetrized relative entropy and Pinsker argument of [Clock relay](CLOCK_RELAY.md). One can approach unit parity with Γ strictly positive along β→∞ and βΓ→0. This argument supplies no fixed nonzero Γ limit.

The order of the limits matters. At Γ=0 taking p→0 first gives zero product expectation at every finite β. Cooling first gives one for each p>0. In a closed system with Γ=0 the signs are conserved. The equilibrium limit concerns Gibbs preparation across sectors.

### Interval calculation

The direct path calculation uses integer matrix entries after rescaling. It sums through length 74 and bounds the remaining trace by a geometric majorant with row bound 7. The first contribution to the product trace occurs at length 12. Each of 192 starts gives two tours of weight (27/512)p⁶. Cutting one local exchange removes all such paths.

For colder states the independent calculation uses the eight doubled rings. It encloses exp((2I−H)/16) entrywise by a degree-38 Taylor polynomial with directed integer rounding and remainder at most (7/16)³⁹/[39!(1−7/640)]. Nonnegative entries preserve the enclosure on squaring. A common positive normalization for all blocks and both bounds cancels in the trace ratio. At p=1/4, Γ=2⁻²⁰ and β=2²⁰ the program checks

    0.99521298 < r < 0.99521300.

At β=1 the two calculations are cross-checked at two settings. The numerical enclosure was produced by Python. Its full execution is not a kernel-checked Lean proof.

## 4. How many independent links can reveal a loop?

Here return to the independent prepared endpoint states from [Clock relay](CLOCK_RELAY.md). The input on edge e is diagonal except for a coherence zₑ connecting 10 and 01, with respective populations uₑ and vₑ. Compare the product state ρ against the diagonal control σ that has exactly the same occupation probabilities. All phases are fixed and their cycle sums known for the upper bound. Allow measurements invariant under arbitrary independent common phase rotations of the ports at each vertex. This is an explicit restriction to local phase references, following the framework of [Bartlett, Rudolph and Spekkens](https://arxiv.org/abs/quant-ph/0610030). It implies invariance under the free Hamiltonian for arbitrary station gaps. Additional exact energy resonances can permit more operations if only global energy invariance is required.

Assume a simple bipartite graph, at most d ports per station with d≥2 and at most one edge per pair of stations. Let M count edges. Suppose throughout the family that

    a p ≤ |zₑ| ≤ b p,     uₑ,vₑ ≥ c > 0,

with fixed positive a,b,c. These bounds follow for mixed edges with bounded fast lapses away from zero and slow lapses proportional to p under the same positive path and cut argument as before. For a fixed error target of 1/3 with equal priors, the minimum edge count over these graphs scales as

    M_opt = Θ(max{p⁻⁴, p⁻⁸/d²}).

With d fixed the cost grows as p⁻⁸. At d of order p⁻² one reaches p⁻⁴. The earlier p⁻² cost for one unrestricted group allowed many parallel copies with identical gaps. The one-edge-per-pair restriction rules out that architecture here.

### Lower bound for any invariant measurement

Average ρ over independent station phases to obtain τ. Invariant effects see identical statistics on ρ and τ. An off-diagonal move on one edge transfers a unit of charge between its endpoints. A tensor entry survives only when the selected directed edges have equal incoming and outgoing counts at **every** vertex. Trees have no nonempty selection of this kind. In particular, on a forest τ=σ exactly.

Put yₑ=|zₑ|²/√(uₑvₑ), y=max yₑ and Δ=τ−σ. Work on the support of σ. Schatten Hölder gives

    ‖Δ‖₁² ≤ ‖σ⁻¹ᐟ⁴ Δ σ⁻¹ᐟ⁴‖₂² = Σ_F ∏_{e∈F} yₑ.

The sum is over nonempty balanced directed subsets. The equality follows by orthogonality of the two directed off-diagonal units and the diagonal factor on each edge. After sandwiching, the latter has squared Hilbert–Schmidt norm one. This bound also applies when τ and σ do not commute.

Every balanced subset decomposes into edge-disjoint directed simple cycles. Let S be the sum of products of yₑ over all directed simple cycles counted up to cyclic shift. Expanding the product over optional cycles overcounts the subsets and gives ‖Δ‖₁² ≤ exp(S)−1. Error at most 1/3 requires ‖Δ‖₁≥2/3 and therefore S>1/4.

Let Y be the rectangular matrix of edge weights with zeros for missing edges. Cycles of length 2k contribute at most Tr[(YYᵀ)ᵏ]/k by counting alternating closed walks. Here k≥2 by simplicity. The squared Frobenius norm is at most x=M y². Both the row and column sums are at most d y, so the squared operator norm is at most r=min{x,d²y²}. Hence when r<1,

    S ≤ Σ_{k≥2} x r^(k−1) = x r/(1−r).

Taking the two bounds separately gives M y²≥1/4 and M d² y⁴≥1/8. For the second, if d²y²≥1/2 use the first bound. Otherwise use the series bound. With y≤b²p²/c this proves necessity.

### A station-local readout attains the powers

Choose disjoint complete bipartite blocks with n stations per side, n=min{d,⌈(bp)⁻²⌉}. Assume p small enough that n≥2. The following measurement needs only joint operations within a station and communication of outcomes. For background on reconstruction from relative phases see [Singer on angular synchronization](https://arxiv.org/abs/0905.3174).

1. For each port use the four effects (|0⟩+exp(iθ)|1⟩)(h.c.)/4 at the quarter turns. At a station average the product of those effects over one common rotation. This defines a joint POVM commuting with the station excitation number. No individual absolute phase measurement is required.
2. On each edge form the exponential of the difference of reported angles. Its first moment before the local averages is zₑ or its conjugate, by direct summation. On a rectangle multiply four reports in the corresponding alternating orientations, compensate the known phase and take the real part. Its mean under the alternative is the product of the four coherence magnitudes. Under the null it is zero.
3. To justify the local averaging, expand a score or a product of two scores in edge Fourier modes. Per port the orders are 0, ±1 or ±2. With four outcomes the second harmonic vanishes, and at order ±1 the effect picks up the corresponding station phase. These phases cancel at every vertex. Thus the means and second moments equal the ones computed with independent unaveraged edges.

There are L=B[n(n−1)/2]² rectangles over B blocks. Each score is bounded in magnitude by one. Only shared edges can contribute covariance in the unaveraged second moment calculation. For each rectangle there are 4(n−2)² others sharing one edge and 4(n−2) sharing two. A shared edge contributes at most one, while each unshared edge contributes at most q=bp. The means are nonnegative, so an upper bound on the covariance is the same upper bound on the product moment. The variance of the total score is at most

    L [1+4(n−2)² q⁶+4(n−2) q⁴] ≤ 25 L

since n q²≤2 and q≤1. At threshold L(ap)⁴/2 each error is at most 100/[L(ap)⁸]. Taking B=⌈6400/[n⁴(ap)⁸]⌉ gives L(ap)⁸≥400. The number of edges Bn² is at most 6400/[n²(ap)⁸]+n². This proves sufficiency. The construction counts ports and links, leaving their fabrication and operating costs open.

## Verification boundary

[ClockLoops.lean](ClockLoops.lean) contains 31 checked theorems. They cover parity accounting at ports and vertices, the weak-hop cost, positive series bounds, the unequal-gap example, conversion from a joint moment to marginal and parity probabilities, scalar graph bounds, the score variance and size estimates, interval product monotonicity and minimal tour constraints. The interval endpoints are premises of the Lean probability conversion.

[clock_loops.py](clock_loops.py) performs the separate thermal calculation above. It also enumerates all 19,683 signed edge subsets and 512 subgraphs of K₃,₃, including 328 forests, checks 8,704 discrete edge-phase vectors, and verifies rectangle overlap counts through K₁₂,₁₂. Captured results.

The trace-path identification, Perron argument, norm comparison, cycle decomposition, stationary measurement construction and large-population asymptotics are mathematical arguments here. The numerical examples use one excitation. The paper does not infer that actual matter selects these graphs, that a single preparation both generates and reads out the loop, or that gravity is an emergent sign field.

Run `lake env lean ClockLoops.lean` in a Mathlib environment and `python3 -B clock_loops.py` with the standard library.
