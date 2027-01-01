# How many relationships pay for themselves?

In the [clock model](CLOCK_CIRCLE.md) let n be the number of distinct coherence links and zⱼ their complex strengths, with |zⱼ|≤1. Write Xⱼ=|zⱼ|² and S=ΣXⱼ. The state is entangled exactly when S>1. The negativity, which measures the magnitude of the negative part of the partial transpose, is (√S−1)₊/(n+1)².

**Three links win with independent two-state markers.** Keeping every individual marker law fixed while correlating them can make two win. Increasing the marker dimension to three can make four win. These outcomes hold for two scores and every positive integer n. Neither score measures spatial dimension.

## Preparation and costs

Start with the unit-strength family. Couple the first clock to a single m-dimensional marker. Its reference level leaves a unit vector e₀ unchanged. Excited level j controls a unitary carrying e₀ to eⱼ. Tracing out the marker multiplies the relevant coherence by ⟨e₀|eⱼ⟩. The eⱼ need not be orthogonal since each unitary acts in a different control sector.

Draw the eⱼ independently and uniformly from the complex unit sphere. The squared components of a normalized complex Gaussian are uniform on the simplex, so Xⱼ has density (m−1)(1−x)^(m−2) on [0,1]. See [Życzkowski and Sommers, appendix A](https://arxiv.org/pdf/quant-ph/0012101#page=12). For m=2 the zⱼ are uniform on the complex unit disk. We score a fixed realization of the preparation, then average scores across realizations. Discarding all knowledge of the randomly chosen phases and averaging density matrices first gives a diagonal state with zero negativity.

Suppose each link consumes one unit of substrate. Compare the fraction of entangled preparations per unit cost B=Pr(S>1)/n and the expected negativity per unit cost Q=E[(√S−1)₊]/[n(n+1)²]. This is an efficiency comparison under an assumed linear cost. No reproduction, time evolution or invasion law is assumed.

| Preparation | Unique winning n for B and Q | B | Q, rounded |
|---|---:|---:|---:|
| Two-state, independent | 3 | 5/18 | 0.00478055 |
| Two-state, shared magnitude in 3/4 of trials | 2 | 1/4 | 0.00560539 |
| Three-state, independent | 4 | 1879/10080 | 0.00170401 |

The mixed preparation uses independent draws in the other quarter of trials. In the shared trials all Xⱼ equal the same uniform U, with independent phases. Each link still has exactly the same distribution as in the first row. In those trials S=nU, Pr(S>1)=1−1/n and E[(√S−1)₊]=2√n/3−1+1/(3n).

## What the ball explains

The volume of a [real unit ball](https://mathworld.wolfram.com/Ball.html) in d dimensions is π^(d/2)/Γ(1+d/2). Its recurrence V(d+2)/V(d)=2π/(d+2) gives a maximum at d=5 and decay to zero. The complex ball in n variables has real dimension 2n and volume πⁿ/n!, largest at n=3. For independent disks, however, the full preparation space has volume πⁿ. The *fraction* inside the ball is 1/n!, decreasing throughout. The three-link optimum for B follows by comparing (1−1/n!)/n at n=1,2,3 and using 1/n≤1/4 thereafter. The value of Q requires a separate argument.

## Checking Q and the other preparations

For d=m−2 in {0,1}, expand the density product on the simplex S≤1. Integrating the monomials gives

    Pr(S≤1)      = (m−1)ⁿ Σₖ (−1)ᵏ C(n,k)/(n+k)!
    E[(1−√S)₊]   = (m−1)ⁿ Σₖ (−1)ᵏ C(n,k)/[(n+k)! (2(n+k)+1)]

with k=0,…,dn. To integrate √S on the cube set Yⱼ=1−Xⱼ. Impose Yⱼ≤1 by inclusion-exclusion inside ΣYⱼ≤n. For k shifted coordinates expand their factors (1+y)^d and choose l linear factors. Simplex integration gives

    E[√S] = (m−1)ⁿ Σₖ (−1)ᵏ C(n,k) Σₗ C(dk,l)
              × (n−k)^(p+1/2) Γ(3/2)/Γ(p+3/2),
    p = n+d(n−k)+l,    k=0,…,n−1,    l=0,…,dk.

Here Γ(3/2)/Γ(p+3/2)=2ᵖ/(3·5·…·(2p+1)). Add the correction E[(1−√S)₊] to E[√S]−1. For all three preparations the bound (√S−1)₊≤S/4 follows from (√S−2)²≥0. Since E[S]=n/m even in the correlated case,

    Q ≤ 1/[4m(n+1)²].

For m=2 this excludes n≥5. For m=3 it excludes n≥6 since 1/588 is strictly below the n=4 score. The same cutoffs work for B≤1/n. [Exact arithmetic](clock_geometry.py) encloses each remaining radical by integer square roots with rational endpoints, compares the winning lower bound against all competing upper bounds and checks both tails. Run `python3 clock_geometry.py`. [Lean](ClockGeometry.lean) checks the independent-disk B optimum, pointwise inequality, finite weighted version and scalar tail estimate. The integrals and use of expectations are written arguments.

## Which directions are spatial?

Give each link a phase response to an infinitesimal translation v. Let kⱼ(v) be its phase change, linear in v, and define

    R(v) = Σ |zⱼ|² kⱼ(v)².

This is the squared first-order change of the complex amplitudes under translation. With nonzero links, R(v)=0 exactly when every kⱼ(v)=0. Arbitrary internal components can coexist at a point. For example, the [Standard Model left-handed quark doublet](https://www.damtp.cam.ac.uk/user/tong/pp/pp4.pdf#page=9) has two weak components each with three colours. The labels describe how fields transform under internal symmetries. Gauge equivalence must be accounted for when counting physical states.

Take three links of unit strength in ordinary space. The phase gradients (1,0,0), (2,0,0), (3,0,0) give R(v)=14v₁². The three coordinate vectors give R(v)=v₁²+v₂²+v₃². Both preparations have S=3 and identical entanglement. The first is sensitive to one translation direction and the second to three. This difference persists at any nonzero strengths.

More generally let W be a real vector space of possible displacements of any dimension. Let K send a displacement to its n phase changes. The translations distinguishable through these phases form W/ker K. [Lean](PhaseDirections.lean) verifies the examples and that this quotient has dimension n when K is surjective. This is a local statement. Periodic wrapping can identify distant displacements.

The open physics question is why independently variable phase shifts should act as common translations across different kinds of matter. A count of efficient relationships alone leaves their spatial rank undetermined.

Configuration entropy tests the five-dimensional ball maximum at fixed energy and resolution. A single coupling can reverse the ranking of five and six. Relative shift work asks when different fields must give the same phase response.
