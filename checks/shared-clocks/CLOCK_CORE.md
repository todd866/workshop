# A gravitating clock inside a finite seeded region

[Lean proof](ClockCore.lean) · [Two integrations](clock_core.py) · Checks · [Exterior and constraints](CLOCK_RADIAL.md) · [Quantum expansion sign](CLOCK_ODDS.md) · [Competition during preparation](CLOCK_CONTEST.md#4-does-the-threshold-survive-a-finite-gravitating-seed)

A weaker initial push can give a scalar field **more** turns before a signal from the edge can reach the centre. In the classical model the available displacement is unbounded as the push tends to zero if the initial homogeneous region is wider in radius than one false-vacuum Hubble length. An exactly zero push leaves the field motionless. A smaller region loses causal isolation while the field is still close to the initial state.

The delay is doing physical work in the argument. While the field lingers near the unstable maximum, the geometry expands. A longer delay stretches the distance an inward signal must cover. It also takes longer to obtain a reading. For a specified quantum encoding the sign becomes harder to distinguish as the push shrinks.

## 1. Where the coupled solution applies

Take the [spherical initial data](CLOCK_RADIAL.md) with a kick of constant normal velocity g>0 for 0≤r≤R, tapering smoothly to zero outside a larger radius. Use c=1, κ=8πG and the same scalar and instability units as before. Here R denotes the inner edge of the taper. Fix the zero of energy on the final plateau. For 0≤x≤1,

    V(x) = (1−x)³(1+3x)/12,     −V′(x) = x(1−x)².

Continue by zero beyond 1 and reflect evenly for negative fields. Set h=√κ/6, α=√(κ/6)=√6 h. The homogeneous ball has flat initial spatial metric, constant density 1/12+g²/2 and isotropic expanding extrinsic curvature −Hᵢ times the metric, with Hᵢ=h√(1+6g²). This follows from the enclosed mass formula in the spherical calculation. Neither the taper nor the total exterior mass enters this interior initial curvature.

The same data on the entire slice generate the homogeneous, spatially flat Friedmann–Lemaître–Robertson–Walker (FLRW) solution. Use that solution as a comparison. By local uniqueness in the Einstein–scalar domain of dependence, where the classical development is regular the central solution agrees with it up to the first possible inward signal from the taper. This use of local uniqueness is an analytical input. The numerical computation never evolves the taper.

For scale a(0)=1, field x(0)=0, proper velocity v(0)=g and conformal distance η(0)=0, the [canonical scalar background equations](https://arxiv.org/abs/0907.5424) are

    ẋ=v,     v̇=−V′−3Hv,     H²=κ(v²/2+V)/3,
    Ḣ=−κv²/2,     ȧ=aH,     η̇=1/a.

An inward null ray from R has comoving radius R−η. Thus η<R gives the interval of guaranteed independence at the centre. Other comoving locations at distance r<R have R−r in place of R. Reaching the boundary ends the guarantee. It does not imply destruction of the clock. The expanding slice and a coherent core with a single sign are supplied. The term −3Hv reverses sign on a contracting branch. It is not an erasure law.

## 2. Use the field as the clock

The field increases until it reaches 1. Indeed (a³v)̇=a³(−V′)≥0 there, so v stays positive at finite times. It cannot approach an interior point below 1 forever since the force would be bounded below and H≤Hᵢ. In displacement coordinates,

    dH/dx = −3α² v,    da/dx = aH/v,    dη/dx = 1/(av),    H≥αv.

Consequently H exp(3αx) is nondecreasing. If x tends to 1, H stays at least h exp(−3α)>0 and V tends to zero, so v is bounded away from zero near 1. The first passage is finite. Use a star for quantities there, evaluated on the comparison solution even when the centre has already lost isolation.

After entry H=αv. Define Z(x)=aH(R−η). Then

    dZ/dx = −α(1+2Z),
    exp(2α(x−1)) (1+2Z(x)) = 1+2Z★.

For any chosen x≥1, the exact requirement for reaching x strictly before possible contact is

    R > η★ + [exp(2α(x−1))−1]/(2a★H★).

If Z★>0 the supremum of additional protected phase is X=log(1+2Z★)/(2α). Otherwise set X=0. A full turn means 2π units of this chosen field coordinate. The field is unwrapped. There is no counter, prescribed irreversible write or proof of a preferred period. The [massless scalar as an internal clock](https://arxiv.org/abs/gr-qc/0604013) has extensive precedent. Here it is the finite spatial boundary that limits the use of that clock. For every fixed g>0 the free expanding solution has unbounded η, so no finite core remains protected indefinitely.

## 3. The limit of a small kick

Let λ>0 solve λ(λ+3h)=1, let μ=λ+3h and write b=h/λ. For fixed h>0 as g decreases to zero,

    t★ = log(1/g)/λ + O(1),   log a★ = b log(1/g) + O(1),
    h exp(−3α) ≤ H★ ≤ Hᵢ,    η★ → 1/h.

For the delay estimate, use Y=v+μx. Near the maximum, H−h=O(Y²) and Ẏ=λY+O(Y²). Until a fixed sufficiently small Y=δ, the derivative is at least λY/2. Thus ∫Y dt is bounded and integrating the logarithmic derivative gives Y comparable to g exp(λt) with uniform factors. Throughout this interval a is comparable to exp(ht). The remaining time to x=1 is uniformly bounded. To see this, the states on Y=δ in the closed first quadrant with H≥h exp(−3αx) form a compact set. Even v=0 there immediately enters positive v when x>0. Every such trajectory crosses 1 transversely by the preceding argument. Continuous dependence and a finite subcover give a uniform bound. Finally H≥h exp(−3α) up to entry gives an integrable exponential majorant for 1/a, and on every bounded interval the solution tends to stationary field with a=exp(ht). This proves the conformal-distance limit.

* For **hR<1**, contact occurs at a bounded proper time tending to −log(1−hR)/h. Central displacement at contact tends to zero.
* For **hR>1**, X=K log(1/g)+O(1), with K=b/(2α)=1/(2√6 λ). Hence arbitrarily many protected turns are possible across this family. The estimate is for fixed R and is not uniform at 1/h.
* For **hR=1**, the small difference 1/h−η★ matters. The next section determines when X is unbounded.

These statements compare initial data. They do not give the probability that an entire region acquires a common sign. The limit g→0 after waiting is different from setting g=0 first.

## 4. Exactly one initial false-vacuum Hubble radius

Write D=H/h−1 and J=∫₀ᵗ★ D/a dt. Integrate the derivative of 1/(ha) to get

    Z★ = H★/h + a★H★ J,      D = 3(v²−x²)+4x³−3x⁴/2−D²/2.

Here h is dimensionless relative to the chosen instability rate. The borderline h=1 depends on that normalisation and the shape of V.

For b≤2 the positive part of J is O(g²). The linearised solution starting from (0,1) has v/x tending to λ<1. At some fixed time this ratio is strictly below one, so by continuous dependence of the rescaled solution H<h there for all sufficiently small g. H is nonincreasing thereafter. On the preceding fixed interval D=O(g²). This bounds Z★ above and hence X remains bounded. No sign classification of every finite limit is needed.

For b>2 let L=v∂ₓ+(x−3hv)∂ᵥ and choose Q=A v²+B xv+C x² so that (h−L)Q=3(v²−x²). Matching coefficients gives

    7hA−B=3,   4hB−2A−2C=0,   hC−B=−3,
    A=3(h²−1)/[h(7h²−4)].

Here b>2 iff 7h²>4. Add d(Q/a)/dt to the integrand of J. The residual is O(Y³)/a, giving J=A g²+o(g²). In detail, the integral of O(Yʲ)/a up to δ is O(g^min(j,b)), with an extra log(1/g) if j=b. This follows by integrating gʲ exp((jλ−h)t). The remainder after δ and endpoint Q★/a★ are O(gᵇ).

At h=1, Q=−3xv−6x² has zero initial value. The residual numerator is exactly

    10x³−9x⁴/2−D²/2+D(12xv+6x²).

Adding d(Q₃/a)/dt with Q₃=(20v³+200xv²+670x²v+760x³)/9 cancels the cubic term since (1−L)Q₃=10x³. Now 3<b<4, so J=(20/9)g³+o(g³). The sign is positive.

| h at hR=1 | Additional protected displacement X as g→0 |
|---|---|
| 0<h<1 | Bounded. For 2<b and h<1, eventually zero. |
| h=1 | (b−3) log(1/g)/(2α) + O(1) |
| h>1 | (b−2) log(1/g)/(2α) + O(1) |

A change in the cubic term of the potential could change the cancellation. The coefficient 20/9 is a local polynomial calculation in this model. It carries no known connection to matrix multiplication.

## 5. Can the clock report the sign of its own seed?

In the even classical model opposite kicks have the same metric and opposite field values. Ask an additional quantum question. Suppose the only encoding of this sign is an opposite phase kick on one fixed initial state, with no external sign label. In a finite eigenbasis the amplitudes are

    ψ±,j = cⱼ exp(±i g zⱼ),    Σ |cⱼ|²=1,    σ²=Σ |cⱼ|² zⱼ².

Here z includes the generator's units and the factor 1/ℏ, and a common mean can be removed as a global phase. This resembles encoding a momentum displacement with a field coordinate. We have not quantised the Einstein–scalar initial data.

Let the same evolution and detector act on either sign, with equal prior weights. Allow a joint measurement of all outputs. For a common isometry including any fixed ancillas, followed by a bounded binary readout with error ε,

    1−2ε ≤ 2gσ.

Indeed the squared vector distance is at most 4g²σ² by |sin y|≤|y|. Any score in [−1,1] has expectation difference at most twice the vector distance by Cauchy–Schwarz applied to the difference of squared moduli. For a ±1 sign decision the difference is 2(1−2ε). This is a direct bound in the setting of [quantum state discrimination](https://cs.uwaterloo.ca/~watrous/TQI/TQI.3.pdf#page=5). A sign-dependent controller, extra copies of the preparation, or an external sign record would change the premise.

Combine this with a **requirement** that the same g also realise a classical displacement X≤C+K log(1/g), where C is uniform and K>0. For any fixed error ε<1/2,

    σ ≥ (1−2ε) exp((X−C)/K)/2.

The theorem `joint` uses a finite bound 2Z★≤D exp(B log(1/g)) with D≥0 and B>0 and a strictly protected phase. It takes C=log(1+D)/(2α), K=B/(2α). For hR>1 the classical estimate supplies B=b and a g-independent D for small g. This is a conditional tradeoff between preparation and distinguishability. It is not an energy bound, a loss of unitarity or a prediction of quantum gravity. An actual quantum evolution might cease to follow either sharp classical branch.

The scaling is attainable for sign alone. For two equal amplitudes on z=±σ a fixed interference measurement gives contrast sin(2gσ). Taking σ=π/(4g) makes the signs orthogonal. At any fixed finite spread the optimal error tends to 1/2 as g→0. A long-lived oscillation and an informative record of its founder are different requirements.

## 6. Checks and limits

For h=1 and hR=1.1 the calculated *additional* phase before possible shell influence was

| g | Proper time to x=1 | Additional phase | Full turns completed after x=1 |
|---:|---:|---:|---:|
| 10⁻² | 29.61 | 3.449 | 0 |
| 10⁻⁴ | 44.84 | 6.557 | 1 |
| 10⁻⁸ | 75.26 | 12.767 | 2 |
| 10⁻¹⁶ | 136.10 | 25.186 | 4 |

The [script](clock_core.py) uses Python's standard library. It integrates in log(1+x/g) at two resolutions for 20 combinations of h and g. An independent proper-time calculation evolves H directly and checks the Friedmann constraint and the other variables at entry for the eight larger kicks. At h=1 the displacement calculation integrates the residual after the quadratic cancellation to avoid catastrophic subtraction. It uses neither the cubic coefficient nor the predicted delay law to generate that residual. At g=10⁻¹⁶ it gives J/g³≈2.222169. The last table of the output checks the two-state readout.

[Lean](ClockCore.lean) verifies the field-coordinate lower bound, exact plateau identity, causal reach condition, coefficient cancellations, transfer of a supplied expansion bound to a phase bound, and finite quantum inequalities through their joint implication. The Einstein constraints and local uniqueness argument, finite first passage, the small-g estimates and remainder control, and the mapping of a physical preparation to the finite quantum model remain analytical or conditional. The central solution is coupled to gravity. The intervening shell and its later influence have not been solved. The same clock need not form from a generic inhomogeneous perturbation. There is no extrapolation here to arbitrarily weak classical displacements in a noisy quantum field.
