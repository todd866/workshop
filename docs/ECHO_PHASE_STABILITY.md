# Can two populations return to different rules under identical conditions?

Yes, locally, in the deterministic [96-design population](ECHO_PHASE_BRANCHES.md). At the same price, setting error and mutation rate, a disturbance small enough around either of two stationary populations decays. A third stationary population has an expanding direction.

| Population | Use the X–Z disagreement rule | Pay for either setting | Local result |
|---|---:|---:|---|
| Low | Below 0.0001% | 0.0117% | Attracting |
| Intermediate | 92.0194% | 51.5611% | Unstable |
| High | 99.9948% | 51.5618% | Attracting |

Percentages are truncated to four decimal places. The intermediate and high populations differ by fewer than eight contributors per million yet differ by more than 79,000 users of the rule per million. Counting contributors would give a poor indication of the response to a disturbance.

We fix τ = 10⁻⁹ and e = 259774681/5474165760 exactly. The total probability of an edit per birth is 7τ/(1+7τ). The result concerns these parameters and local attraction. It gives no basin sizes, classification of every stationary point, hysteresis under a parameter sweep or residence time in a finite population. The low solution has a rule frequency near 2 × 10⁻¹⁴. Even 40 billion times that frequency is less than one individual.

## Which dynamics were checked?

For population vector x let q and p sum the sign-zero and sign-one payers. Each fitness divided by the reference fitness B is an affine function of q and p, determined by its values against the three pure partner classes. Use the same affine extension off the simplex. Form G by multiplying each coordinate by its relative fitness and applying the seven-edit mutation matrix. The actual population map is F = G/H where H is the sum of G. This differs from the auxiliary map used to find the earlier stationary regions.

As a control, replace all fitnesses by one. In six steps any type can reach any other by at most five bit edits and one funding edit, padding with faithful copies. Every entry of the six-step matrix is at least (τ/(1+7τ))⁶. Subtract that common amount from every entry. The remainder contracts differences of probability vectors in the sum norm by a factor at most one minus 96 times that amount. Symmetry makes the uniform population stationary, hence globally attracting. In this model mutation alone cannot account for the two attractors.

## Enclosing the fixed points

The [checker](../checks/verify_echo_phase_stability.py) uses integer arithmetic. Decimal displays play no role in accepting the results. Rounded Newton steps propose centres c and an approximate inverse R of J−I, where J is the derivative of F at c. The certificate then checks the following independently of how the proposals were found.

* The closed maximum-norm ball of radius ρ = 10⁻⁷³ about each c has positive coordinates and sum below two. H(c) exceeds one half.
* On that ball the derivative of F differs from J in maximum row-sum norm by at most 10¹⁰ρ. The calculation below gives the bound.
* The map x ↦ x−R(F(x)−x) moves c by less than ρ/2 and has derivative norm below 1/2 throughout the ball. The checker uses the rounded residual, R, the defect I−R(J−I), and explicit rounding allowances of one unit per entry at scale 10¹⁰⁵.

The map is a contraction of the ball into itself. The defect bound implies R is invertible, so its fixed point satisfies F(x) = x. This also places it on the simplex. Each reported share interval includes the entire corresponding ball. The tiny radius certifies the location of the solution. It does not measure the basin of attraction.

For the derivative estimate use directions of maximum norm at most one. Each affine coefficient has absolute value below two, so fitness magnitude is at most six and its directional derivative at most 192. Mutation has sum norm one. Thus the first and mixed second derivatives of G have sum norms at most 960 and 36,864, respectively. The same bounds apply to H. Hence H exceeds 0.49 on the ball. Differentiating HF = G once bounds the sum norm of a directional derivative of F by 4,000. Differentiating again bounds its mixed second derivative by (2 × 36,864 + 2 × 960 × 4,000)/0.49 < 10¹⁰. Integrating along a segment gives the stated derivative bound.

## Distinguishing slow attraction from instability

Let A be the derivative at the enclosed fixed point. Starting from the rounded J and its error allowance, square the matrix repeatedly at integer scale 10⁷². If the current matrix is D with row-sum error at most r, the next error is at most

    (2 ‖D‖ + r) r + 96 × 10⁻⁷².

The checker rounds the bound upward at every step. For the low and high populations it bounds the norm of A raised to 2³² below 0.9996 and 0.6400 respectively. All eigenvalues therefore have modulus below one. For the intermediate population the trace of A raised to 2³⁴ exceeds 96.7 even after allowing for error. If all 96 eigenvalues had modulus at most one, the absolute trace could not exceed 96. The expanding direction lies in the simplex tangent space because the derivative maps into that space. These large powers concern the linearisation. They are not simulated trajectories or estimates of a recovery time.

Run `python3 -B checks/verify_echo_phase_stability.py` from the root and `lake build Unification.Signalling.EchoPhaseStability` from `lean/mathlib`. Lean checks supporting algebra, scalar margins and the edit-distance bound. The fixed-point and matrix certificates run in Python. The analytic justification and application of local stability theory are written arguments.

The [stationary curve](ECHO_PHASE_TURNS.md) has two verified turning points near this setting error.

**Thesis.** Under the same economic conditions, a population may maintain widespread use of a relationship or almost entirely forgo it. A local disturbance can leave either organisation intact. This example supplies the possible readers, phase settings and reproduction law.
