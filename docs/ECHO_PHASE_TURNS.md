# Where does the stationary population curve turn?

At the mutation strength used in the [local stability calculation](ECHO_PHASE_STABILITY.md), the 96-design equations have two verified local folds. Vary the probability e of reversing a requested setting. In a small neighbourhood of each fold, a pair of stationary mixtures exists on one side and disappears on the other.

| Fold | Setting error e | Combined fraction m of types 21 and 85 | Two nearby mixtures for |
|---|---:|---:|---|
| Local minimum | 0.047428119775… | 0.000000115233… | slightly larger e |
| Local maximum | 0.047458074442… | 0.999922440387… | slightly smaller e |

Values are truncated. Types 21 and 85 use the same X–Z disagreement rule. One abstains and one pays for sign one. Here m excludes the third version paying for sign zero, so it differs from the total usage reported in the earlier note.

The two errors differ by about 0.003 percentage points. The [error threshold without mutation](ECHO_PHASE_CHOICE.md) lies between them. At that intermediate parameter the separate stability certificates give two local attractors and an unstable point. The folds alone do not connect those solutions across the full interval, establish the attraction of either arm or show a hysteresis loop. The [separate phase windows](ECHO_PHASE_WINDOW.md) at 0.043 half turns give an equivalent error of only 0.003698. Reaching these folds would require substantially more noise if that were the only source.

## A test on the original stationary equations

Use the [seven edits](ECHO_PHASE_BRANCHES.md) with τ = 10⁻⁹. Divide fitnesses by B. For frequency vector x, normaliser l and error e, write z = (x,l,e). The 97 equations G(z) = 0 are

    xᵢ Fᵢ + τ Σⱼ~ᵢ xⱼ Fⱼ − l xᵢ = 0,     Σᵢ xᵢ = 1.

Summation fixes l to (1+7τ) times mean relative fitness. Define A by appending the row for m = x₂₁+x₈₅ to the derivative of G. With u the last coordinate vector, solve the 196 equations

    G(z) = 0,     vₑ = 0,     A(z)v = u.

The [checker](../checks/verify_echo_phase_turns.py) verifies a positive solution near each proposal and invertibility of A there. The implicit function theorem then makes m a local coordinate, with v = dz/dm. Thus the error derivative vanishes. Differentiating once more gives

    A(z) d²z/dm² = −(DA(z)[v])v.

The last component of this solution lies between 348 and 351 at the low fold and between −13 and −10 at the high fold. The second derivatives have opposite signs and neither vanishes. Hence the local two-solution conclusions follow without comparing nearby floating-point roots.

## Reproducing the bounds

Run `python3 -B checks/verify_echo_phase_turns.py` from the repository root. It uses the existing phase menu, edit graph and integer solver. Run `lake build Unification.Signalling.EchoPhaseTurns` in `lean/mathlib` for the supporting Lean checks.

Rounded Newton steps propose centres. All acceptance tests use integers with scale 10¹⁰⁵. For each 196-dimensional centre the verifier checks a maximum-norm ball of radius 10⁻⁵⁸. This radius encloses the root and has no interpretation as a tolerance to biological disturbance.

* Write L for the augmented derivative, including the derivative of A v with respect to z. An approximate inverse R satisfies ‖I−RL‖ below 1/4 at the rounded centre matrix, using the row-sum norm. The additional product of ‖R‖ and the derivative error throughout the ball is below 1/4. The preconditioned residual is below half the radius. Subtracting R times the residual from the argument therefore defines a contraction into the ball. Invertibility of R ensures its fixed point solves the equations.
* For the derivative error, each relative fitness is affine in the two payer frequencies with coefficients affine in e. Each row before differentiation has at most eight contributions, each containing at most six terms if the two payer sums are treated as linear forms. Expanding these sums gives at most 8 × (2 + 4 × 32) terms in a row of G. For a direct bound without expansion, each linear form has norm at most 32. The two payer sums occur separately, never multiplied together. A row of A v has at most three times as many expanded terms as G. With coefficients at most two in magnitude, coordinates below 101 and degree at most three, a bound of 10¹³ on the second derivative of the augmented equations suffices. The checker adds 196 rounding units per derivative row and 10,000 units for residual evaluation, including the rounded matrix acting on v.
* The same inverse-defect test for A gives an inverse norm at most twice the approximate inverse norm. Multiplying by the residual bound for the proposed second derivative, including changes in A and DA[v] across the ball, encloses the curvature.

Lean checks the cubic expansion, a tangent uniqueness implication and scalar comparisons. Python verifies the matrix and root enclosures. The contraction, differentiation and local fold arguments are written mathematics.

The [population cycle](ECHO_PHASE_CYCLE.md) verifies a repeatable switch directly in the reproduction equations.

**Thesis.** A population can face different local limits for retaining an organisation as conditions improve or deteriorate. A claim about remembered history requires following the population as conditions actually change.
