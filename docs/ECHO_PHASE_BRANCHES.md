# Does continuing mutation force one outcome at the phase threshold?

No. In the [phase choice game](ECHO_PHASE_CHOICE.md) with symmetric single edits, **at least three different population mixtures reproduce themselves** at the same parameter values. Every one contains all 96 designs.

| Stationary mixture | Use wiring 21, including nonpayers | Pay for sign one with that wiring |
|---|---:|---:|
| Low | Below 0.7% | Below 0.5% |
| Intermediate | Between 79% and 96% | Between 50% and 52% |
| High | Above 96% | Between 50% and 52% |

Wiring 21 resets when X and Z disagree. Counting contributors alone can obscure a large difference in how widely the response is used. These are **existence bounds**. They establish neither attraction from nearby starts nor switching in a finite population.

## Scope

After proportional reproduction, a descendant copies with probability 1/(1+7τ) and makes each of seven edits with probability τ/(1+7τ). The edits flip one of five wiring bits or switch to either of the other two funding choices. The proof covers

    0 < τ ≤ 10⁻⁹,      |G − C − Se| ≤ τ B / 50.

Here e is the probability of reversing the requested setting, a separate source of error. As before, G = 1,094,831,010.75, C = 900 million, S = 4,105,624,320 and B = 211117598993547/4 is the fitness of passive readers 9 and 10. At the upper τ the half-width in e is about 0.000000257 around the earlier threshold. The interval shrinks with τ. The proof makes no claim about the width of the actual region of multiple solutions.

## Stationary equations

Index abstainers by wiring, sign-zero payers by wiring plus 32 and sign-one payers by wiring plus 64. Use masses xᵢ scaled so four types sum to one. Let b be the combined mass of 9 and 10, a the mass of 21 and y the mass of 85. Put m = a+y and b = 1−m. Write W for the sum of all other masses. Compute actual frequencies by dividing by 1+W. Let p and q be the actual sign-one and sign-zero payer fractions.

Use Fᵢ for fitness and Iᵢ for the sum of xⱼ Fⱼ over edit neighbours. Write J = I₉ + I₁₀. A stationary state satisfies

    (L−Fᵢ)xᵢ = τ Iᵢ.

Summing identifies L as (1+7τ) times mean fitness. Conversely these equations imply stationarity. Connectivity and positive fitness force every coordinate of a solution to be positive.

Put E = G−C−Se, D = S(1−2e)/2 and P = F₈₅. The earlier payoff identities give

    P = B + E − Dq,     F₂₁ = P + C − D(1−p),
    F₅₃ = B + E − D(2−p).

## Constructing three solutions

Use the following three closed rectangles. Each has additional variables t in [0,1] for the fraction of b belonging to 9 and the 92 nonnegative remaining masses with W ≤ 0.0005.

| Region | First coordinate | Second coordinate |
|---|---|---|
| Low | 0 ≤ y ≤ 0.005 | 0 ≤ a ≤ 0.001 |
| Intermediate | 0.51 ≤ y ≤ 0.52 | 0.80 ≤ m ≤ 0.95 |
| High | 0.51 ≤ y ≤ 0.52 | 0.97 ≤ m ≤ 1 |

Define L = B + [y(P−B)+τ(I₈₅+J)]/(b+y). The denominator is at least 0.51. Update each remaining mass to τ Iᵢ/(L−Fᵢ). For the following estimates write M for one million score units. Fitness lies in [0.999B,1.001B], D/M lies between 1857 and 1859 and every remaining type is at least 810M below B. For sign-zero wiring 21 use its at-most-fair chance of sign one. Since q ≤ W, the negative deviation of L from B is at most |E|+D W. Its positive deviation is at most |E|+2τ × 7 × 1.001B(1+W). Both are below M. Hence total updated remaining mass is at most τ × 7 × 1.001B(1+W)/(809M) < 0.0005.

For the other coordinates add the increments below and clip to the corresponding closed interval. This is an auxiliary continuous map for finding stationary points. It is not the reproduction dynamics.

    T = I₉ − tJ
    H = (F₂₁−L)a + τ I₂₁
    R = b[y(E−Dq)+τ I₈₅] − yτ J

* Update t by T in all boxes.
* In the low box update y by R and a by H.
* In the other boxes update y by −H. Update m by −R in the intermediate box and by R in the high box.

Brouwer's fixed-point theorem applies on each compact convex domain. At a fixed point the remaining mass equations already hold. The following inward signs there ensure clipping hides no nonzero increment.

## Checking the faces

T points inward at both endpoints. In the low box H is nonnegative at a = 0 and negative at a = 0.001 because F₂₁−L < −900M. In both upper boxes H is negative at y = 0.51 and positive at y = 0.52. Indeed |p−y| ≤ W, q ≤ W and the displayed fitness identities give margins of at least 5M and 2M respectively before multiplying by a ≥ 0.28 and adding the small inflow.

For R put Q = Dq/(τ B). Sum the stationary equations of the sign-zero payers after dividing each by L−Fᵢ. The two B types feed 41 and 42, each of fitness B−C. The other two core types feed 53. All other inflows come from the remaining mass. Thus

    Q ≥ 2.05b in every box,
    2.05b + 0.66m ≤ Q ≤ 2.08b + 0.69m + 0.01 in the upper boxes.

For example the b coefficient is D/[(1+W)(L−B+C)]. The m term is D(a F₂₁+yP)/[B(1+W)(L−F₅₃)]. Use 0.509 ≤ p ≤ 0.521 in the upper boxes. Inflow from the remaining types contributes at most 7 × 2.08 W. Only 21 among the core feeds 85, and neither 9 nor 10 has any core neighbour. Therefore

    0.999a ≤ I₈₅/B ≤ 1.001(a+W),       J/B ≤ 2 × 1.001 W.

Insert these bounds into R/(τ B) = b[y(E/(τ B)−Q)+I₈₅/B]−yJ/B. In the low box R is nonnegative at y = 0 and negative at y = 0.005. In the upper boxes R is negative at m = 0.80, positive at 0.95 and 0.97, and nonpositive at 1. These are the required signs.

Consequently T = H = R = 0. The definition of L and R = 0 give the separate balances for 85 and the combined B types. T splits the latter between 9 and 10. H gives the last equation. Normalising yields the three distinct stationary populations.

## Verification and interpretation

Run `python3 -B checks/verify_echo_phase_branches.py` from the root and `lake build Unification.Signalling.EchoPhaseBranches` from `lean/mathlib`. Lean checks core neighbours, menu bounds, the balance identity and selected face inequalities. Python checks the edit graph and rational enclosures. The fixed-point construction and its interpretation remain written mathematics.

The [local stability calculation](ECHO_PHASE_STABILITY.md) finds two attractors and an unstable stationary point at the threshold.

**Thesis.** The prevalence of a code and the prevalence of the apparatus that pays for it can separate. The earlier reversal of the payoff table alone does not prove identical mutation dynamics in the reversed environment. Flipping a contact can also change how the two response entries must be relabelled.
