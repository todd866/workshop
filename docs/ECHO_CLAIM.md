# Can a former defence keep claiming resources needed for a new memory?

In this finite model a cue that has been absent for 1,200 updates can still determine whether the population retains an unrelated new cue. No site has permanent priority. The original response renews its claim by internal voting and wins half the contested opportunities on average.

## From recruitment to competition

Start with N inactive sites. Each exposure recruits each inactive site independently with probability 1/2. After e exposures the active count is binomial with probability 1−2⁻ᵉ. Withdraw the cue completely. At each update resample the N activity flags independently given their previous fraction m, using the [defensive response](DEFENSIVE_ECHO.md)

    F(m) = [m + V(0.9m)]/2,       V(x) = 3x²−2x³.

Each new flag copies an old flag half the time and otherwise asks for two or more active reports from three noisy samples. No external reference remains. This model tracks activity and supplies its meaning as a correction. It does not learn a template.

After 1,200 updates write one fresh uniformly chosen phase to all readers, independently of prior activity. Continue for 100 updates. Each site has one opportunity for [phase renewal](ECHO_RETENTION.md). An active flag wins it with probability 1/2 in an independent fair contest. When it wins, the phase redraws uniformly. Otherwise use the usual three-source vote with survival 10/13. Activity maintenance itself has separate resources and does not depend on winning. This replaces the fixed protected allocation in [Local contests](ECHO_CONTEST.md) with fluctuating claims. It also changes the contest geometry to simultaneous local decisions.

## What the old cue leaves behind

On [0,0.6], F(m) ≤ 0.97m. On [0.85,1], F(m) ≥ 0.855. These inequalities follow from the existing cubic drift. The independent sampling bound used in [Finite retention](ECHO_RETENTION.md) now gives two regimes.

* One exposure starts above 0.6 with probability at most exp(−0.02N). From below, crossing it at any given next update costs at most exp(−2N × 0.018²). Kill paths on exit. Their remaining expected active count after W updates is at most N × 0.97^W by iteration. If no flags remain, none can return. Over T further updates the failure probability of the largest-count decoder is at most the sum of these three bounds (multiply the crossing bound by W) and 5T exp(−N/135200).
* Three exposures start below 0.85 with probability at most exp(−2N × 0.025²). Conditional on remaining above the boundary the chance of leaving on the next step is at most exp(−2N × 0.005²). Sum over W+T steps. While in this region, the new memory loses distinctions as follows.

## Why fair competition suffices

For a phase distribution u let S be the sum of squared shares. The three-source vote gives phase i probability uᵢ(1+uᵢ−S). Its distance in total variation between two input laws grows by at most a factor 3/2.

To see this, fix a subset of phases of mass z. Transfer infinitesimal mass from a phase of share y outside to one of share x inside. The derivative of the subset's vote probability is

    D = 1−S + 2[(1−z)x + zy].

This is nonnegative. If x ≥ y, the identity

    3−2D = (2x−1)² + 2(x−y)² + 2(S−x²−y²) + 4(z−x)(x−y)

bounds D by 3/2. Otherwise take the complement and reverse the transfer. A transfer inside the set gives derivative 2(1−z)(x−y), of magnitude at most 2z(1−z). The complement covers transfers outside. Integrate along transfers from surplus to deficit coordinates, whose total mass equals the input total variation, then maximise over subsets.

Couple two panels carrying different cues using the same activity history. If fraction d of sites differ, the empirical phase laws differ by at most d in total variation. Couple each new vote to agree on its common probability mass, independently across sites. Given new active fraction m, the expected fraction differing is at most

    (3/2)(10/13)(1−m/2)d ≤ (69/104)d     when m ≥ 0.85.

Thus on a high activity history the chance of any remaining difference is at most N(69/104)^T. Compare with a reference panel initialised independently of the new cue. No decoder of its final state beats 1/5. For the actual final panel add the disagreement bound and the two high-activity failure bounds. This concerns the final panel, without a saved copy of the cue.

At N = 10 million, W = 1,200 and T = 100 the one-exposure failure bound is below 2 × 10⁻⁹. The three-exposure excess over chance is below 2 × 10⁻¹¹. These are sufficient bounds for a finite interval. Every fixed finite activity population eventually reaches zero almost surely.

## Smaller populations and a control

At N = 100,000 the following are averages over 200 simulations per setting. The decoder chooses the most common phase, splitting credit on ties.

| Exposures | Internal reports on refresh | Active after withdrawal | New cue accuracy |
|---:|---:|---:|---:|
| 1 | 3 | 0% | 100% |
| 2 | 3 | 92.13% | 20% |
| 3 | 3 | 92.59% | 18% |
| 3 | 1 | 0% | 100% |

With one report F(m) becomes 0.95m. The control changes the reading cost too. Sampling error can place observed accuracy below chance. The model supplies competition for renewal and leaves the cost of maintaining the activity flags open. Its biological thesis is that a formerly useful response can compete with later adaptation through the resources it continues to occupy.

[Lean](../lean/mathlib/Unification/Signalling/EchoClaim.lean) checks the two drift bounds, cross-set identity and contraction arithmetic. Run `lake build Unification.Signalling.EchoClaim` in lean/mathlib. The total variation, coupling and lifetime arguments are on paper. The [check](../checks/verify_echo_claim.py) covers 1,001 rational inputs, evaluates the bounds numerically and samples 2,400 trajectories. Run `python3 -B checks/verify_echo_claim.py` at repository root with CPython 3.12.3, seed 71395.
