# Can readers assess themselves when they share noise?

Five readers can agree perfectly and still have no way to tell from their agreement alone whether they tracked a cue. In this model, keeping the correspondence between old and new phase labels makes a different estimate possible. It also lets readers evaluate an alternative action on the same input.

## A failure with plausible scores

In the [disagreement model](ECHO_DISAGREEMENT.md), suppose three members hold the target phase and two hold another. Copying proposes the target with probability 0.6. Voting with three distinct sources proposes it with probability 0.7. With 10% fresh sensing and 80% survival, their true next accuracies are 55.2% and 62.4%.

Suppose copying occasionally uses a common draw. In 3% of rounds all five receive one sample from the correct marginal response distribution. Otherwise they sample independently. Voting remains independent. Neither marginal accuracy changes. The pair estimator now assigns copying an expected **66.13%** and voting **62.4%**. Both estimates look plausible. Their ranking is reversed.

For a pair sharing one draw with probability f, independent agreement c becomes c+f(1−c). The previous accuracy estimate rises by f(1−c)/(2b), where b is the surviving weight of fresh evidence. Weak sensing makes the error larger.

## Keeping the same five readers

Split the readers into groups of two and three. Make the groups independent given the old panel and target. Within each group, use a common draw with probability g and otherwise draw independently. Four of ten pairs are within groups. For the same g under both rules, pooling reverses the ranking above g = 25/37. The pooled estimates can exceed one. Averaging just the six cross-group pairs restores the original expected scores, even at g = 1. Those six comparisons are dependent.

[Hilfinger and Paulsson](https://pmc.ncbi.nlm.nih.gov/articles/PMC3141918/) analyse how independent reporters in a shared environment separate sources of biological variation. We ask a different question about estimating agreement with an unobserved target. Conditional independence must be justified at the level of the comparison.

## A score that tolerates arbitrary dependence

Let v be the internal proposal actually used, w the proposal being evaluated and Y the vector of observed new phase frequencies. Conditional on the old panel and hidden target T, assume each reader has marginal probabilities

    pᵢ = a vᵢ + b 1{i=T} + u,     a + b + 5u = 1,  b > 0.

The candidate changes only the internal proposal. The old panel, target and channel coefficients are held fixed. The expected overlap of w with the new observations is a(w·v) + b w_T + u. Thus

    L = a [w·Y − a(w·v) − u] / b + b + u

has expectation a w_T + b + u, the candidate's one-step accuracy. This uses only the mean of Y. It works even if all five reports come from the same draw. The reader must preserve phase correspondence across updates. Comparing arbitrary relabellings of the two panels loses that information.

With complete sharing the new panel is always unanimous. Any score that uses the old panel and only equality among the new reports is then constant across targets. A nonuniform candidate with a > 0 has different accuracies across targets, ruling out such a score. At b = 0 even the individual marginals can be identical for different targets.

## Why a linear score is forced

Fix the old panel, candidate and channel with u > 0 and b > 0. Require a deterministic score of the new counts to be unbiased for every target and every dependence law with those marginals. Subtract L. On a unanimous panel let the difference be dᵢ for phase i. Applying unbiasedness to a shared draw gives

    Σᵢ (a vᵢ + u)dᵢ + b d_T = 0

for every T. Subtracting any two equations makes all dᵢ equal. As the probabilities sum to one, all are zero. Now take any count pattern with frequency vector y. Remove probability εyᵢ from each unanimous outcome i and add total probability ε to uniformly random permutations of that pattern. This preserves each reader's marginals and is feasible for sufficiently small positive ε because u > 0. The difference must vanish on this pattern too. Hence L is the unique such count score.

This is a statement about unbiased estimation. Scores may fall outside [0,1] and have large variance. Five perfectly correlated reports carry only one draw. The score does not predict what a different rule would do to its own future population, and an unknown change in marginal noise can invalidate it.

## Verification

[Lean](../lean/mathlib/Unification/Signalling/EchoSharedNoise.lean) verifies the candidate identity, shared-draw bias and algebraic steps of the impossibility and uniqueness arguments. The probability constructions above are on paper. Run `lake build Unification.Signalling.EchoSharedNoise` from `lean/mathlib`.

The [exact check](../checks/verify_echo_shared_noise.py) covers 126 old count vectors, three actual rules, five targets and three candidates. It enumerates the two independent group draws at full within-group sharing and checks both ranking reversals. Run `python3 -B checks/verify_echo_shared_noise.py` from the repository root.
